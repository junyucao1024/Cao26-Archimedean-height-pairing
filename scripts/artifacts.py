#!/usr/bin/env python3
"""Inspect the built modules, reproduce counts and compare two builds.

The optional --replay-paths mode recompiles modules with plain Lean.
The other modes read existing files.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

import check


LIB = Path(".lake/build/lib/lean")


def locked(path):
    packages = json.loads(path.read_bytes())["packages"]
    return {p["name"]: (p["url"], p["rev"]) for p in packages}


def inspect_imports():
    packages = check.ROOT / ".lake/packages"
    manifest = locked(check.ROOT / "lake-manifest.json")
    upstream = locked(packages / "mathlib/lake-manifest.json")
    check.require(upstream.items() <= manifest.items(), "Mathlib's dependency pins differ")
    print(f"All {len(upstream)} upstream Mathlib dependencies match lake-manifest.json by URL and commit")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=check.ROOT, text=True)
    roots = {"Core": Path(prefix.strip()) / "lib/lean", "Project": check.ROOT / LIB}
    roots.update({pkg: packages / pkg / LIB for pkg in manifest})
    locations = {}
    for pkg, root in roots.items():
        for path in root.rglob("*.ilean"):
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            locations.setdefault(name, []).append((pkg, path))

    for first in ("Challenge", "Solution"):
        pending, seen, local = [first, "Init"], set(), set()
        counts = Counter()
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            options = locations.get(name, [])
            check.require(len(options) == 1, f"Missing or ambiguous module {name} in {options}")
            pkg, path = options[0]
            if pkg == "Project":
                local.add(name)
            counts[pkg] += 1
            record = json.loads(path.read_bytes())
            check.require(record["module"] == name, f"Unexpected module in {path}")
            pending.extend(entry[0] for entry in record["directImports"])
        if first == "Challenge":
            allowed = set(upstream) | {"mathlib", "Core", "Project"}
            check.require(local == {"Challenge"} and set(counts) <= allowed,
                          "Unexpected dependency in Challenge")
        else:
            check.require("Challenge" not in local and "ArchimedeanHeightPairing" in local,
                          "Unexpected imports in Solution")
        print(first, "including root and Init", len(seen), "distinct modules")
        print("Providers", dict(sorted(counts.items())))
        names = "".join(n + "\n" for n in sorted(seen))
        print("SHA-256 of sorted module names", hashlib.sha256(names.encode()).hexdigest())
    print("No ambiguous module locations in either .ilean traversal")
    print("Challenge has no transitive project import, TauCeti or other proof library")
    print("Solution does not import Challenge")


def compare_build(other, replay_paths=False):
    files = check.lean_files()
    modules = [m for m in sorted(files) if not m.startswith("scripts.")]
    sha = check.fingerprint(files)
    check.require(sha == json.loads(check.REPORT.read_bytes())["sources_sha256"], "Stale audit")
    for path in [*files.values(), *map(Path, check.CONFIG)]:
        check.require((check.ROOT / path).read_bytes() == (other / path).read_bytes(),
                      f"Build inputs differ at {path}")
    left, right = check.ROOT / LIB, other / LIB
    check.require(not left.samefile(right), "Supply a distinct build directory")
    print("Input SHA-256", sha)
    print("Project and vendored Lake modules", len(modules))
    changed = {}
    total = 0
    sizes = [0, 0]
    summaries = [hashlib.sha256(), hashlib.sha256()]
    for suffix in (".olean", ".olean.server", ".olean.private"):
        paths = [Path(m.replace(".", "/") + suffix) for m in modules]
        for root in (left, right):
            check.require({p.relative_to(root) for p in root.rglob("*" + suffix)} == set(paths),
                          f"Inventory mismatch for {suffix} in {root}")
        count = 0
        for name, rel in zip(modules, paths):
            blobs = [(root / rel).read_bytes() for root in (left, right)]
            if blobs[0] != blobs[1]:
                check.require(replay_paths and suffix != ".olean", f"Different build output {rel}")
                changed.setdefault(name, set()).add(suffix)
            else:
                count += 1
            for i, blob in enumerate(blobs):
                sizes[i] += len(blob)
                line = f"{hashlib.sha256(blob).hexdigest()}  {rel.as_posix()}\n"
                summaries[i].update(line.encode())
        print(suffix, count, "of", len(paths), "files identical before path replay")
        total += len(paths)
    diff = sum(map(len, changed.values()))
    print(total - diff, "of", total, "binary parts identical in the two original directories")
    print("SHA-256 over the file digest lists, sorted by part and then module")
    for i, label in enumerate(("Primary", "Independent")):
        print(label, sizes[i], "bytes", summaries[i].hexdigest())
    if changed:
        from replay_paths import verify
        for name, suffixes in sorted(changed.items()):
            print("Direct differences", name, *sorted(suffixes))
        verify(other, LIB, changed)
        print(diff, "differing parts reproduced byte for byte at both source paths")
    print(total, "of", total, "parts verified at the primary source path")



def inspect_export(path):
    """Stream the compact NDJSON emitted by leanexport 3.1.0, skipping expression records."""
    cfg = json.loads(check.read("comparator.json"))
    expected = set(cfg["theorem_names"])
    groups, parts = Counter(), Counter()
    targets, axioms, declared = set(), set(), set()
    names = {0: ""}
    tags = ("thm", "def", "inductive", "opaque", "axiom", "quot", "in")
    prefixes = tuple(('{"' + tag + '":').encode() for tag in tags)
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        line = stream.readline()
        meta = json.loads(line)["meta"]
        check.require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
        sha.update(line)
        for line in stream:
            sha.update(line)
            if not line.startswith(prefixes):
                continue
            record = json.loads(line)
            if "in" in record:
                edge = record.get("str", record.get("num"))
                parent = names[edge["pre"]]
                names[record["in"]] = (parent + "." if parent else "") + str(edge.get("str", edge.get("i")))
                continue
            (kind, item), = record.items()
            groups[kind] += 1
            if kind == "inductive":
                for part in ("types", "ctors", "recs"):
                    declared.update(x["name"] for x in item[part])
                    parts[part] += len(item[part])
                continue
            parts[kind] += 1
            declared.add(item["name"])
            name = names[item["name"]]
            if kind == "axiom":
                axioms.add(name)
            if kind == "thm" and name in expected:
                check.require("value" in item and not item.get("isUnsafe"), f"No proof for {name}")
                targets.add(name)
    check.require(len(declared) == sum(parts.values()), "Duplicate name index in export")
    check.require(targets == expected, f"Missing targets {expected - targets}")
    check.require(axioms == check.ALLOWED == set(cfg["permitted_axioms"]), "Unexpected axiom set")
    check.require(all(names[n] != "sorryAx" for n in declared), "Found sorryAx in export")
    print("Solution export for the independent Comparator run")
    print("Lean", meta["lean"]["version"], meta["lean"]["githash"])
    print("Exporter", meta["exporter"]["name"], meta["exporter"]["version"],
          "format", meta["format"]["version"])
    print("SHA-256 of this run's temporary NDJSON file", sha.hexdigest())
    print("Export units", dict(sorted(groups.items())))
    print("Total declaration units", sum(groups.values()))
    print("Expanded declarations", dict(sorted(parts.items())))
    print("Distinct exported names", len(declared))
    print("Theorem targets with proof terms", len(targets))
    print("Axioms", sorted(axioms))
    print("No sorryAx declaration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--imports", action="store_true", help="inspect .ilean imports of both modules")
    mode.add_argument("--compare-build", type=Path, metavar="DIR", help="other built project root")
    mode.add_argument("--export", type=Path, metavar="FILE", help="Solution NDJSON from leanexport")
    parser.add_argument("--replay-paths", action="store_true",
                        help="repeat the known linter cases on your own two builds with plain Lean")
    args = parser.parse_args()
    if args.replay_paths and not args.compare_build:
        parser.error("--replay-paths requires --compare-build")
    if args.imports:
        inspect_imports()
    elif args.compare_build:
        compare_build(args.compare_build, args.replay_paths)
    else:
        inspect_export(args.export)


if __name__ == "__main__":
    main()
