"""Reproduce the binary effect of absolute paths in warnings from three Lean modules.

This optional check uses plain Lean and the second build's dependency files.
It never writes to either build. Neither binary files nor Lean sources are
rewritten or normalized. Only the warning JSON is compared without fileName.
"""

from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

import check


MODULES = {
    "Homogenization.Sobolev.CubeEmbedding.FoldNorm":
        {"linter.unusedTactic": 2, "Lean.Linter.deprecatedAttr": 6},
    "Homogenization.Sobolev.Foundations.CubeCalderonZygmund.AxisCubeHarmonicCovariance":
        {"linter.unusedTactic": 2},
    "Homogenization.Sobolev.Foundations.PoincareLpKernel.Basic":
        {"linter.unusedSimpArgs": 1},
}
PARTS = (".olean", ".olean.server", ".olean.private")


def prepare(other, name):
    setup = other / ".lake/build/ir" / (name.replace(".", "/") + ".setup.json")
    data = json.loads(setup.read_bytes())
    expected = {"plugins": [], "dynlibs": [], "isModule": True, "name": name, "package": "ArchimedeanHeightPairing",
                "options": {"relaxedAutoImplicit": False, "autoImplicit": False}}
    imports = data.pop("importArts")
    check.require(data == expected and imports, f"Unexpected Lake setup for {name}")
    lib = (other / ".lake/build/lib/lean").resolve()
    packages = (other / ".lake/packages").resolve()
    check.require(not lib.samefile(check.ROOT / ".lake/build/lib/lean"), "Not a separate build")
    for module, groups in imports.items():
        parent = lib if module.startswith("Homogenization.") else packages
        for group in groups:
            for item in group:
                check.require(Path(item).resolve(strict=True).is_relative_to(parent),
                              f"Unexpected dependency path for {module}")
    return setup


def verify(other, lib, changed):
    other = other.resolve()
    check.require(all(name in MODULES and parts <= set(PARTS[1:]) for name, parts in changed.items()),
                  "A differing part is outside the three known linter cases")
    print("Replaying both absolute source paths with the independent build's imports")
    with tempfile.TemporaryDirectory() as tmp:
        for name in sorted(changed):
            stem = name.replace(".", "/")
            setup = prepare(other, name)
            messages = []
            for i, root in enumerate((other, check.ROOT)):
                src = root / "vendor" / (stem + ".lean")
                check.require(src.read_bytes() == (other / "vendor" / (stem + ".lean")).read_bytes(),
                              f"Source mismatch for {name}")
                out = Path(tmp) / name / str(i)
                out.mkdir(parents=True)
                result = subprocess.run(
                    ["lean", str(src), "-o", str(out / "module.olean"), "--setup", str(setup), "--json"],
                    cwd=other, capture_output=True, encoding="utf-8", check=True)
                warnings = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
                check.require(Counter(w["kind"] for w in warnings) == MODULES[name] and
                              all(w.pop("fileName") == str(src) and w["severity"] == "warning"
                                  for w in warnings), f"Unexpected warning in {name}")
                messages.append(warnings)
                for suffix in PARTS:
                    built = (out / ("module" + suffix)).read_bytes()
                    if suffix == ".olean.server":
                        check.require(str(src).encode() in built, f"No recorded source path in {name}")
                    check.require(built == (root / lib / (stem + suffix)).read_bytes(),
                                  f"Could not reproduce {name}{suffix} with its own path")
            check.require(messages[0] == messages[1], f"Warnings differ for {name}")
            print(name, MODULES[name], len(messages[0]), "warnings per path, both sets of 3 files reproduced")
    print("All repeated compilations used the default Lean kernel and unmodified input files.")
