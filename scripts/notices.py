"""Verify adaptation notices and pinned Lake licence files."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

import check


def main():
    files = json.loads(check.read("vendor-licenses/sources.json"))["files"]
    count, edited = Counter(), Counter()
    reviewed = {"coarse-graining", "hironaka", "calabiyau", "openai-math", "pshd-lean"}
    for path, entry in files.items():
        key = entry["source"]
        count[key] += 1
        if "modified_sha256" not in entry:
            continue
        edited[key] += 1
        if key in reviewed:
            header = "\n".join(check.read(Path("vendor") / path).splitlines()[:20])
            check.require(re.search(r"Adapted |Ported from", header),
                          f"Missing adaptation notice in {path}")
    for k in sorted(count):
        print(f"{k} {count[k]} files, {edited[k]} changed, {count[k] - edited[k]} verbatim")
    print(sum(edited[k] for k in reviewed), "modified files with a notice in their first 20 lines")
    print(sum(count.values()), "files,", sum(edited.values()), "changed,",
          sum(count.values()) - sum(edited.values()), "verbatim")
    record = dict(line.split(": ", 1) for line in check.read(
        "vendor-licenses/tauceti/SOURCE.txt").splitlines() if ": " in line)
    tau = check.ROOT / ".lake/packages/TauCeti"
    data = subprocess.check_output(["git", "-C", tau, "show", record["Commit"] + ":" + record["Path"]])
    check.require(hashlib.sha256(data).hexdigest() == record["Upstream SHA-256"], "Sphere source mismatch")
    check.require((tau / "LICENSE").read_bytes() == (check.ROOT / "vendor-licenses/tauceti/LICENSE").read_bytes(),
                  "Missing or incorrect TauCeti licence")
    for name in ("Challenge.lean", "ArchimedeanHeightPairing/Fibration/Sphere.lean"):
        text = check.read(name)
        check.require("The Tau Ceti contributors" in text and "vendor-licenses/tauceti" in text,
                      f"Missing TauCeti notice in {name}")
    print("Sphere source and licence checked for the two local extracts")
    for pkg in sorted(json.loads(check.read("lake-manifest.json"))["packages"], key=lambda p: p["name"]):
        key, rev = pkg["name"], pkg["rev"]
        folder = check.ROOT / ".lake/packages" / key
        local = (folder / "LICENSE").read_bytes()
        git = subprocess.check_output(["git", "-C", folder, "show", rev + ":LICENSE"])
        check.require(local == git, f"Licence mismatch in {key}")
        print(key, rev, "LICENSE SHA-256", hashlib.sha256(local).hexdigest())


if __name__ == "__main__":
    main()
