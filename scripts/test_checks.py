#!/usr/bin/env python3
"""Small negative controls for the static checks. Only a temporary copy is edited."""

from contextlib import contextmanager, redirect_stdout
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import check
import compare


@contextmanager
def replace_once(path, before, after):
    original = path.read_text(encoding="utf-8")
    check.require(before in original, f"Missing test fixture in {path}")
    try:
        path.write_text(original.replace(before, after, 1), encoding="utf-8")
        yield
    finally:
        path.write_text(original, encoding="utf-8")


def inspect_failure():
    try:
        with redirect_stdout(io.StringIO()):
            check.inspect()
    except SystemExit as exc:
        return str(exc)
    return ""


def source_failure():
    run = subprocess.run([sys.executable, "scripts/sources.py"], cwd=check.ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.stdout if run.returncode else ""


def run_cases(folder):
    solution = "public import ArchimedeanHeightPairing"
    tests = [
        ("Solution.lean", solution, solution + "\nimport Challenge", "Invalid Solution import"),
        ("Solution.lean", solution, solution + "\nsorry", "forbidden token"),
        ("Solution.lean", solution, solution + "\n" * 2001, "2000 lines"),
        ("Challenge.lean", "public import Mathlib.LinearAlgebra.Complex.FiniteDimensional",
         "public import ArchimedeanHeightPairing", "Unexpected Challenge import"),
        ("Challenge.lean", " by sorry", " by exact rfl", "Challenge holes"),
        ("comparator.json", "Classical.choice", "sorryAx", "axiom list"),
        ("comparator.json", '"challenge_module":', '"external_kernels": {}, "challenge_module":',
         "Unexpected Comparator configuration"),
        ("comparator.json", '"challenge_module":', '"enable_nanoda": false, "challenge_module":',
         "Unexpected Comparator configuration"),
    ]
    sources = [
        ("vendor/Homogenization/Ambient/Basic.lean", "module",
         "module ", "inventory mismatch"),
        ("vendor-licenses/coarse-graining/upstream.json", '"96f2c39f',
         '"06f2c39f', "inventory mismatch"),
        ("vendor/Hironaka/Resolution/Analytic/Wlo09/GlobalObjects.lean", "module",
         "module ", "inventory mismatch"),
        ("vendor-licenses/hironaka/upstream.json", '"changed": false',
         '"changed": true', "flag mismatch"),
        ("vendor-licenses/calabiyau/NOTICE", "Copyright", "Changed", "Changed license or notice"),
        ("vendor-licenses/lake/SOURCE.txt", "Cli  ", "Cli-old  ", "Lake revision mismatch"),
        ("vendor-licenses/upstream.json", '"OAI.Analysis.NodalLength.Carleman": "',
         '"OAI.Analysis.NodalLength.Carleman": "0', "inventory mismatch"),
    ]
    for cases, failure in ((tests, inspect_failure), (sources, source_failure)):
        check.require(not failure(), "Unmodified copy did not pass")
        for path, old, new, reason in cases:
            with replace_once(folder / path, old, new):
                msg = failure()
                check.require(reason in msg, f"Expected {reason} for {path}, got {msg}")
                print("Detected", reason, "in", path)

    seen = []

    def capture(args, **kwargs):
        config = json.loads(Path(args[-1]).read_text(encoding="utf-8"))
        seen.append((args[:-1], config, kwargs))

    with patch.object(sys, "argv", ["scripts/compare.py"]), \
            patch.object(compare.subprocess, "run", side_effect=capture):
        compare.main()
    expected = (["lake", "comparator", "--config"], check.comparator_config(),
                {"cwd": folder, "check": True})
    check.require(seen == [expected], "Unexpected Comparator invocation")
    print("Verified default-only Comparator invocation without starting a checker")


def main():
    root = check.ROOT
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for src in ("ArchimedeanHeightPairing", "vendor", "vendor-licenses", "scripts"):
            shutil.copytree(root / src, folder / src, ignore=shutil.ignore_patterns("__pycache__"))
        for src in (*check.CONFIG, "Challenge.lean", "ArchimedeanHeightPairing.lean", "Solution.lean"):
            shutil.copyfile(root / src, folder / src)
        try:
            check.ROOT = folder
            run_cases(folder)
        finally:
            check.ROOT = root


if __name__ == "__main__":
    main()
