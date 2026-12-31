# Archimedean height pairing

Lean 4 formalization accompanying Junyu Cao, [*The Archimedean height pairing for differential forms on degeneration of Riemann surfaces*](https://arxiv.org/abs/2603.04802), arXiv:2603.04802.

[Independent statements](Challenge.lean) · [Proofs](ArchimedeanHeightPairing.lean) · [Solution](Solution.lean) · [Comparator targets](comparator.json) · [Palomar metadata](formalization.yaml) · [Proof audit](proof-audit.json)

## Build and check

Use [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependencies.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
python3 scripts/check.py --audit
python3 scripts/compare.py
```

The audit rebuilds the local libraries, matches the statements in separate environments, and checks the proof dependencies and axiom reports against the committed audit. The audit defaults to two Lean threads. On Linux, [limited.py](scripts/limited.py) can optionally enforce a memory budget. The Comparator command uses Lean’s default kernel.

Only `Challenge.lean` contains deliberate proof placeholders. `Solution` imports the proofs independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Additional checks

```sh
python3 scripts/check.py
python3 scripts/check-lean-sources.py
python3 scripts/test_checks.py
python3 scripts/notices.py
python3 scripts/paths.py
ruby scripts/validate-formalization.rb formalization.yaml
```

The Python scripts check the source inventory and proof fingerprint, scan the Lean modules, run negative tests, verify notices and print proof paths. The Ruby script checks the metadata against the Comparator targets.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [dependency notices](vendor-licenses/README.md).
