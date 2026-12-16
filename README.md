# Quantum measurement and inference

[简体中文](README.zh.md) · [Plan #1](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/1) · [Ledger #15](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/15) · [Apache-2.0](LICENSE)

This library covers state tomography, state discrimination, hypothesis testing and quantum metrology. The [paper index](metadata/papers.json) contains 317 records. Some cover selected results only. Each record describes its scope and open obligations.

This domain has 718 candidates in the 10,000-work intake. The independent [C01 screening record](workflow/c01-frozen-roster.json) retains its original scope. [Quantum Dynamics](https://github.com/quantum-atlas-ai/QatlibQuantumDynamics/issues/1) owns C09 batches 118–130. References in earlier surveys do not open new batches. See [assignments to other domains](workflow/assigned-elsewhere.csv). Run `python3 -B scripts/check_assignment.py` to check for duplicate review work.

Build this domain library independently. Qatlib provides common definitions, algorithm interfaces and Zoo papers. Domain-specific results and their evidence live here. Consult Metadata for references without installing other domain repositories. [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates) are available separately.

The [version lock](workflow/baseline.json) pairs Qatlib v2026.12.10 with Metadata v2026.12.10 (schema v4).

## Using a result

Install [elan](https://github.com/leanprover/elan) and work in the repository root. Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The only direct package dependency is [Qatlib](https://github.com/quantum-atlas-ai/qatlib).

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
python3 -B scripts/check.py cache --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
lake build +QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

```lean
import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

[Consumer example](verification/AdaptiveHighDimConsumer.lean) · For the test state in AdaptiveDim20, two selected Born probabilities are 2/3 and 7/12.

## Pinned papers

The [source roster](workflow/c01-batch9-confidence-01-paper-sources.json) records the selected editions. From the repository root, use Python 3.11 or later to list and download the same selection. The downloader verifies SHA-256 digests. You can replace the batch selector with `--wave 23`.

```sh
python3 -m venv ../QatlibQuantumMeasurement-paper-tools
. ../QatlibQuantumMeasurement-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list --batch batch9-confidence-01
python -B scripts/fetch_papers.py --download ../QatlibQuantumMeasurement-papers --batch batch9-confidence-01
```

The [C06 metrology roster](workflow/c06-transfer-paper-sources.json) fixes two editions. [BuresRank16](metadata/papers/BuresRank16.json) treats a diagonal qubit family at a rank change. [FidSuscQFI14](metadata/papers/FidSuscQFI14.json) includes three counterexamples. Both records give the proof limits. The C01 selection is unchanged. Use the same pinned Python environment.

```sh
python -B scripts/fetch_c06.py --list
python -B scripts/fetch_c06.py --download ../QatlibQuantumMeasurement-papers
```

Treat surveys, textbooks and other secondary sources as background. Before opening an independent proof task, identify the primary research article, fix its edition and cite the exact claim. [C06 source reviews](workflow/source-reviews/C06-transfer.json) record that check for both papers.

## Full verification

The first build also prepares locked upstream dependencies. For library-wide verification, use the commands below. The full set of checks is in [GitHub Actions](.github/workflows/verify.yml).

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/AdaptiveHighDimConsumer.lean
```

[Upstream pins](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
