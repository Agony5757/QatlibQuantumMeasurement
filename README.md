<div align="center">

# Qatlib · Quantum measurement and inference

[简体中文](README.zh.md) · [Papers](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMeasurement) · [Findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMeasurement&tab=errata) · [Dependencies & builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) · [Apache-2.0](LICENSE)

</div>

> [!WARNING]
> **Rapid development · Unstable.** Changes land on `main` after local checks and claim review. Repository-wide checks may still be running. Module paths, theorem statements and coverage can change. Pin a verified commit for reproducible work.

The library studies how measurement outcomes constrain an unknown quantum state. It covers state tomography, state discrimination, quantum hypothesis testing and quantum metrology.

The [paper index](metadata/papers.json) links each record to its source edition, Lean declarations and proof coverage. Check the hypotheses and remaining gaps before reusing a result.

## Using this library

Install [elan](https://github.com/leanprover/elan), then clone the repository and enter its root directory.

```sh
git clone https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement.git
cd QatlibQuantumMeasurement
```

The [toolchain](lean-toolchain) selects Lean 4.35.0. [Qatlib v2026.12.11](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.11) is the only direct [Lake dependency](lakefile.toml). You can build this library without cloning other domain repositories.

For the example state, two choices of measurement phase give Born probabilities of 2/3 and 7/12.

```lean
import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher

#check QatlibQuantumMeasurement.Papers.AdaptiveDim20.pair_born_quadratures
```

[Theorem source](QatlibQuantumMeasurement/Papers/AdaptiveDim20/PairFisher.lean)

To build just this module, inspect its dependencies, fetch the required cache entries and then run Lake.

```sh
python3 -B scripts/check.py plan --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
python3 -B scripts/check.py cache --target QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
lake build +QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
```

## Papers and findings

We select original research with at least one theoretical claim that can be stated precisely and tested by proof or counterexample. We skip purely empirical reports without such claims. Reviews, surveys, tutorials, lecture notes and textbooks help us locate primary sources.

**Checking the paper itself is a core task.** We test assumptions, proof steps and boundary cases. When a claim fails, we record the source location, affected claims, counterexample or derivation and any verified correction in the paper’s `errata`. A proof gap alone does not refute a claim.

We grade each claim and the paper before integration. We aim for A (full coverage). B and C identify partial results and their limits. D marks an unproved target and cannot count as a delivered proof. A counterexample or a corrected theorem is a separate result.

Each [paper record](metadata/papers) stores findings in `errata`. The record distinguishes confirmed defects, documented observations and cases where review found no defect. [Open an issue](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/issues/new) with the source edition, page or equation, and supporting evidence.

### Source editions

With Python 3.11 or later, list the default selection from the [source list](workflow/c01-wave13-paper-sources.json) before downloading. The downloader verifies each file against its recorded SHA-256 digest.

```sh
python3 -m venv ../QatlibQuantumMeasurement-paper-tools
. ../QatlibQuantumMeasurement-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --list
python -B scripts/fetch_papers.py --download ../QatlibQuantumMeasurement-papers
```

### C01 batch 10 sources

The [batch 10 source list](workflow/c01-batch10-w08-05-paper-sources.json) fixes the eight W08.05 editions and their reading targets. Retrieve and verify them in the same Python environment:

```sh
python -B scripts/fetch_papers.py --batch batch10-w08-05 --list
python -B scripts/fetch_papers.py --batch batch10-w08-05 --download ../QatlibQuantumMeasurement-papers
```

### C01 batch 11 sources

The [batch 11 source list](workflow/c01-batch11-continuous-01-paper-sources.json) fixes `1302.4459v1` and its secant-rank, sphericity and exceptional-state targets. Retrieve and verify it in the same Python environment:

```sh
python -B scripts/fetch_papers.py --batch batch11-continuous-01 --list
python -B scripts/fetch_papers.py --batch batch11-continuous-01 --download ../QatlibQuantumMeasurement-papers
```

### Quantum metrology sources

The [Bures metric example](metadata/papers/BuresRank16.json) treats a diagonal qubit family at a change in rank. The [fidelity susceptibility record](metadata/papers/FidSuscQFI14.json) includes three counterexamples. Both records describe the scope and limits of their proofs.

See the [source list](workflow/c06-transfer-paper-sources.json) and [edition checks](workflow/source-reviews/C06-transfer.json). Use the same Python environment to retrieve these two papers.

```sh
python -B scripts/fetch_c06.py --list
python -B scripts/fetch_c06.py --download ../QatlibQuantumMeasurement-papers
```

## Versions and paper browser

The [paper browser](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumMeasurement) indexes papers, theorems and findings from this repository’s latest [`vYYYY.M.N` tag](https://github.com/quantum-atlas-ai/QatlibQuantumMeasurement/tags). Each repository increments `N` independently within a UTC month. Pin a tag or commit for reuse. The `main` branch may contain newer work.

Paper-specific theorems live under `QatlibQuantumMeasurement/Papers/<PaperId>/`. Shared interfaces belong in `Concepts/` or `Foundations/` as needed. Each [Metadata v4 paper record](metadata/papers) links the original claims, Lean declarations and findings. See the [maintenance guide](.agents/skills/qatlib-paper-library/SKILL.md).

Transferred modules preserve existing declaration names where possible. Import the local module path and use the exact theorem name shown in the paper browser. Some declarations retain the `Qatlib.Papers.` prefix.

## Verification

The [version record](workflow/baseline.json) pairs [Qatlib v2026.12.11](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.11) with [Metadata v2026.12.11](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.11). The [Lake manifest](lake-manifest.json) fixes transitive dependencies.

Two independent workflows run on relevant changes to `main` or on manual dispatch. [Metadata validation](.github/workflows/verify.yml) checks records against the pinned schemas and verifies indexes and browser data. Metadata-only changes require no compilation. [Lean verification](.github/workflows/lean.yml) builds the theorem library once and reuses its artifacts to audit transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

With the same toolchain and dependency lock, main builds can reuse a prior successful library build. Lake checks the traces and rebuilds stale modules. Run the Lean workflow manually to rebuild this library from the pinned upstream caches.

Use Python 3.11 or later with `jsonschema>=4.18,<5` and set `METADATA_CHECKOUT` to a local checkout of the Metadata version above. Run the checks you need.

```sh
python3 -B scripts/check_metadata.py --reference "$METADATA_CHECKOUT"
```

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)
