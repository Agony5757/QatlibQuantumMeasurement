# Qatlib Quantum Measurement

Lean formalizations of quantum measurement and inference. This repository pins the published Qatlib dependency and holds its own Lean source and paper metadata.

- **C01** covers quantum state tomography. Paper work starts with parallel proposals, then proceeds through independent source review and proof refinement.
- **C05** covers quantum state discrimination and hypothesis testing. Verified upstream declarations unlock dependent tasks.

The candidate lists and execution record live in [workflow](workflow/). A proposal records the fixed paper source, claim, supporting result and verification status. Ordinary consumers exercise the compiled interfaces. Build, source lint and an independent axiom audit run in this repository's CI.

## Original papers

The source manifests list the selected papers for [Wave 13](workflow/c01-wave13-paper-sources.json), [Wave 14](workflow/c01-wave14-paper-sources.json), [Wave 15](workflow/c01-wave15-paper-sources.json), [Wave 16](workflow/c01-wave16-paper-sources.json), [Wave 17](workflow/c01-wave17-paper-sources.json), [Wave 18](workflow/c01-wave18-paper-sources.json), [Wave 19](workflow/c01-wave19-paper-sources.json), [Wave 20](workflow/c01-wave20-paper-sources.json), [Wave 21](workflow/c01-wave21-paper-sources.json), [Wave 22](workflow/c01-wave22-paper-sources.json), [Wave 23](workflow/c01-wave23-paper-sources.json), [Batch 2 (`W08.01`)](workflow/c01-batch2-w08-01-paper-sources.json), [Batch 3 (`adaptive-01`)](workflow/c01-batch3-adaptive-01-paper-sources.json), [Batch 4 (`W08.02`)](workflow/c01-batch4-w08-02-paper-sources.json), [Batch 5 (`adaptive-02`)](workflow/c01-batch5-adaptive-02-paper-sources.json), [Batch 6 (`W08.03`)](workflow/c01-batch6-w08-03-paper-sources.json), [Batch 7 (`compressed-01`)](workflow/c01-batch7-compressed-01-paper-sources.json), [Batch 8 (`W08.04`)](workflow/c01-batch8-w08-04-paper-sources.json), and [Batch 9 (`confidence-01`)](workflow/c01-batch9-confidence-01-paper-sources.json). Each entry records the Paper and arXiv work IDs, exact edition, original PDF URL, SHA-256, and reading locator. The QAtlas work ID is included when the registry hosts the work. The manifest records the original PDF title and includes the frozen catalogue title when it differs. Listing works offline and checks each selection against the [admitted C01 roster](workflow/c01-frozen-roster.json), available wave/batch reviews, and available Metadata Paper records.

Wave 23 includes all twelve fixed editions (including DualMeter23, Subcycle23, PureUDA23, and GHZUnique25) with Lean modules, ordinary consumers, and Metadata v4 records. Batch 2 (`batch2-w08-01`) upgrades eight earlier papers (Tasnadi08, DeBurgh08, PureEntEst07, SingleApp07, SchattenConv07, IterState07, Ling08, and PartialMUB08) with new Lean modules, ordinary consumers, errata witnesses, and re-scored Metadata v4 records. Batch 3 (`batch3-adaptive-01`) adds first-entry formalizations for WeakTrans17 (`1710.05779v1`) and SinglePrep21 (`2101.01442v1`) with ordinary consumers, errata witnesses, and Metadata v4 records. Batch 4 (`batch4-w08-02`) upgrades eight earlier papers (LocalProj09, CSQST10, DispPhoton09, EquidistQST09, Nunn09, RandUnitary09, SingleCopy09, and BlumeKohout10) with new Lean modules, ordinary consumers, errata witnesses, and re-scored Metadata v4 records. Batch 5 (`batch5-adaptive-02`) adds first-entry formalizations for six C01 adaptive-group papers (NeuralShadow24, SparseCircuit24, PauliAlloc24, AuxSystem25, PauliPureOpt26, and BaganMixed03) with ordinary consumers, errata witnesses, and Metadata v4 records. Batch 6 (`batch6-w08-03`) upgrades eight earlier papers (Yamagata11, PetzRuppert12, Toth10, HeraldedQST10, HighEffQST10, DeFinettiQST10, ErrorProb10, and FirstOrder10) with nine new Lean modules, ordinary consumers, eight confirmed errata witnesses, and re-scored Metadata v4 records. Batch 7 (`batch7-compressed-01`) adds the first-entry formalization for ParamQST24 (`2407.12916v1`) across two Lean modules covering induced norms, RIP recovery, support identification, NMR sub-Gaussian Fourier sparsity, fermionic Chebyshev–Bessel expansions, Choi–PTM channel tomography, four confirmed errata witnesses (`e001`–`e004`), an ordinary consumer, and Metadata v4 records. Batch 8 (`batch8-w08-04`) upgrades eight earlier papers (CramerMPS10, PauliLowRank11, LocalMLE11, JointSIC11, ChrRenner12, CVCompSens11, SelfCalTomog12, and NgEnglert12) with eight new Lean modules (+206 public theorems), ordinary consumers, thirteen confirmed errata (`e001`–`e004`), and re-scored Metadata v4 records. Batch 9 (`batch9-confidence-01`) adds first-entry formalizations for three C01 confidence-group papers (Zapatrin04 `quant-ph/0403105v1`, RootInv03 `quant-ph/0312042v1`, and DistPLS26 `2604.09775v1`) across three new Lean modules (+28 public theorems), ordinary consumers, eight confirmed errata (`e001`–`e004`), and Metadata v4 records.

Run these commands from the repository root with Python 3.11 or newer. Listing works before installing the CLI. The default is Wave 13. Use `--wave` or `--batch` to reproduce a particular selection.

```sh
python3 scripts/fetch_papers.py --wave 13 --list
python3 scripts/fetch_papers.py --wave 14 --list
python3 scripts/fetch_papers.py --wave 15 --list
python3 scripts/fetch_papers.py --wave 16 --list
python3 scripts/fetch_papers.py --wave 17 --list
python3 scripts/fetch_papers.py --wave 18 --list
python3 scripts/fetch_papers.py --wave 19 --list
python3 scripts/fetch_papers.py --wave 20 --list
python3 scripts/fetch_papers.py --wave 21 --list
python3 scripts/fetch_papers.py --wave 22 --list
python3 scripts/fetch_papers.py --wave 23 --list
python3 scripts/fetch_papers.py --batch batch2-w08-01 --list
python3 scripts/fetch_papers.py --batch batch3-adaptive-01 --list
python3 scripts/fetch_papers.py --batch batch4-w08-02 --list
python3 scripts/fetch_papers.py --batch batch5-adaptive-02 --list
python3 scripts/fetch_papers.py --batch batch6-w08-03 --list
python3 scripts/fetch_papers.py --batch batch7-compressed-01 --list
python3 scripts/fetch_papers.py --batch batch8-w08-04 --list
python3 scripts/fetch_papers.py --batch batch9-confidence-01 --list
python3 -m venv .paper-tools
. .paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python scripts/fetch_papers.py --wave 23 --download .papers
python scripts/fetch_papers.py --batch batch2-w08-01 --download .papers
python scripts/fetch_papers.py --batch batch3-adaptive-01 --download .papers
python scripts/fetch_papers.py --batch batch4-w08-02 --download .papers
python scripts/fetch_papers.py --batch batch5-adaptive-02 --download .papers
python scripts/fetch_papers.py --batch batch6-w08-03 --download .papers
python scripts/fetch_papers.py --batch batch7-compressed-01 --download .papers
python scripts/fetch_papers.py --batch batch8-w08-04 --download .papers
python scripts/fetch_papers.py --batch batch9-confidence-01 --download .papers
```

The downloader first calls `qatlas parser <versioned-arxiv-id> -o <temporary-directory>`. If the parser fails to provide the pinned bytes, the downloader retries via the manifest's versioned PDF URL. This covers cases such as `quant-ph/0611244v1`, where CLI 0.34.0 can follow arXiv metadata to v2. Both routes verify the PDF header and frozen SHA-256 before moving the file into the download directory. Subsequent runs verify cached copies. For example, `quant-ph/9703026v1` is saved as `quant-ph__9703026v1.pdf`. Failed editions are reported individually and can be retried with the same command.

The original PDF downloads use public arXiv access. To check the registry's work IDs, configure your QAtlas account and run the registry check. It reports pending IDs for works the registry has yet to host. The registry identifies the work across editions, and the PDF digest verifies the specific edition used here.

```sh
qatlas config set server_url https://qatlas.chenzhaoyun.com
qatlas auth login
python scripts/fetch_papers.py --wave 23 --check-registry
```
