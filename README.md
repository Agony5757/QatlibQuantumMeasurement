# Qatlib Quantum Measurement

Lean formalizations of quantum measurement and inference. This repository pins the published Qatlib dependency and holds its own Lean source and paper metadata.

- **C01** covers quantum state tomography. Paper work starts with parallel proposals, then proceeds through independent source review and proof refinement.
- **C05** covers quantum state discrimination and hypothesis testing. Verified upstream declarations unlock dependent tasks.

The candidate lists and execution record live in [workflow](workflow/). A proposal records the fixed paper source, claim, supporting result and verification status. Ordinary consumers exercise the compiled interfaces. Build, source lint and an independent axiom audit run in this repository's CI.

## Original papers

The [C01 Wave 13 source manifest](workflow/c01-wave13-paper-sources.json) lists the ten papers in the [short-term plan](https://github.com/Agony5757/QatlibQuantumMeasurement/issues/3) in reading order. Each entry records the Paper and QAtlas work IDs, arXiv edition, original PDF URL, SHA-256, and reading locator. Listing is offline and checks the selection against the [admitted C01 roster](workflow/c01-frozen-roster.json), Wave 13 reviews and available Metadata Paper records.

Run these commands from the repository root with Python 3.11 or newer. The listing command can run before installing the CLI.

```sh
python3 scripts/fetch_papers.py --list
python3 -m venv .paper-tools
. .paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python scripts/fetch_papers.py --download .papers
```

The downloader first calls `qatlas parser <versioned-arxiv-id> -o <temporary-directory>`. If the parser fails to provide the pinned bytes, the downloader retries via the manifest's versioned PDF URL. This covers cases such as `quant-ph/0611244v1`, where CLI 0.34.0 can follow arXiv metadata to v2. Both routes verify the PDF header and frozen SHA-256 before moving the file into the download directory. Subsequent runs verify cached copies. For example, `quant-ph/9703026v1` is saved as `quant-ph__9703026v1.pdf`. Failed editions are reported individually and can be retried with the same command.

The original PDF downloads use public arXiv access. To check the registry's work IDs, configure your QAtlas account and run the registry check. The registry identifies the work across editions, and the PDF digest verifies the specific edition used here.

```sh
qatlas config set server_url https://qatlas.chenzhaoyun.com
qatlas auth login
python scripts/fetch_papers.py --check-registry
```
