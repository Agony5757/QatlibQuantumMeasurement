# Qatlib Quantum Measurement

Lean formalizations of quantum measurement and inference. This repository pins the published Qatlib dependency and holds its own Lean source and paper metadata.

- **C01** covers quantum state tomography. Paper work starts with parallel proposals, then proceeds through independent source review and proof refinement.
- **C05** covers quantum state discrimination and hypothesis testing. Verified upstream declarations unlock dependent tasks.

The candidate lists and execution record live in [workflow](workflow/). A proposal records the fixed paper source, claim, supporting result and verification status. Ordinary consumers exercise the compiled interfaces. Build, source lint and an independent axiom audit run in this repository's CI.
