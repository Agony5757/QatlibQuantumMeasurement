# Paper metadata

`papers/` and `units/` hold reviewed records. The manifest pins the exact Lean
revision assessed for coverage. Work in progress stays in `proposals/` until
source, hypothesis and proof checks support a binding.

Use `scripts/metadata.py --reference <checkout> --indexes` with the pinned
Metadata tools on the compiled library to regenerate the indexes and reader.
On `main`, the schema check validates the stored records and browser indexes
independently of compilation. The separate Lean workflow builds the library
and audits the transitive axioms of its declarations.
