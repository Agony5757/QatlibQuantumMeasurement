# Paper metadata

`papers/` and `units/` hold reviewed records. The manifest pins the exact source
versions and the Lean revision assessed for coverage. Work in progress stays in
`proposals/` until source, hypothesis and proof checks support a binding.

CI compiles the library, exports the public declarations using the pinned Metadata
tools, builds the Paper, Unit and Theorem indexes, and validates the resulting
snapshot. The verified workflow publishes the generated snapshot as an artifact in
this private repository.
