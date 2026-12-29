# Verification record

The combined entry point is [FullLibrary.lean](FullLibrary.lean). The exact [types and axiom lists](signatures.txt) and [application replay output](replay.txt) are included. The number of audit targets includes lemmas, equivalent statements, and generalizations.

* Lean 4.34.1, Mathlib revision [d13f23b723b8](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
* OpenAI math revision [0364b3e06d1c](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15).
* 3,314 selected upstream Lean modules built from source, including eight files with [documented changes](PATCHES.md).
* 181 local Lean modules in the selected import graph.
* 65 named theorem targets checked by following proof terms.
* 247,301 reachable declarations including 78,275 in the OAI namespace. The only reachable axioms were propositional extensionality, classical choice, and quotient soundness.
* 1,801 declarations resubmitted to Lean's kernel over the compiled Mathlib and upstream imports listed in [upstream.txt](upstream.txt). The selected theorem types and proof terms were checked individually against the originals.

This record covers application replay over compiled imports. The earlier empty-environment attempt on a subset of the results was interrupted by memory pressure. No complete empty-environment replay is asserted in this version.

The development used an existing pinned Mathlib cache and resumable compilation on Windows. The [source manifest](sources.json) contains the original upstream Git blob IDs, the adapted source hashes, the local SHA-256 digests and the dependency graph. The published runner checks those source bytes and follows the same import dependencies. These checks concern formal statements. The mathematical interpretation and priority of the results remain open to independent review.
