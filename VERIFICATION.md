# Verification record

The combined entry point is [FullLibrary.lean](FullLibrary.lean). The exact [types and axiom lists](signatures.txt) and [application replay output](replay.txt) are included. The number of audit targets includes lemmas, equivalent statements, and generalizations.

* Lean 4.34.1, Mathlib revision [d13f23b723b8](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
* OpenAI math revision [0364b3e06d1c](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15).
* 3,318 selected upstream Lean modules built from source, including eight files with [documented changes](PATCHES.md).
* 206 local Lean modules in the selected import graph.
* 84 named theorem targets checked by following proof terms.
* 247,666 reachable declarations including 78,388 in the OAI namespace. The only reachable axioms were propositional extensionality, classical choice, and quotient soundness.
* 1,997 declarations resubmitted to Lean's kernel over the compiled Mathlib and upstream imports listed in [upstream.txt](upstream.txt). The selected theorem types and proof terms were checked individually against the originals.

## Additional kernel check with a smaller precompiled base

The [extended replay](extended-replay.txt) starts from the 163 root imports in [foundation.txt](foundation.txt). Their transitive source closure contains 2,575 of the 3,318 upstream modules, together with their Mathlib imports. This leaves 743 upstream modules outside that base. The checker recomputed the same proof graph, resubmitted all **22,067** reachable declarations outside the base and compared the types and proof terms of all **84** targets. All checks passed. The two replay counts overlap.

After building the package, the following command reproduces the extended check in a POSIX shell.

```sh
lake env python3 check.py --resume --over foundation.txt --replay FullLibrary $(cat theorems.txt)
```

Full replay from an empty environment remains unverified. The attempt covering all 247,666 reachable declarations stopped when the checking process reached a local memory guard at about 31 GiB of private committed memory. A separate attempt with a 1,886-module upstream base also reached its memory guard. These interrupted runs are excluded from the successful checks above.

The development used an existing pinned Mathlib cache and resumable compilation on Windows. The [source manifest](sources.json) contains the original upstream Git blob IDs, the adapted source hashes, the local SHA-256 digests and the dependency graph. The published runner checks those source bytes and follows the same import dependencies. These checks concern formal statements. The mathematical interpretation and priority of the results remain open to independent review.
