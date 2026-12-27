# Verification record

The checked entry point is [Applications](Applications.lean). The exact signatures printed by Lean are in [signatures.txt](signatures.txt), and the follow-up kernel check is in [replay.txt](replay.txt).

* Lean (version 4.34.1, x86_64-w64-windows-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
* Mathlib revision [d13f23b723b8](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
* OpenAI math revision [0364b3e06d1c](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)
* 3303 selected upstream Lean modules compiled from source, including 8 files with documented changes.
* 131 application modules compiled locally.
* 37 named theorem targets audited by following dependencies in their proof terms.
* 246,005 reachable declarations in the combined graph, of which 77,934 are in the OAI namespace.
* 1,188 declarations rechecked in a separate kernel replay over the compiled upstream environment. All 37 original theorem types and proof terms matched the replay.
* Mathlib and its pinned dependencies came from an existing local Mathlib cache.

The final result files instantiate the geometric and logarithmic inputs. The specializations and the period comparison proofs use the source adaptations documented in [PATCHES.md](PATCHES.md).

The graph walk accepts only propext, Classical.choice and Quot.sound. The extra kernel replay starts from the compiled Mathlib and OpenAI dependencies, rechecks all reachable declarations outside that base and compares the selected proof terms and types with the originals. The full empty-environment replay of the foundational library was not performed for this package.

The source list in [sources.json](sources.json) identifies the individual upstream Git blobs, result hashes for every adapted source, local SHA-256 hashes and dependency graph. The published runner follows the same import order constraints and toolchain as the local build. The original check used a resumable local scheduler on Windows.
