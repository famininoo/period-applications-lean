# Provenance and changes to dependency sources

## Period library

The upstream snapshot is [OpenAI math, 0364b3e06d1c3b91010358658966a9ae79491f15](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), distributed under the [Apache License 2.0](LICENSE-APACHE-2.0). The Lean theorem library is used at source level. The proof adaptations below address high memory use during kernel conversion checks. The original checkout remains read only.

[`sources.json`](sources.json) records the original Git blob IDs and, for each affected module, the SHA-256 digest of the result. [`selected_source.py`](selected_source.py) describes the transformation. With the sources present, `python check.py --check-sources` materializes the files in `build/source`. Any file can then be compared with the corresponding original under `.inputs/math/lean`.

Two files omit declarations which do not enter the proofs. In both cases the omitted text is replaced by blank lines so that positions remain unchanged.

* [`Deep/Relative/ChartModel.lean`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Deep/Relative/ChartModel.lean#L164-L167) omits `toBundle_apply`.
* [`Deep/Absolute/PPOmegaAction.lean`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPOmegaAction.lean#L68-L96) omits `trunc_preserves` and `snTruncate_zero`. The comparison uses the separate transport lemmas in `Deep/Absolute/ComparisonProof.lean`.

The other six changes use explicit intermediate equalities or equivalences. None adds an axiom. The replacement fragments or files are included under [`proof_replacements`](proof_replacements/). Each carries a modification notice. The short packaging notice is removed by the staging script when reconstructing the exact source bytes checked locally.

| Module | Change |
|---|---|
| `Geo.Katz.Fiber` | Factor the private `bridge` proof through general diagram identities and heterogeneous equality. The statement is unchanged. The method follows the comparison of two presentations in [`IteratedPeriods/GaussManinFiltration.lean`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/IteratedPeriods/GaussManinFiltration.lean#L50-L131). |
| `Deep.Absolute.UnitComparison` | Separate the degree-one symbol, its projection to the truncation and transport through the cohomology map. The interface `TateCalculation.assemblyStep` is unchanged. |
| `Deep.Absolute.PPProjective` | Introduce `hyperView` over general sheaf coefficients as an application of `Piece.view`. Transport the equality in `openView_snJ` in several steps. |
| `Deep.Frob.RelayEval` | Make the inverse of the comparison equivalence explicit in `fromN_eq_open` and `Supplies.agrees`. Cancel the inverse using the equivalence law. |
| `Deep.Relative.Reflect` | Use the same inverse at `openClass_mapN`, and express the agreement of views using heterogeneous equality when constructing a ticket. |
| `Geo.Deligne.MixedLog` | Transfer the result across the evaluated diagrams with explicit equality and heterogeneous equality lemmas. The public `outcome` statement is unchanged. |

[`PeriodInputs.lean`](PeriodInputs.lean) instantiates seven needed assembly steps directly. It uses the applications in `Proofs.CommonPeriodFields`, `Proofs.ComparisonAndExponentials` and `Proofs.PeriodComparison` as the reference. This avoids building unrelated conclusions grouped into those modules.

The local path and matrix arguments build on OpenAI's `Curves/Integrals/LiStep.lean` and related files. Adaptations are identified in `Poly/Path.lean`, `Poly/Depth.lean`, `Poly/Frame.lean` and `Strict/Motion.lean`. The attribution and license above also cover the modified upstream material.

## Mahler measure API

The Formal Conjectures Authors are credited in the imported [Mahler measure definitions](FormalConjecturesForMathlib/Analysis/MvPolynomial/MahlerMeasure.lean) and [statement adapter](Strict/Target.lean). These are based on [google-deepmind/formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), Apache 2.0. The adapter includes the value set and the proposition only. It does not import a proof of the conjecture or a statement with an admitted proof.

## Verification scope

The build checks the imported Lean theorems needed for these applications. It does not constitute a review of all OpenAI preprints, nor a recheck of the complete Birch and Swinnerton-Dyer development. The period library and its arithmetic tensor geometry are the upstream inputs here. See the project README and verification report for the exact scope of the mechanical checks.
