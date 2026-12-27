import Poly.Direct
import PeriodInputs

/-!
# Strong polylogarithm over the closed disk at algebraic arguments
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate

noncomputable section
namespace Polylog.Selected

/-- Chatterjee's strong polylogarithm conjecture at every weight at least two.
The values are given by the series, including on the unit circle. -/
theorem strong_polylog_series {ι : Type} {k : ℕ} (hk : 2 ≤ k) (z : ι → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (z i)) (hn : ∀ i, ‖z i‖ ≤ 1)
    (hi : LinearIndependent ℚ (fun i => series k (z i))) :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ι => i.elim 1 (fun a => series k (z a))) := by
  let _ : FreeLine := FreeLine.assembled
  let _ : GeometricGeneric := PeriodInputs.generic
  exact strong_series PeriodInputs.paths hk z ha hn hi

/-- The same result at all positive weights, using the principal logarithm
as the convention for weight one. -/
theorem strong_polylog {ι : Type} {k : ℕ} (hk : 1 ≤ k) (z : ι → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (z i)) (hn : ∀ i, ‖z i‖ ≤ 1)
    (hi : LinearIndependent ℚ (fun i => value k (z i))) :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ι => i.elim 1 (fun a => value k (z a))) := by
  let _ : FreeLine := FreeLine.assembled
  let _ : GeometricGeneric := PeriodInputs.generic
  exact direct_value PeriodInputs.paths hk z ha hn hi

end Polylog.Selected
