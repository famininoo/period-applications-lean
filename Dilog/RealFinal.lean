import Dilog.Eight
import PeriodInputs
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-!
# Real algebraic arguments and logarithmic expressions for the dilogarithm

The eight classical real arguments listed by Zagier are exactly the
logarithmic ones among real algebraic numbers x ≤ 1. Negative inputs use
the actual integral on the real axis, including inputs below −1.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Curves
open Polylog.Dilog

namespace Dilogarithm

local instance realFree : FreeLine := FreeLine.assembled
local instance realGeneric : GeometricGeneric := PeriodInputs.generic
local instance realComp : HComparisonTheorem := HComparisonTheorem.assembled

private theorem real_paths : PathConjugates := PeriodInputs.paths
private theorem real_logs : Exponential.LogAI.{0} := Exponential.LogAI.assembled

theorem eight {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : x ≤ 1) :
    ((realBranch x:ℂ) ∈ logField ↔ x ∈ realExceptional) ∧
    (IsAlgebraic logField (realBranch x:ℂ) ↔ x ∈ realExceptional) ∧
    (IsAlgebraic Compact.field (realBranch x:ℂ) ↔ x ∈ realExceptional) :=
  Compact.eight real_paths real_logs ha hx

theorem eight_explicit {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : x ≤ 1) :
    let g : ℝ := (Real.sqrt 5 - 1) / 2
    let S : Set ℝ := {0,1,-1,(1:ℝ)/2,g,1-g,-g,-(1+g)}
    let L := IntermediateField.adjoin (algebraicClosure ℚ ℂ)
      {w : ℂ | Complex.exp w ∈ algebraicClosure ℚ ℂ}
    let Li : ℝ := if x < 0 then -(∫ t in (0:ℝ)..-x, Real.log (1+t)/t)
      else ∑' m : ℕ, x^(m+1) / ((m:ℝ)+1)^2
    ((Li:ℂ) ∈ L ↔ x ∈ S) ∧ (IsAlgebraic L (Li:ℂ) ↔ x ∈ S) :=
  ⟨(Compact.eight real_paths real_logs ha hx).1,(Compact.eight real_paths real_logs ha hx).2.1⟩

theorem outside_eight {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : x ≤ 1) (h : x ∉ realExceptional) :
    Transcendental (shortField HGeometric ⊔ logField : IntermediateField qbar ℂ)
      (realBranch x:ℂ) :=
  Compact.outside_eight real_paths real_logs ha hx h

end Dilogarithm
