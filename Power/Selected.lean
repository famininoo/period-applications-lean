import Power.Integers
import Power.Exact
import PeriodInputs
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-!
# Positive real arguments over the fields of lower-dimensional periods
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.KZ

namespace Polylog.Power.Selected

local instance : FreeLine := FreeLine.assembled
local instance : GeometricGeneric := PeriodInputs.generic
local instance : FrameMixed := FrameMixed.assembled
local instance : Geo.LogComparison := Geo.LogComparison.assembled
local instance : CellCapture := PeriodInputs.capture

theorem positive_points_above {ι : Type} (x : ι → ℂˣ) (hx : ∀ i, Positive (x i))
    (hi : Multiplicative x) (r : ℕ) :
    AlgebraicIndependent (cubicField r)
      (fun z : ι × HighWeight r => series (z.2.val+4) (x z.1:ℂ)) := by
  exact positive_tower PeriodInputs.paths Exponential.LogAI.assembled hx hi r

theorem all_prime_powers_above (d : Nat.Primes → ℕ) (hd : ∀ p, 0 < d p) (r : ℕ) :
    AlgebraicIndependent (cubicField r)
      (fun z : Nat.Primes × HighWeight r =>
        series (z.2.val+4) (((z.1.val:ℂ) ^ d z.1)⁻¹)) := by
  exact all_prime_powers PeriodInputs.paths Exponential.LogAI.assembled d hd r

theorem binary_above (r : ℕ) :
    AlgebraicIndependent (cubicField r) (fun z : HighWeight r =>
      series (z.val+4) ((2:ℂ)⁻¹)) := by
  exact binary PeriodInputs.paths Exponential.LogAI.assembled r

theorem positive_trilog_above {t : ℝ} (ha : IsAlgebraic ℚ t) (h0 : 0 < t) (h1 : t < 1) :
    Transcendental (cutoff 2) (series 3 t) := by
  obtain ⟨x,ex,hx⟩ := positive_real_point ha h0 h1
  rw [← ex]
  exact positive_trilog PeriodInputs.paths hx

theorem exact_positive_dimension {t : ℝ} (ha : IsAlgebraic ℚ t) (h0 : 0 < t) (h1 : t < 1)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : ℝ, (z:ℂ) = series n t ∧ IsRealPeriodIn n z ∧
      ∀ r < n, Transcendental (Strict.Motion.base r) (z:ℂ) ∧ ¬IsRealPeriodIn r z := by
  exact exact_dimension PeriodInputs.paths Exponential.LogAI.assembled ha h0 h1 hn

theorem cyclotomic_mem_cubic {x : ℂˣ} (hx : IsOfFinOrder x) (n r : ℕ) :
    series (n+2) (x:ℂ) ∈ cubicField r :=
  cubicField_root PeriodInputs.paths hx n r

end Polylog.Power.Selected
