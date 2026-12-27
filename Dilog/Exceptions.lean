import Dilog.Known

/-!
# Seven logarithmic arguments in the closed unit disk
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Filter Topology
open scoped ComplexConjugate

namespace Polylog.Dilog

open scoped Real

def golden : ℝ := (Real.sqrt 5 - 1)/2

def exceptional : Set ℂ :=
  {0, 1, -1, (1:ℂ)/2, (golden:ℂ), ((1-golden:ℝ):ℂ), ((-golden:ℝ):ℂ)}

theorem golden_eq : golden^2+golden = 1 := by
  unfold golden
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem golden_pos : 0 < golden := by
  unfold golden
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

theorem golden_lt : golden < 1 := by nlinarith [golden_eq,golden_pos]

theorem golden_alg : IsAlgebraic ℚ golden := by
  have hs : IsAlgebraic ℚ (Real.sqrt 5) := by
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 5)
  rw [golden,div_eq_mul_inv]
  exact (hs.sub isAlgebraic_one).mul
    (by simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 2).inv)

theorem unique_golden {t : ℝ} (ht : 0 < t) (h : t^2+t=1) : t = golden := by
  have hh : (t-golden)*(t+golden+1) = 0 := by nlinarith [golden_eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith [golden_pos]))

theorem all_seven {z : ℂ} (hz : z ∈ exceptional) : series 2 z ∈ logField := by
  have h := golden_mem golden_alg golden_pos golden_lt golden_eq
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | hlast
  · rw [series_zero];exact logField.zero_mem
  · rw [← Complex.ofReal_one,← realVal_complex,realVal_one]
    push_cast
    exact logField.div_mem (pow_mem pi_logarithmic _) (by simp)
  · rw [← Complex.ofReal_one,← Complex.ofReal_neg,← realVal_complex,realVal_neg_one]
    push_cast
    exact logField.neg_mem (logField.div_mem (pow_mem pi_logarithmic _) (by simp))
  · rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num,← realVal_complex]
    exact half_mem
  · rw [← realVal_complex]
    exact h.1
  · rw [← realVal_complex]
    exact h.2.1
  · rw [Set.mem_singleton_iff] at hlast
    rw [hlast,← realVal_complex]
    exact h.2.2

theorem special_is_listed {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hs : Special t) :
    (t:ℂ) ∈ exceptional := by
  rcases hs with h | h | h
  · rw [h]
    simp [exceptional]
  · rw [unique_golden h0 h]
    simp [exceptional]
  · have he : 1-t = golden := unique_golden (by linarith) h
    rw [show t = 1-golden by linarith]
    simp [exceptional]

theorem reduced_special {x : ℝ} (h0 : 0<x) (h1 : x<1)
    (hs : Special (x/(1+x))) : x=golden := by
  have ht : x/(1+x) < 1/2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hp : 0 < x/(1+x) := by positivity
  rcases hs with h|h|h
  · exact (ht.ne h).elim
  · nlinarith
  · apply unique_golden h0
    rw [show 1-x/(1+x) = (1+x)⁻¹ by field_simp;ring] at h
    field_simp at h
    nlinarith

end Polylog.Dilog
