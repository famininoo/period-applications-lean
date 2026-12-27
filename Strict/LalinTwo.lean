import Strict.Two
/-! # The first Lalín witness, evaluated without assuming any period theorem -/
namespace Strict
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate

lemma arc_plus (x : ℝ) : arc (x + π) = -arc x := by
  simp only [arc, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_neg, mul_one]

lemma arc_neg (x : ℝ) : arc (-x) = conj (arc x) := by
  simp only [arc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

lemma peak_period (x : ℝ) : peak (x+π) = peak x := by
  simp only [peak, arc_plus, ← sub_eq_add_neg, sub_neg_eq_add, max_comm]

lemma peak_neg (x : ℝ) : peak (-x) = peak x := by
  have e (a : ℂ) : ‖1 + conj a‖ = ‖1 + a‖ := by
    simpa only [map_add, map_one] using Complex.norm_conj (1 + a)
  have f (a : ℂ) : ‖1 - conj a‖ = ‖1 - a‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1 - a)
  rw [peak, arc_neg, e, f, peak]

lemma peak_reflect (x : ℝ) : peak (π-x) = peak x := by
  rw [show π-x = -x + π by ring, peak_period, peak_neg]

lemma peak_quarter {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (π/2)) :
    peak x = ‖1 + arc x‖ := by
  apply max_eq_left
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add,
    one_mul, Complex.conj_re, arc_re]
  have h := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨(show -(π/2) ≤ 0 by linarith [pi_pos]).trans hx.1, hx.2⟩)
  linarith

lemma integral_peak : (∫ x in (0:ℝ)..2*π, log (peak x)) = 4*G := by
  let f (x : ℝ) := log (peak x)
  have int (a b : ℝ) : IntervalIntegrable f volume a b :=
    cont_log_peak.intervalIntegrable _ _
  have e : (∫ x in (0:ℝ)..π/2, f x) = G := by
    rw [← integral_catalan]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)]
    intro x hx
    exact congrArg log (peak_quarter hx)
  have g : (∫ x in π/2..π, f x) = G := by
    have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π
    rw [show π-π/2 = π/2 by ring, sub_zero] at hs
    rw [← hs]
    simpa only [f, peak_reflect] using e
  have e2 : (∫ x in (0:ℝ)..π, f x) = 2*G := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 (π/2)) (int _ π), e, g,
      two_mul]
  have g2 : (∫ x in π..2*π, f x) = 2*G := by
    have hs := intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π
    rw [zero_add, ← two_mul] at hs
    rw [← hs]
    simpa only [f, peak_period] using e2
  change (∫ x in (0:ℝ)..2*π, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 π) (int π _), e2, g2]
  ring

theorem lalin_two :
    MvPolynomial.logMahlerMeasure (P2.map (Int.castRingHom ℂ)) = 2 * G / π := by
  rw [measure_eq, integral_peak]
  ring

end
end Strict
