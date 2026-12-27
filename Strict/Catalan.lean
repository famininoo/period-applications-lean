import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Catalan's constant as a logarithmic circle integral

We use an auxiliary radius r and pass to the boundary only after integrating.
There is no appeal to absolute convergence of a logarithm series on the
circle.
-/
noncomputable section

namespace Strict

open Real Filter MeasureTheory

def G : ℝ := ∑' n : ℕ, (-1:ℝ)^n / (2*n+1)^2

def arc (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma arc_re (x : ℝ) : (arc x).re = cos x := Complex.exp_ofReal_mul_I_re _

@[simp] lemma arc_norm (x : ℝ) : ‖arc x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] lemma arc_cont : Continuous arc := by unfold arc; fun_prop

private def term (r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((-1:ℝ)^(n+1) * r^n / n) * cos (n*x)

private lemma at_radius {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (x : ℝ) :
    HasSum (fun n => term r n x) (log ‖1 + (r:ℂ) * arc x‖) := by
  have hn : ‖(r:ℂ) * arc x‖ < 1 := by
    rw [norm_mul, arc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact h
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_log hn)
  rw [Complex.log_re] at hs
  convert hs using 1
  ext n
  have he : (arc x)^n = arc (n*x) := by
    unfold arc
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have e : (-1:ℂ)^(n+1) * ((r:ℂ) * arc x)^n / n =
      (((-1:ℝ)^(n+1) * r^n / n : ℝ) : ℂ) * arc (n*x) := by
    rw [mul_pow, he]
    push_cast
    ring
  rw [e, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, arc_re]
  rfl

private lemma bound_term {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (x : ℝ) :
    ‖term r n x‖ ≤ r^n := by
  simp only [term, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_eq_abs, abs_of_nonneg hr]
  by_cases hn : n = 0
  · subst n; norm_num
  · exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

private def coeff (n : ℕ) (r : ℝ) :=
  (-1:ℝ)^(n+1) * r^n * sin (n*(π/2)) / (n:ℝ)^2

private lemma int_term (r : ℝ) (n : ℕ) :
    (∫ x in 0..π/2, term r n x) = coeff n r := by
  by_cases hn : n = 0
  · simp [hn, term, coeff]
  unfold term coeff
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
     (fun x => cos x) (show (n:ℝ) ≠ 0 by exact_mod_cast hn),
     mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul]
  ring

private lemma int_radius {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    (∫ x in 0..π/2, log ‖1 + (r:ℂ)*arc x‖) = ∑' n : ℕ, coeff n r := by
  have hs : HasSum (fun n => ∫ x in 0..π/2, term r n x)
      (∫ x in 0..π/2, log ‖1 + (r:ℂ)*arc x‖) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => r^n) (fun n => ?_) (fun n => .of_forall fun x _ => bound_term hr n x)
      (.of_forall fun _ _ => summable_geometric_of_lt_one hr h)
      intervalIntegrable_const (.of_forall fun x _ => at_radius hr h x)
    exact (show Continuous (term r n) by unfold term; fun_prop).aestronglyMeasurable
  simp_rw [int_term] at hs
  exact hs.tsum_eq.symm

private lemma bound_coeff (n : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    ‖coeff n r‖ ≤ 1 / (n:ℝ)^2 := by
  rw [coeff, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_pow, Real.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (by simpa using abs_sin_le_one ((n:ℝ)*(π/2)))).trans
      (pow_le_one₀ (norm_nonneg _) (by simpa using hr))) (by positivity)

private lemma summable_coeff : Summable (fun n : ℕ => coeff n 1) :=
  .of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    (fun n => bound_coeff n (by simp))

private lemma sum_coeff : (∑' n : ℕ, coeff n 1) = G := by
  rw [← tsum_even_add_odd (f := fun n => coeff n 1)
    (summable_coeff.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
      intro i j e; dsimp at e; omega))
    (summable_coeff.comp_injective (show Function.Injective (fun i : ℕ => 2*i+1) by
      intro i j e; dsimp at e; omega))]
  have he (n : ℕ) : coeff (2*n) 1 = 0 := by
    unfold coeff
    rw [show ((2*n : ℕ):ℝ)*(π/2) = n*π by push_cast; ring, sin_nat_mul_pi]
    simp
  have ho (n : ℕ) : coeff (2*n+1) 1 = (-1:ℝ)^n / (2*n+1)^2 := by
    unfold coeff
    rw [show ((2*n+1 : ℕ):ℝ)*(π/2) = π/2+n*π by push_cast; ring,
      sin_add_nat_mul_pi, sin_pi_div_two, show 2*n+1+1 = 2*(n+1) by omega,
      pow_mul]
    push_cast
    norm_num
  simp only [he, ho, tsum_zero, zero_add, G]

private lemma strip (r x : ℝ) (hr : 0 ≤ r) (hx : x ∈ Set.Icc (0:ℝ) (π/2)) :
    1 ≤ ‖1 + (r:ℂ) * arc x‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, arc_re, le_add_iff_nonneg_right]
  exact mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [Real.pi_pos]) hx.1,hx.2⟩)

theorem integral_catalan : (∫ x in 0..π/2, log ‖1 + arc x‖) = G := by
  let f (r x : ℝ) := log (max 1 ‖1 + (r:ℂ)*arc x‖)
  let h (r : ℝ) := ∫ x in 0..π/2, f r x
  have hc : Continuous h := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun y : ℝ × ℝ => log (max 1 ‖1 + (y.1:ℂ)*arc y.2‖))
    exact Continuous.log (by fun_prop) (fun y => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  let b (r : ℝ) := min 1 (max r 0)
  have he (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : b r = r :=
    (show min 1 (max r 0) = r by rw [max_eq_left hr.1, min_eq_right hr.2])
  let s (r : ℝ) := ∑' n : ℕ, coeff n (b r)
  have sc : Continuous s := by
    refine continuous_tsum (f := fun n r => coeff n (b r)) (fun n => ?_)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) (fun n r => ?_)
    · unfold coeff b; fun_prop
    · apply bound_coeff
      unfold b
      rw [abs_of_nonneg (le_min zero_le_one (le_max_right r 0))]
      exact min_le_left _ _
  have plain (r : ℝ) (hr : 0 ≤ r) :
      h r = ∫ x in 0..π/2, log ‖1 + (r:ℂ)*arc x‖ := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)]
    intro x hx
    simp only [f, max_eq_right (strip _ _ hr hx)]
  have hagree : Set.EqOn h s (Set.Ico 0 1) := by
    intro r hr
    unfold s
    rw [plain r hr.1, he r ⟨hr.1,hr.2.le⟩, int_radius hr.1 hr.2]
  have h1 := hagree.closure hc sc
  rw [closure_Ico zero_ne_one] at h1
  have q := h1 (Set.right_mem_Icc.mpr zero_le_one)
  unfold s at q
  rw [plain 1 zero_le_one, he 1 (Set.right_mem_Icc.mpr zero_le_one), sum_coeff] at q
  simpa only [Complex.ofReal_one, one_mul] using q

end Strict
