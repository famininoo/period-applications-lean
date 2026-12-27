import Strict.Row
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The missing first weight on the open disk

The upstream path series is stated in weights at least two. On the open
disk, including weight one is possible by using the logarithm on the right
half-plane. We use the straight-path derivative and its endpoint limits.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Orbit

open Set Filter Topology Tangent

private lemma slit {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 - (ξ:ℂ) * (t:ℂ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re,sub_pos]
  refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht.2) hξ

private lemma logd {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ < 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => Complex.log (1-(ξ:ℂ)*t)) (1 / ((t:ℂ)-(ξ:ℂ)⁻¹)) t := by
  have h := ((((hasDerivAt_id' (t:ℂ)).const_mul (ξ:ℂ)).const_sub 1).clog
    (slit hξ (Ioo_subset_Icc_self ht))).comp_ofReal
  have ed : -(↑ξ * (1:ℂ)) / (1 - (ξ:ℂ) * t) = 1 / ((t:ℂ) - (ξ:ℂ)⁻¹) := by
    rw [mul_one,neg_div,← div_neg,neg_sub]
    have hne : (ξ:ℂ) ≠ 0 := ξ.ne_zero
    rw [show (ξ:ℂ)*t - (1:ℂ) = (ξ:ℂ)*(t-(ξ:ℂ)⁻¹) by
      rw [mul_sub,mul_inv_cancel₀ hne]]
    simpa only [mul_one] using mul_div_mul_left (1:ℂ) ((t:ℂ)-(ξ:ℂ)⁻¹) hne
  rw [ed] at h
  exact h

private lemma logc {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun t : ℝ => Complex.log (1-(ξ:ℂ)*t)) t :=
  ContinuousAt.clog (by fun_prop) (slit hξ ht)

theorem path_first {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ < 1) :
    pathLi 0 ξ = -Complex.log (1-(ξ:ℂ)) := by
  have hp := liPole_clear ξ hξ.le
  have hn : liPole ξ true ≠ 1 := by
    rw [liPole_true, inv_ne_one]
    intro e
    rw [e,norm_one] at hξ
    exact lt_irrefl _ hξ
  let f (t : ℝ) := forward (liPole ξ) t [true] - Complex.log (1-(ξ:ℂ)*t)
  have fd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 t := by
    have h := (forward_deriv_cons hp ht true []).sub (logd hξ ht)
    rw [← Series.aug_apply, (traverse_forward hp ht).aug, liPole_true, sub_self] at h
    exact h
  have zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := (forward_tendsto_zero (liPole ξ) [true] true (by simp)
      (by simp [liPole_true])).sub
        ((logc hξ (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    simpa using h
  have eq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      forward (liPole ξ) t [true] = Complex.log (1-(ξ:ℂ)*t) := by
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := f t)) zero ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (fd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (fd y hy).deriv) ht hx
  have h := (logc hξ (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  simp only [Complex.ofReal_one, mul_one] at h
  apply congrArg Neg.neg
  refine tendsto_nhds_unique_of_eventuallyEq (forward_tendsto_one hp true [] hn) h ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  exact eq x hx

theorem open_series {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ < 1) (d : ℕ) :
    HasSum (fun m : ℕ => (ξ:ℂ)^m / (m:ℂ)^(d+1)) (pathLi d ξ) := by
  cases d with
  | zero =>
    rw [path_first hξ]
    simpa using Complex.hasSum_taylorSeries_neg_log hξ
  | succ d => exact hasSum_pathLi hξ.le _ (Nat.succ_pos _)

end Strict.Orbit
