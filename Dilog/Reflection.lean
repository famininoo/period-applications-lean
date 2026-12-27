import Dilog.Radial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial inversion and nonvanishing of the dilogarithmic regulator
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

def rad (x : ℂˣ) := ‖pole x‖
def transform (x : ℂˣ) (t : ℝ) := (rad x)^2 / t
def reg (x : ℂˣ) (t : ℝ) :=
  second x t + (Real.log (rad x) - Real.log t) * first x t

variable {x : ℂˣ} {t : ℝ}

theorem rad_pos (x : ℂˣ) : 0 < rad x := norm_pos_iff.mpr (inv_ne_zero x.ne_zero)

theorem dreg (hx : (x:ℂ).im ≠ 0) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (reg x) ((Real.log (rad x) - Real.log t) * density (pole x) t) t := by
  have h := (dsecond hx ht).add
    (((Real.hasDerivAt_log ht.1.ne').const_sub (Real.log (rad x))).mul (dfirst hx ht))
  apply h.congr_deriv
  rw [div_eq_mul_inv]
  ring

theorem transform_mem (ht : t ∈ Ioo (rad x ^ 2) 1) :
    transform x t ∈ Ioo (rad x ^ 2) 1 := by
  have h2 := pow_pos (rad_pos x) 2
  have h0 := h2.trans ht.1
  exact ⟨(lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right h2 ht.2),
    (div_lt_one h0).mpr ht.1⟩

theorem transform_den (ht : 0 < t) :
    den (pole x) (transform x t) = (rad x)^2 / t^2 * den (pole x) t := by
  unfold transform den
  have he : (rad x)^2 = (pole x).re^2 + (pole x).im^2 := by
    rw [rad,Complex.sq_norm,Complex.normSq_apply]; ring
  rw [he]
  field_simp
  ring

theorem transform_log (x : ℂˣ) (ht : 0 < t) :
    Real.log (rad x) - Real.log (transform x t) = -(Real.log (rad x) - Real.log t) := by
  rw [transform,Real.log_div (pow_ne_zero _ (rad_pos x).ne') ht.ne',Real.log_pow]
  push_cast
  ring

theorem transform_eq (hx : (x:ℂ).im ≠ 0) (ht : t ∈ Ioo (rad x ^ 2) 1) :
    reg x t = reg x (transform x t) := by
  let delta (s : ℝ) := reg x s - reg x (transform x s)
  have h2 := pow_pos (rad_pos x) 2
  have hz (s : ℝ) (hs : s ∈ Ioo (rad x ^ 2) 1) : HasDerivAt delta 0 s := by
    have h0 := h2.trans hs.1
    have hu := transform_mem hs
    have hg : HasDerivAt (transform x) (-((rad x)^2 / s^2)) s := by
      simpa only [transform,div_eq_mul_inv,mul_neg] using!
        (hasDerivAt_inv h0.ne').const_mul ((rad x)^2)
    have hh := (dreg hx ⟨h0,hs.2⟩).sub ((dreg hx ⟨h2.trans hu.1,hu.2⟩).comp s hg)
    apply hh.congr_deriv
    rw [transform_log x h0,density,density,transform_den h0]
    have hr := rad_pos x
    have hd : 0 < den (pole x) s := by
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (pole_nonreal hx))
    field_simp
    ring
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hz s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hz s hs).deriv) ht (transform_mem ht)
  have hh : transform x (transform x t) = t := by
    unfold transform
    exact div_div_cancel₀ h2.ne'
  unfold delta at he
  rw [hh] at he
  linarith

theorem finish_positive {f : ℝ → ℝ} {y : ℝ} (hf : Tendsto f (𝓝[<] 1) (𝓝 y))
    (hm : StrictMonoOn f (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 < f t) : 0 < y := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  apply lt_of_lt_of_le (hm.2 _ ht)
  apply ge_of_tendsto hf
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  exact (hm.1 ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1).le

theorem regulator (hx : (x:ℂ).im ≠ 0) :
    (pathLi 1 x).im - (Complex.log (x:ℂ)).re * (pathLi 0 x).im ≠ 0 := by
  let a := -(pathLi 0 x).im * (pole x).im
  let b := -(pathLi 1 x).im * (pole x).im
  have hpos : 0 < b + Real.log (rad x) * a := by
    by_cases hr : 1 ≤ rad x
    · exact add_pos_of_pos_of_nonneg (finish_positive (finish_second hx) (second_pos hx))
        (mul_nonneg (Real.log_nonneg hr)
          (finish_positive (finish_first hx) (first_pos hx)).le)
    have hu : 0 < (rad x)^2 := pow_pos (rad_pos x) _
    have hv : (rad x)^2 < 1 := pow_lt_one₀ (rad_pos x).le (lt_of_not_ge hr) (by decide)
    have he : Tendsto (reg x) (𝓝[<] 1) (𝓝 (b + Real.log (rad x)*a)) := by
      have hl := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
      simpa only [reg,a,b,Real.log_one,sub_zero] using!
        (finish_second hx).add ((hl.const_sub (Real.log (rad x))).mul (finish_first hx))
    have hc : Tendsto (transform x) (𝓝[<] 1) (𝓝 ((rad x)^2)) := by
      have h : ContinuousAt (transform x) 1 := by unfold transform;fun_prop (disch:=norm_num)
      simpa only [transform,div_one] using! h.continuousWithinAt.tendsto (s:=Iio 1)
    have hr' := (dreg hx ⟨hu,hv⟩).continuousAt.tendsto.comp hc
    have h := tendsto_nhds_unique_of_eventuallyEq he hr' (by
      filter_upwards [Ioo_mem_nhdsLT hv] with u h
      exact transform_eq hx h)
    rw [h,reg,Real.log_pow]
    push_cast
    exact add_pos ((second_pos hx).2 _ ⟨hu,hv⟩) (mul_pos
      (by linarith [Real.log_neg (rad_pos x) (lt_of_not_ge hr)]) ((first_pos hx).2 _ ⟨hu,hv⟩))
  intro he
  rw [Complex.log_re] at he
  unfold a b at hpos
  rw [rad,pole,norm_inv,Real.log_inv] at hpos
  apply hpos.ne
  rw [sub_eq_zero.mp he]
  ring

end Polylog.Dilog
