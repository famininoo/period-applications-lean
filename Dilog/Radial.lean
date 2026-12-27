import Poly.Path
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sign of the radial dilogarithm

For the nonreal pole w = 1/x, multiply imaginary parts of the forward
integrals by Im w. The first two normalized functions have positive
derivative and vanish at the initial tangent.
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

def pole (x : ℂˣ) : ℂ := (x:ℂ)⁻¹

def first (x : ℂˣ) (t : ℝ) : ℝ :=
  (forward (liPole x) t [true]).im * (pole x).im

def second (x : ℂˣ) (t : ℝ) : ℝ :=
  (forward (liPole x) t [false,true]).im * (pole x).im

def den (w : ℂ) (t : ℝ) : ℝ := (t-w.re)^2 + w.im^2

def density (w : ℂ) (t : ℝ) : ℝ := w.im^2 / den w t

variable {x : ℂˣ} {t : ℝ}

theorem pole_nonreal (hx : (x:ℂ).im ≠ 0) : (pole x).im ≠ 0 := by
  simp [pole,Complex.inv_im,hx,x.ne_zero]

theorem clear (hx : (x:ℂ).im ≠ 0) : Tangent.Clear (liPole x) := by
  intro t ht
  rw [mem_poleDomain]
  rintro (_|_)
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · intro he
    exact pole_nonreal hx ((congrArg Complex.im he.symm).trans (Complex.ofReal_im _))

theorem density_pos {w : ℂ} (hw : w.im ≠ 0) (t : ℝ) : 0 < density w t := by
  unfold density den
  have h : 0 < w.im^2 := sq_pos_of_ne_zero hw
  exact div_pos h (add_pos_of_nonneg_of_pos (sq_nonneg _) h)

theorem dfirst (hx : (x:ℂ).im ≠ 0) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (first x) (density (pole x) t) t := by
  have h := forward_deriv_cons (clear hx) ht true []
  rw [← Series.aug_apply,(traverse_forward (clear hx) ht).aug,liPole_true] at h
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).mul_const (pole x).im
  apply hi.congr_deriv
  simp only [Complex.imCLM_apply,one_div,Complex.inv_im,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_neg,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,density,den,pole]
  ring

theorem dsecond (hx : (x:ℂ).im ≠ 0) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (second x) (first x t / t) t := by
  have h := forward_deriv_cons (clear hx) ht false [true]
  rw [liPole_false,sub_zero] at h
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).mul_const (pole x).im
  apply hi.congr_deriv
  simp only [Complex.imCLM_apply,Complex.div_ofReal_im,first]
  ring

theorem start_first (x : ℂˣ) : Tendsto (first x) (𝓝[>] 0) (𝓝 0) := by
  have h := forward_tendsto_zero (liPole x) [true] true (by simp) (by simp)
  simpa only [first,Complex.zero_im,zero_mul] using!
    (Complex.continuous_im.continuousAt.tendsto.comp h).mul_const (pole x).im

theorem start_second (x : ℂˣ) : Tendsto (second x) (𝓝[>] 0) (𝓝 0) := by
  have h := forward_tendsto_zero (liPole x) [false,true] true (by simp) (by simp)
  simpa only [second,Complex.zero_im,zero_mul] using!
    (Complex.continuous_im.continuousAt.tendsto.comp h).mul_const (pole x).im

theorem finish_first (hx : (x:ℂ).im ≠ 0) :
    Tendsto (first x) (𝓝[<] 1) (𝓝 (-(pathLi 0 x).im * (pole x).im)) := by
  have h := forward_tendsto_one (clear hx) true [] (by
    intro he
    exact pole_nonreal hx ((congrArg Complex.im he).trans Complex.one_im))
  simpa [first,pathLi,Function.comp_def] using!
    (Complex.continuous_im.continuousAt.tendsto.comp h).mul_const (pole x).im

theorem finish_second (hx : (x:ℂ).im ≠ 0) :
    Tendsto (second x) (𝓝[<] 1) (𝓝 (-(pathLi 1 x).im * (pole x).im)) := by
  have h := forward_tendsto_one (clear hx) false [true] (by simp)
  simpa [second,pathLi,Function.comp_def] using!
    (Complex.continuous_im.continuousAt.tendsto.comp h).mul_const (pole x).im

theorem interior_pos {f f' : ℝ → ℝ} (hz : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < f' t) :
    StrictMonoOn f (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 < f t := by
  have hm : StrictMonoOn f (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hf t ht).deriv]
    exact hp t ht
  refine ⟨hm,fun t ht => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_between ht.1
  have hsl : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'.trans ht.2⟩
  refine lt_of_le_of_lt (le_of_tendsto hz ?_) (hm hsl ht hs')
  filter_upwards [Ioo_mem_nhdsGT hs] with y hy
  exact (hm ⟨hy.1,hy.2.trans hsl.2⟩ hsl hy.2).le

theorem first_pos (hx : (x:ℂ).im ≠ 0) :
    StrictMonoOn (first x) (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 < first x t :=
  interior_pos (start_first x) (fun _ ht => dfirst hx ht)
    (fun _ _ => density_pos (pole_nonreal hx) _)

theorem second_pos (hx : (x:ℂ).im ≠ 0) :
    StrictMonoOn (second x) (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, 0 < second x t :=
  interior_pos (start_second x) (f':=fun t => first x t / t)
    (fun _ ht => dsecond hx ht) (fun _ ht => div_pos ((first_pos hx).2 _ ht) ht.1)

end Polylog.Dilog
