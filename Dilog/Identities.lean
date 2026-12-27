import Dilog.Series
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reflection, Landen's substitution and duplication for the real series

We derive each identity on its real interval of use. Endpoint continuity
allows the reflection constant and the limiting value at −1 to be read off.
-/

noncomputable section
open Set Filter Topology
open scoped Real
namespace Polylog.Dilog

private theorem constant_from_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 t)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 a)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    f x = a := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x:=f x)) hl ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv) hx hy

private theorem log_pair_zero :
    Tendsto (fun x => Real.log x * Real.log (1-x)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simp only [Real.rpow_one] at h
  have hl := (((hasDerivAt_id' (0:ℝ)).const_sub (1:ℝ)).log (by norm_num)).tendsto_slope_zero_right
  simp only [smul_eq_mul,zero_add,sub_zero,Real.log_one] at hl
  have hh := h.mul hl
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : 0 < x := hx
  field_simp

theorem reflection {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    realVal x + realVal (1-x) + Real.log x * Real.log (1-x) = π^2/6 := by
  let F (t : ℝ) := realVal t + realVal (1-t) + Real.log t * Real.log (1-t)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 t := by
    obtain ⟨ha,hb⟩ := ht
    have h : 0 < 1-t := by linarith
    have hA := realVal_deriv (by rwa [abs_of_pos ha]) ha.ne'
    have hB := (realVal_deriv (by rw [abs_of_pos h];linarith) h.ne').comp t
      ((hasDerivAt_id' t).const_sub 1)
    have hC := (Real.hasDerivAt_log ha.ne').mul
      (((hasDerivAt_id' t).const_sub 1).log h.ne')
    apply ((hA.add hB).add hC).congr_deriv
    rw [sub_sub_cancel]
    field_simp
    ring
  have hl : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝[Icc (-1) 1] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by
      have hh : ContinuousAt (fun t : ℝ => 1-t) 0 := by fun_prop
      simpa using (hh.continuousWithinAt (s:=Ioi 0)).tendsto,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he := (realVal_cont (1:ℝ) (by simp : (1:ℝ)∈Icc (-1:ℝ) 1)).tendsto.comp hl
  exact constant_from_zero hd (by
    simpa [F,Function.comp_def,realVal_one] using!
      ((realVal_cont_zero.continuousWithinAt.tendsto.add he).add log_pair_zero)) ⟨h0,h1⟩

theorem landen {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    realVal (-x) + realVal (x/(1+x)) + Real.log (1+x)^2/2 = 0 := by
  let F (t : ℝ) := realVal (-t) + realVal (t/(1+t)) + Real.log (1+t)^2/2
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 t := by
    obtain ⟨ha,hb⟩ := ht
    have h : 0 < 1+t := by linarith
    have hA := (realVal_deriv (by rwa [abs_neg,abs_of_pos ha]) (neg_ne_zero.mpr ha.ne')).comp t
      (hasDerivAt_id' t).neg
    have hU : 0 < t/(1+t) := by positivity
    have hB := (realVal_deriv (by rw [abs_of_pos hU];exact (div_lt_one h).mpr (by linarith))
      hU.ne').comp t ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h.ne')
    have hC := ((((hasDerivAt_id' t).const_add 1).log h.ne').pow 2).div_const 2
    apply ((hA.add hB).add hC).congr_deriv
    simp only [sub_neg_eq_add,show 1-t/(1+t) = (1+t)⁻¹ by field_simp;ring,
      Real.log_inv,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring
  have hc : ContinuousAt F 0 := by
    have hx : ContinuousAt (fun t : ℝ => -t) 0 := by fun_prop
    have hy : ContinuousAt (fun t : ℝ => t/(1+t)) 0 := by fun_prop (disch:=norm_num)
    have hA := (show ContinuousAt realVal (-(0:ℝ)) by simpa using realVal_cont_zero).comp hx
    have hB := (show ContinuousAt realVal ((0:ℝ)/(1+0)) by simpa using realVal_cont_zero).comp (f:=fun t : ℝ => t/(1+t)) hy
    exact (hA.add hB).add (by fun_prop (disch:=norm_num))
  exact constant_from_zero hd (by simpa [F] using!
    (hc.continuousWithinAt (s:=Ioi 0)).tendsto) ⟨h0,h1⟩

theorem duplicate {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    2*(realVal x + realVal (-x)) - realVal (x^2) = 0 := by
  let F (t : ℝ) := 2*(realVal t + realVal (-t)) - realVal (t^2)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 t := by
    obtain ⟨ha,hb⟩ := ht
    have hA := realVal_deriv (by rwa [abs_of_pos ha]) ha.ne'
    have hB := (realVal_deriv (by rwa [abs_neg,abs_of_pos ha]) (neg_ne_zero.mpr ha.ne')).comp t
      (hasDerivAt_id' t).neg
    have ht' : |t^2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg t)]
      exact pow_lt_one₀ ha.le hb (by decide : (2:ℕ)≠0)
    have hC := (realVal_deriv ht' (pow_ne_zero 2 ha.ne')).comp (h:=fun z => z^2) t
      ((hasDerivAt_id' t).pow 2)
    apply (((hA.add hB).const_mul 2).sub hC).congr_deriv
    rw [sub_neg_eq_add,show 1-t^2 = (1-t)*(1+t) by ring,
      Real.log_mul (by linarith) (by linarith)]
    norm_num
    field_simp
    ring
  have hc : ContinuousAt F 0 := by
    have hA := (show ContinuousAt realVal (-(0:ℝ)) by simpa using realVal_cont_zero).comp
      (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop)
    have hB := (show ContinuousAt realVal ((0:ℝ)^2) by simpa using realVal_cont_zero).comp (f:=fun t : ℝ => t^2)
      (show ContinuousAt (fun t : ℝ => t^2) 0 by fun_prop)
    exact ((realVal_cont_zero.add hA).const_mul 2).sub hB
  exact constant_from_zero hd (by simpa [F] using!
    (hc.continuousWithinAt (s:=Ioi 0)).tendsto) ⟨h0,h1⟩

end Polylog.Dilog
