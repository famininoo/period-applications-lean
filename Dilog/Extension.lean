import Dilog.Identities
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The real branch to the left of zero

For x < 0 we use the ordinary integral of −log(1+t)/t from 0 to −x.
Landen's substitution gives an argument in (0,1), even when x < −1.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Polylog.Dilog

def realBranch (x : ℝ) : ℝ :=
  if x < 0 then -(∫ t in (0:ℝ)..-x, Real.log (1+t)/t) else realVal x

private def primitive (t : ℝ) : ℝ := realVal (t/(1+t)) + Real.log (1+t)^2/2

private theorem dprimitive {t : ℝ} (ht : 0 < t) :
    HasDerivAt primitive (Real.log (1+t)/t) t := by
  have h : 0 < 1+t := by linarith
  have hu : 0 < t/(1+t) := by positivity
  have hB := (realVal_deriv (by rw [abs_of_pos hu];exact (div_lt_one h).mpr (by linarith))
    hu.ne').comp t ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) h.ne')
  have hC := ((((hasDerivAt_id' t).const_add 1).log h.ne').pow 2).div_const 2
  apply (hB.add hC).congr_deriv
  simp only [show 1-t/(1+t) = (1+t)⁻¹ by field_simp;ring,
    Real.log_inv,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem primitive_cont (x : ℝ) : ContinuousOn primitive (Icc 0 x) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 x) : 0 < 1+t := by linarith [ht.1]
  have hg : ContinuousOn (fun t : ℝ => t/(1+t)) (Icc 0 x) :=
    continuousOn_id.div (by fun_prop) (fun t ht => (h t ht).ne')
  have hu : ContinuousOn (fun t : ℝ => realVal (t/(1+t))) (Icc 0 x) := by
    apply realVal_cont.comp hg
    intro t ht
    exact ⟨le_trans (by norm_num : (-1:ℝ)≤0) (div_nonneg ht.1 (h t ht).le),
      (div_le_one (h t ht)).mpr (by linarith)⟩
  have hl : ContinuousOn (fun t : ℝ => Real.log (1+t)) (Icc 0 x) :=
    ContinuousOn.log (by fun_prop) (fun t ht => (h t ht).ne')
  exact hu.add ((hl.pow 2).div_const 2)

theorem log_kernel_integrable {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => Real.log (1+t)/t) volume 0 x := by
  let f := fun t : ℝ => Real.log (1+t)
  have hc : ContinuousOn (dslope f 0) (Icc 0 x) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases he : t=0
    · subst t
      apply continuousAt_dslope_same.mpr
      unfold f
      fun_prop (disch:=norm_num)
    · apply (continuousAt_dslope_of_ne he).mpr
      unfold f
      fun_prop (disch:=linarith [ht.1])
  apply (hc.intervalIntegrable_of_Icc (μ:=volume) hx.le).congr_uIoo
  rw [uIoo_of_lt hx]
  intro t ht
  rw [dslope_of_ne _ ht.1.ne',slope_def_field]
  simp [f]

theorem negative_integral {x : ℝ} (hx : 0 < x) :
    (∫ t in (0:ℝ)..x, Real.log (1+t)/t) =
      realVal (x/(1+x)) + Real.log (1+x)^2/2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le (primitive_cont x)
    (fun _ ht => dprimitive ht.1) (log_kernel_integrable hx)
  simpa [primitive] using h

theorem branch_landen {x : ℝ} (hx : 0 < x) :
    realBranch (-x) + realVal (x/(1+x)) + Real.log (1+x)^2/2 = 0 := by
  rw [realBranch,ite_eq_left (neg_lt_zero.mpr hx),neg_neg,negative_integral hx]
  ring

theorem branch_eq_series {t : ℝ} (ht : |t|<1) : realBranch t = realVal t := by
  by_cases hn : t<0
  · have h := branch_landen (neg_pos.mpr hn)
    have h' := landen (neg_pos.mpr hn) (by linarith [(abs_lt.mp ht).1])
    rw [neg_neg] at h h'
    linarith
  · exact ite_eq_right hn

end Polylog.Dilog
