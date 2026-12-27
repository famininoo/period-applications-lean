import Poly.Values
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The real dilogarithm series and its derivative
-/

noncomputable section
open Set Filter Topology
open scoped Real
namespace Polylog.Dilog

def realVal (t : ℝ) : ℝ := ∑' n : ℕ, t^(n+1) / ((n:ℝ)+1)^2

theorem realVal_complex (t : ℝ) : (realVal t:ℂ) = series 2 (t:ℂ) := by
  rw [realVal,Complex.ofReal_tsum,series]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_one]

@[simp] theorem realVal_zero : realVal 0 = 0 := by simp [realVal]

theorem realVal_one : realVal 1 = π^2/6 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa [realVal] using h.tsum_eq

theorem realVal_cont : ContinuousOn realVal (Icc (-1) 1) := by
  have hs : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  refine continuousOn_tsum (f:=fun (n : ℕ) (t : ℝ) => t^(n+1) / ((n:ℝ)+1)^2)
    (fun n => by fun_prop) hs ?_
  intro n t ht
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (sq_nonneg ((n:ℝ)+1))]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht)) (sq_nonneg _)

theorem realVal_cont_zero : ContinuousAt realVal 0 :=
  realVal_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

theorem realVal_deriv {x : ℝ} (hx : |x|<1) (hn : x≠0) :
    HasDerivAt realVal (-Real.log (1-x)/x) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hx
  have h0 : 0<r := lt_of_le_of_lt (abs_nonneg _) hr
  let g (n : ℕ) (t : ℝ) := t^(n+1) / ((n:ℝ)+1)^2
  let g' (n : ℕ) (t : ℝ) := t^n / ((n:ℝ)+1)
  have hgs : HasSum (fun n => g' n x) (-Real.log (1-x)/x) := by
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one hx).div_const x).congr_fun ?_
    intro n
    unfold g'
    rw [pow_succ]
    field_simp
  rw [← hgs.tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=g')
    (summable_geometric_of_lt_one h0.le hr') isOpen_Ioo isPreconnected_Ioo _ _
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos h0,h0⟩) _ (abs_lt.mp hr)
  · intro n y _
    have hd := (hasDerivAt_pow (n+1) y).div_const (((n:ℝ)+1)^2)
    apply hd.congr_deriv
    rw [Nat.cast_succ,Nat.add_sub_cancel]
    unfold g'
    field_simp
  · intro n y hy
    unfold g'
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
    exact (div_le_self (by positivity) (by linarith : (1:ℝ)≤n+1)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _)
  · simp [g]

end Polylog.Dilog
