import CMRelative.Nested
import Poly.Values
import PeriodInputs

/-! # Effective period membership throughout the closed disk, including 1 -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box moment)
open MeasureTheory
namespace ChowlaMilnor.Transport

def diskTerm {k : ℕ} (z : ℂ) (m : ℕ) (x : Space k) : ℂ :=
  z^(m+1) * (((∏ i, x i)^m:ℝ):ℂ)

def diskKernel {k : ℕ} (z : ℂ) (x : Space k) : ℂ :=
  z / (1 - z * ((∏ i, x i:ℝ):ℂ))

variable {k : ℕ} {z : ℂ}

lemma norm_term (z : ℂ) (m k : ℕ) :
    ∫ x in Box k, ‖diskTerm z m x‖ =
      ‖z‖^(m+1) * (1 / ((m:ℝ)+1))^k := by
  rw [← moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have h : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => hx.1 i
  simp only [diskTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h]

lemma disk_integral (hk : 2 ≤ k) (hz : ‖z‖ ≤ 1) :
    (∫ x in Box k, diskKernel z x) = Polylog.series k z := by
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have hi (m : ℕ) : IntegrableOn (diskTerm z m) (Box k) :=
    ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc (by unfold diskTerm;fun_prop)
  have hs : Summable (fun m => ∫ x in Box k, ‖diskTerm z m x‖) := by
    simp_rw [norm_term]
    have hb : Summable (fun m : ℕ => (1/((m:ℝ)+1))^k) := by
      have h := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (show 1<k from hk))
      simpa [div_pow] using h
    exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun m =>
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg z) hz)) hb
  rw [← show (∫ x in Box k, (∑' m, diskTerm z m x)) = ∫ x in Box k, diskKernel z x by
    apply integral_congr_ae
    filter_upwards [Multiple.open_box_ae k] with x hx
    let y := ((∏ i, x i:ℝ):ℂ)
    have hy : ‖y‖ < 1 := by
      unfold y
      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hx i).1.le))]
      simpa using Finset.prod_lt_prod_of_nonempty₀
        (fun i _ => (hx i).1) (fun i _ => (hx i).2) Finset.univ_nonempty
    have ht : ‖z*y‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg y) hz).trans_lt hy
    change (∑' m, diskTerm z m x) = diskKernel z x
    have he (m : ℕ) : diskTerm z m x = z * (z*y)^m := by
      simp [diskTerm,y,pow_succ',mul_pow,mul_assoc]
    simp_rw [he]
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one ht,diskKernel,div_eq_mul_inv],
      ← integral_tsum_of_summable_integral_norm hi hs, Polylog.series]
  refine tsum_congr fun m => ?_
  unfold diskTerm
  rw [integral_const_mul,integral_complex_ofReal,moment,div_pow,one_pow]
  push_cast
  simp only [div_eq_mul_inv,one_mul]

lemma series_effective (hk : 2 ≤ k) (hz : ‖z‖ ≤ 1) (ha : z ∈ qbar) :
    Polylog.series k z ∈ periodRing := by
  classical
  let : SA.QE := SA.QE.assembled
  rw [← disk_integral hk hz,← integral_indicator measurableSet_Icc]
  by_cases h : (∫ x, (Box k).indicator (diskKernel z) x) = 0
  · rw [h]
    exact zero_mem _
  apply integral_mem_periodRing _ (Integrable.of_integral_ne_zero h)
  have hc : SA ∅ (fun _ : Space k => z) := SA.const
    (SA.const_complex_empty_iff.mpr (mem_algebraicClosure_iff.mp ha))
  unfold diskKernel Box
  sadef

end ChowlaMilnor.Transport
