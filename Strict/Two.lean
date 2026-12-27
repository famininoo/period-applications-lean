import FormalConjecturesForMathlib.Analysis.MvPolynomial.MahlerMeasure
import Strict.Catalan
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Explicit two-variable witness in the Formal Conjectures normalization

Integrability on the product is proved before Fubini. The function
4 - log |P| is nonnegative and has a continuous inner integral.
-/
noncomputable section
namespace Strict
open MeasureTheory Real
open scoped ComplexConjugate

def point (x : ℝ) := arc (2 * π * x)

@[simp] lemma point_norm (x : ℝ) : ‖point x‖ = 1 := arc_norm _

@[fun_prop] lemma cont_point : Continuous point := by unfold point; fun_prop

private lemma point_eq (t : ℝ) : point t = circleMap 0 1 (2*π*t) := by
  simp [point, arc, circleMap]

private lemma unit_integral (p : Polynomial ℂ) :
    (∫ y in Set.Icc (0:ℝ) 1, log ‖p.eval (point y)‖) = p.logMahlerMeasure := by
  simp_rw [point_eq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_comp_mul_left (fun x => log ‖p.eval (circleMap 0 1 x)‖)
      (by positivity), mul_zero, mul_one, Polynomial.logMahlerMeasure_def, circleAverage_def]

private lemma unit_int (p : Polynomial ℂ) :
    IntegrableOn (fun y => log ‖p.eval (point y)‖) (Set.Icc (0:ℝ) 1) := by
  have h := p.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2*π)
  rw [zero_div, div_self (by positivity : 2*π ≠ 0)] at h
  simp_rw [point_eq]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h

def peak (x : ℝ) := max ‖1 + arc x‖ ‖1 - arc x‖

lemma peak_ne (x : ℝ) : peak x ≠ 0 := by
  unfold peak
  intro h
  have ha := norm_le_zero_iff.mp (le_trans (le_max_left _ _) h.le)
  have hb := norm_le_zero_iff.mp (le_trans (le_max_right _ _) h.le)
  have e := sub_eq_zero.mp hb
  rw [← e] at ha
  norm_num at ha

lemma cont_log_peak : Continuous (fun x => log (peak x)) :=
  Continuous.log (by unfold peak; fun_prop) peak_ne

def sample (t : ℝ × ℝ) : ℝ :=
  log ‖(1 - point t.1) * point t.2 + (1 + point t.1)‖

private def slice (x : ℝ) : Polynomial ℂ :=
  Polynomial.C (1 - point x) * Polynomial.X + Polynomial.C (1 + point x)

private lemma slice_eval (x y : ℝ) :
    sample (x,y) = log ‖(slice x).eval (point y)‖ := by
  simp only [sample, slice, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

lemma sample_int (x : ℝ) :
    IntegrableOn (fun y => sample (x,y)) (Set.Icc 0 1) := by
  simp_rw [slice_eval]
  exact unit_int (slice x)

lemma sample_eval (x : ℝ) :
    (∫ y in Set.Icc (0:ℝ) 1, sample (x,y)) = log (peak (2*π*x)) := by
  simp_rw [slice_eval]
  rw [unit_integral, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  unfold slice peak
  rw [max_comm]
  change log _ = log (max ‖1 - point x‖ ‖1 + point x‖)
  by_cases h : 1 - point x = 0
  · rw [h, map_zero, zero_mul, zero_add, Polynomial.mahlerMeasure_const, norm_zero,
      max_eq_right (norm_nonneg _)]
  · rw [Polynomial.mahlerMeasure_C_mul_X_add_C h]

private lemma sample_le (x y : ℝ) : sample (x,y) ≤ 4 := by
  apply (Real.log_le_self (norm_nonneg _)).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul, point_norm, mul_one]
  have ha := norm_sub_le (1:ℂ) (point x)
  have hb := norm_add_le (1:ℂ) (point x)
  rw [norm_one, point_norm] at ha hb
  linarith

theorem product_int : IntegrableOn sample
    ((Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)) (volume.prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hc : Integrable (fun _ : ℝ => (4:ℝ)) μ := integrable_const _
  have pos : Integrable (fun v => 4 - sample v) (μ.prod μ) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable
      unfold sample; fun_prop)).mpr
    refine ⟨.of_forall fun x => hc.sub (sample_int x), ?_⟩
    have hi (x : ℝ) : (∫ y, ‖(4 : ℝ) - sample (x,y)‖ ∂μ) =
        (∫ _y, (4 : ℝ) ∂μ) - log (peak (2*π*x)) := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (sample_le x _))]
      rw [integral_sub hc (show Integrable _ μ from sample_int x)]
      exact congrArg ((∫ _y, (4:ℝ) ∂μ) - ·) (sample_eval x)
    simp_rw [hi]
    exact (integrable_const _).sub
      ((cont_log_peak.comp (show Continuous (fun (x:ℝ) => 2*π*x) by fun_prop)).integrableOn_Icc)
  unfold IntegrableOn
  rw [← Measure.prod_restrict]
  have hsub : Integrable (fun v => (4:ℝ) - (4 - sample v)) (μ.prod μ) :=
    (integrable_const _).sub pos
  simpa only [sub_sub_cancel] using hsub

open MvPolynomial

def P2 : MvPolynomial (Fin 2) ℤ := (1 - X 0) * X 1 + (1 + X 0)

lemma P2_ne : P2 ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0:ℤ))) h
  norm_num [P2] at he

lemma measure_eq :
    logMahlerMeasure (P2.map (Int.castRingHom ℂ)) =
      (2*π)⁻¹ * ∫ x in 0..2*π, log (peak x) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hpre : e ⁻¹' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1) = Set.Icc (0:Fin 2 → ℝ) 1 := by
    ext x
    change (x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1) ↔ _
    simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Pi.one_apply]
    tauto
  have hfun (x : Fin 2 → ℝ) :
      log ‖eval (torusPoint x) (P2.map (Int.castRingHom ℂ))‖ = sample (e x) := by
    have htor (i : Fin 2) : torusPoint x i = point (x i) := by
      simp [torusPoint, point, arc]
    simp only [P2, map_add, map_mul, map_sub, map_one, map_X, eval_X, htor]
    rfl
  unfold logMahlerMeasure
  simp_rw [hfun, ← hpre]
  rw [(volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb e.measurableEmbedding
       sample (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)]
  change (∫ x in Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1, sample x ∂(volume.prod volume)) = _
  rw [setIntegral_prod sample product_int]
  simp_rw [sample_eval]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_comp_mul_left (fun x => log (peak x)) (by positivity),
    mul_zero, mul_one, smul_eq_mul]

end Strict
