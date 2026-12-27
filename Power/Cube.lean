import Poly.Values
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open MeasureTheory Set
namespace Polylog.Cube

/-!
# Cube integral for the classical polylogarithm
-/

abbrev Box (n : ℕ) := Icc (0 : Fin n → ℝ) 1

theorem prod_bound {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Box n) :
    |∏ i, x i| ≤ 1 := by
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ x i := fun i _ => hx.1 i
  rw [abs_of_nonneg (Finset.prod_nonneg h0)]
  exact Finset.prod_le_one₀ h0 (fun i _ => hx.2 i)

theorem moment (n m : ℕ) :
    (∫ x in Box n, (∏ i, x i)^m) = (1 / ((m:ℝ)+1))^n := by
  have hu : (∫ x in Icc (0:ℝ) 1, x^m) = 1 / ((m:ℝ)+1) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  unfold Box
  simp_rw [← Finset.prod_pow]
  rw [volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  change (∫ x : Fin n → ℝ, ∏ i, x i ^ m
      ∂(Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) 1)))) = _
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => x^m),hu,Fintype.card_fin]

def expression (t : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  t / (1 - t * ∏ i, x i)

def total (t : ℝ) (n : ℕ) : ℝ := ∫ x in Box n, expression t x

theorem exp_integrable {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    IntegrableOn (expression t) (Box n) := by
  apply ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc
  unfold expression
  refine continuousOn_const.div (by fun_prop) (fun x hx => ?_)
  apply sub_ne_zero.mpr
  have he : |t * ∏ i, x i| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (prod_bound hx)) ht
  exact ((le_abs_self _).trans_lt he).ne'

theorem total_sum {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    HasSum (fun m : ℕ => t^(m+1) / ((m:ℝ)+1)^n) (total t n) := by
  let F (m : ℕ) (x : Fin n → ℝ) := t * (t * ∏ i, x i)^m
  let b (m : ℕ) := |t| * |t|^m
  have hb : Summable b := (summable_geometric_of_lt_one (abs_nonneg _) ht).mul_left _
  have ha : ∀ᵐ x ∂(volume.restrict (Box n)), |t * ∏ i, x i| ≤ |t| := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Box n) from measurableSet_Icc)]
      with x hx
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (prod_bound hx)
  have h : HasSum (fun m => ∫ x in Box n, F m x) (total t n) := by
    apply hasSum_integral_of_dominated_convergence (F:=F) (f:=expression t)
      (fun m _ => b m)
    · intro m
      exact (show Continuous (F m) by unfold F; fun_prop).aestronglyMeasurable
    · intro m
      filter_upwards [ha] with x hx
      unfold F b
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
    · exact Filter.Eventually.of_forall (fun _ => hb)
    · exact ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc continuousOn_const
    · filter_upwards [ha] with x hx
      unfold expression
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs];exact hx.trans_lt ht)).mul_left t
  refine h.congr_fun fun m => ?_
  have he : F m = fun x => t^(m+1) * (∏ i, x i)^m := by
    funext x
    unfold F
    rw [mul_pow,pow_succ',mul_assoc]
  rw [he,integral_const_mul,moment,div_pow,one_pow,← div_eq_mul_one_div]

theorem total_series {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    (total t n:ℂ) = series n (t:ℂ) := by
  rw [← (total_sum ht n).tsum_eq,Complex.ofReal_tsum,series]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_one]

end Polylog.Cube
