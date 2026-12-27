import FormalConjecturesForMathlib.Analysis.MvPolynomial.MahlerMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Jensen on one circle of the unit cube

The residual function is the logarithm of the ordinary non-logarithmic
Mahler measure of the specialized polynomial. This retains the leading
coefficient, so no choice of roots as functions of the parameter is needed.
-/

noncomputable section
namespace Boyd.Low

open MeasureTheory Real MvPolynomial Set

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Cube (n : ℕ) : Set (Space n) := Set.Icc 0 1
abbrev segment : Measure ℝ := volume.restrict (Icc 0 1)
abbrev box (n : ℕ) : Measure (Space n) := volume.restrict (Cube n)

variable {n : ℕ}

def arc (t : ℝ) : ℂ := Complex.exp (2 * π * t * Complex.I)

@[fun_prop] lemma arc_continuous : Continuous arc := by unfold arc; fun_prop

lemma unit_integral (Q : Polynomial ℂ) :
    (∫ y, log ‖Q.eval (arc y)‖ ∂segment) = Q.logMahlerMeasure := by
  have h (t : ℝ) : arc t = circleMap 0 1 (2*π*t) := by simp [arc,circleMap]
  unfold segment
  simp_rw [h]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_comp_mul_left (fun x => log ‖Q.eval (circleMap 0 1 x)‖)
      (by positivity), mul_zero, mul_one, Polynomial.logMahlerMeasure_def, circleAverage_def]

lemma unit_integrable (Q : Polynomial ℂ) :
    Integrable (fun y => log ‖Q.eval (arc y)‖) segment := by
  have h := Q.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2*π)
  rw [zero_div, div_self (by positivity : 2*π ≠ 0)] at h
  have harc (t : ℝ) : arc t = circleMap 0 1 (2*π*t) := by simp [arc,circleMap]
  simp_rw [harc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h

def slice (P : MvPolynomial (Fin (n+1)) ℤ) (z : Fin n → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℤ n P).map (eval₂Hom (Int.castRingHom ℂ) z)

lemma slice_eval (P : MvPolynomial (Fin (n+1)) ℤ) (z : Fin n → ℂ) (a : ℂ) :
    (slice P z).eval a = eval (Fin.cons a z) (P.map (Int.castRingHom ℂ)) := by
  unfold slice
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,Polynomial.map_add,Polynomial.eval_add,hf,hg]
  | mul_X f i ih =>
    cases i using Fin.cases <;>
      simp [finSuccEquiv_X_zero,finSuccEquiv_X_succ,ih]

lemma slice_coeff (P : MvPolynomial (Fin (n+1)) ℤ) (z : Fin n → ℂ) (j : ℕ) :
    (slice P z).coeff j =
      eval z (((finSuccEquiv ℤ n P).coeff j).map (Int.castRingHom ℂ)) := by
  rw [slice, Polynomial.coeff_map, MvPolynomial.eval_map]
  rfl

lemma slice_degree (P : MvPolynomial (Fin (n+1)) ℤ) (z : Fin n → ℂ) :
    (slice P z).natDegree ≤ (finSuccEquiv ℤ n P).natDegree :=
  Polynomial.natDegree_map_le

def pointValue (P : MvPolynomial (Fin n) ℤ) (θ : Space n) : ℂ :=
  eval (torusPoint θ) (P.map (Int.castRingHom ℂ))

def sample (P : MvPolynomial (Fin n) ℤ) (θ : Space n) : ℝ := log ‖pointValue P θ‖

@[fun_prop] lemma torus_continuous (n : ℕ) :
    Continuous (fun θ : Space n => torusPoint θ) := by
  unfold torusPoint
  fun_prop

@[fun_prop] lemma pointValue_continuous (P : MvPolynomial (Fin n) ℤ) :
    Continuous (pointValue P) :=
  (MvPolynomial.continuous_eval _).comp (torus_continuous n)

@[fun_prop] lemma sample_measurable (P : MvPolynomial (Fin n) ℤ) :
    Measurable (sample P) := by
  unfold sample
  fun_prop

lemma box_pi (n : ℕ) : box n = Measure.pi (fun _ : Fin n => segment) := by
  change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (Icc 0 1) = _
  rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rfl

def separate (n : ℕ) : ℝ × Space n ≃ᵐ Space (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

lemma separate_mp (n : ℕ) : MeasurePreserving (separate n) (segment.prod (box n)) (box (n+1)) := by
  rw [box_pi,box_pi]
  exact (measurePreserving_piFinSuccAbove (fun _ => segment) 0).symm

lemma separated (P : MvPolynomial (Fin (n+1)) ℤ) (a : ℝ) (θ : Space n) :
    sample P (separate n (a,θ)) = log ‖(slice P (torusPoint θ)).eval (arc a)‖ := by
  rw [sample, pointValue, slice_eval]
  have h : torusPoint (separate n (a,θ)) = Fin.cons (arc a) (torusPoint θ) := by
    funext i
    cases i using Fin.cases <;>
      simp [separate, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        torusPoint, arc]
  rw [h]

def inner (P : MvPolynomial (Fin (n+1)) ℤ) (θ : Space n) : ℝ :=
  log (slice P (torusPoint θ)).mahlerMeasure

lemma inner_eq (P : MvPolynomial (Fin (n+1)) ℤ) (θ : Space n) :
    (∫ a, sample P (separate n (a,θ)) ∂segment) = inner P θ := by
  simp_rw [separated]
  rw [unit_integral, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  rfl

theorem jensen_of_integrable (P : MvPolynomial (Fin (n+1)) ℤ)
    (h : Integrable (sample P) (box (n+1))) :
    Integrable (inner P) (box n) ∧
      logMahlerMeasure (P.map (Int.castRingHom ℂ)) = ∫ θ, inner P θ ∂box n := by
  have hi := ((separate_mp n).integrable_comp_emb (separate n).measurableEmbedding).mpr h
  constructor
  · have h' := hi.integral_prod_right
    simpa only [Function.comp_apply,inner_eq] using h'
  · change (∫ θ, sample P θ ∂box (n+1)) = _
    rw [← (separate_mp n).integral_comp (separate n).measurableEmbedding (sample P),
      integral_prod_symm (fun x => sample P (separate n x)) hi]
    simp only [inner_eq]

end Boyd.Low
