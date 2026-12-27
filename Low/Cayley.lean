import Low.Integrable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Determinant

/-!
# Rational coordinates on the residual circles

The angle shift puts the image of the chart in (0,1) in the exact
normalization of the torus integral. The missing faces have measure zero.
-/

noncomputable section
namespace Boyd.Low

open MeasureTheory Real MvPolynomial Set

def angle (x : ℝ) := (arctan x + π/2)/π

def rationalCircle (x : ℝ) : ℂ :=
  -((1 + (x:ℂ) * Complex.I)^2 / (1 + (x:ℂ)^2))

lemma arc_angle (x : ℝ) : arc (angle x) = rationalCircle x := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have eq : 2 * (π:ℂ) * (angle x:ℂ) * Complex.I =
      (arctan x:ℂ) * Complex.I + (arctan x:ℂ) * Complex.I + π * Complex.I := by
    unfold angle
    push_cast
    field_simp
    ring
  have hsq : ((√(1 + x^2):ℝ):ℂ)^2 = 1 + (x:ℂ)^2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [arc, eq, Complex.exp_add_pi_mul_I, Complex.exp_add, ← pow_two,
    Complex.exp_ofReal_mul_I, Real.sin_arctan, Real.cos_arctan]
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, div_pow, hsq]
  rfl

lemma angle_injective : Function.Injective angle := by
  intro a b h
  apply arctan_injective
  exact add_right_cancel ((div_left_inj' Real.pi_ne_zero).mp h)

lemma angle_mem (x : ℝ) : angle x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := arctan_mem_Ioo x
  exact ⟨(lt_div_iff₀ pi_pos).mpr (by linarith),(div_lt_iff₀ pi_pos).mpr (by linarith)⟩

lemma angle_surj {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : ∃ x, angle x = y := by
  have hl := mul_pos hy.1 pi_pos
  have hr := mul_lt_mul_of_pos_right hy.2 pi_pos
  refine ⟨tan (y*π-π/2),?_⟩
  rw [angle, arctan_tan (by linarith) (by linarith), sub_add_cancel,
    mul_div_cancel_right₀ _ Real.pi_ne_zero]

variable {n : ℕ}

def chart (x : Space n) : Space n := fun i => angle (x i)

lemma chart_injective (n : ℕ) : Function.Injective (chart (n := n)) := by
  intro x y h
  exact funext fun i => angle_injective (congrFun h i)

lemma chart_range (n : ℕ) :
    chart '' (univ : Set (Space n)) = univ.pi fun _ : Fin n => Ioo (0:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    exact fun _ _ => angle_mem _
  · intro hy
    choose x hx using fun i => angle_surj (hy i (mem_univ _))
    exact ⟨x,mem_univ _,funext hx⟩

lemma chart_volume (n : ℕ) :
    volume.restrict (chart '' (univ : Set (Space n))) = box n := by
  rw [chart_range]
  apply Measure.restrict_congr_set
  exact Measure.univ_pi_Ioo_ae_eq_Icc (f := (0 : Space n)) (g := 1)

lemma torus_chart (x : Space n) :
    torusPoint (chart x) = fun i => rationalCircle (x i) := by
  funext i
  simpa only [torusPoint,chart,arc,Complex.ofReal_mul,Complex.ofReal_ofNat] using arc_angle (x i)

def rate (x : ℝ) := (1/(1+x^2))/π

def jac (x : Space n) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i =>
    rate (x i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)

lemma angle_deriv (x : ℝ) : HasDerivAt angle (rate x) x :=
  ((hasDerivAt_arctan x).add_const (π/2)).div_const π

lemma chart_deriv (x : Space n) : HasFDerivAt chart (jac x) x := by
  unfold chart jac
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (angle_deriv (x i)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) i x)
  convert h using 1
  · rfl
  · ext v
    simp [mul_comm]

def weight (x : Space n) : ℝ := ∏ i, (1+(x i)^2)⁻¹

lemma weight_nonneg (x : Space n) : 0 ≤ weight x :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma jac_det (x : Space n) : (jac x).det = ∏ i, rate (x i) := by
  have h : (jac x).toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i => rate (x i)) := by
    ext v i
    simp [jac, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  change LinearMap.det (jac x).toLinearMap = _
  rw [h, LinearMap.det_toLin', Matrix.det_diagonal]

lemma normalized_jac (x : Space n) : π^n * |(jac x).det| = weight x := by
  rw [jac_det, abs_of_nonneg (Finset.prod_nonneg fun i _ => by unfold rate; positivity)]
  simp only [rate,one_div, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, weight]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Real.pi_ne_zero)

theorem chart_integral (f : Space n → ℝ) (hi : Integrable f (box n)) :
    Integrable (fun x => weight x * f (chart x)) ∧
    π^n * (∫ θ, f θ ∂box n) = ∫ x, weight x * f (chart x) := by
  have hd : ∀ x ∈ (univ : Set (Space n)), HasFDerivWithinAt chart (jac x) univ x :=
    fun x _ => (chart_deriv x).hasFDerivWithinAt
  have hin : IntegrableOn f (chart '' (univ : Set (Space n))) := by
    rwa [IntegrableOn,chart_volume]
  have h₁ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ hd (chart_injective n).injOn f).mp hin
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hd (chart_injective n).injOn f
  rw [integrableOn_univ] at h₁
  rw [chart_volume,setIntegral_univ] at h₂
  constructor
  · simpa only [smul_eq_mul, ← mul_assoc,normalized_jac] using h₁.const_mul (π^n)
  · rw [h₂,← integral_const_mul]
    simp only [smul_eq_mul,← mul_assoc,normalized_jac]

def ordinate (P : MvPolynomial (Fin (n+1)) ℤ) (x : Space n) : ℝ :=
  (slice P (fun i => rationalCircle (x i))).mahlerMeasure

theorem rational_jensen (P : MvPolynomial (Fin (n+1)) ℤ) :
    Integrable (fun x => weight x * log (ordinate P x)) ∧
    π^n * logMahlerMeasure (P.map (Int.castRingHom ℂ)) =
      ∫ x, weight x * log (ordinate P x) := by
  obtain ⟨hi,h⟩ := jensen P
  rw [h]
  simpa only [inner,torus_chart,ordinate] using chart_integral (inner P) hi

end Boyd.Low
