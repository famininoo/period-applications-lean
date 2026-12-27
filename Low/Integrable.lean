import Low.Jensen

/-!
# Integrability of logarithms on the full torus

The coefficient chosen by Jensen can change from fibre to fibre. To avoid
any generic-degree assumption, bound the negative of its logarithm by
the sum of the absolute logarithms of all coefficients. This includes
every specialized zero polynomial because the logarithm is zero there.
-/

noncomputable section
namespace Boyd.Low

open MeasureTheory Real MvPolynomial Set

variable {n : ℕ}

lemma point_bounded (P : MvPolynomial (Fin n) ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖pointValue P θ‖ ≤ B := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖(c:ℂ)‖, norm_nonneg _, ?_⟩
    intro θ
    simp [pointValue]
  | add f g hf hg =>
    obtain ⟨a,ha,hf⟩ := hf
    obtain ⟨b,hb,hg⟩ := hg
    refine ⟨a+b,add_nonneg ha hb,fun θ => ?_⟩
    simpa only [pointValue,map_add] using
      (norm_add_le (pointValue f θ) (pointValue g θ)).trans (add_le_add (hf θ) (hg θ))
  | mul_X f i hf =>
    obtain ⟨a,ha,hf⟩ := hf
    refine ⟨a,ha,fun θ => ?_⟩
    simpa only [pointValue,map_mul,map_X,eval_X,norm_mul,norm_torusPoint,mul_one] using hf θ

def coeffBound (P : MvPolynomial (Fin (n+1)) ℤ) (θ : Space n) : ℝ :=
  ∑ j ∈ Finset.range ((finSuccEquiv ℤ n P).natDegree+1),
    |sample ((finSuccEquiv ℤ n P).coeff j) θ|

lemma neg_inner_le (P : MvPolynomial (Fin (n+1)) ℤ) (θ : Space n) :
    -(inner P θ) ≤ coeffBound P θ := by
  let Q := slice P (torusPoint θ)
  change -log Q.mahlerMeasure ≤ _
  by_cases hQ : Q = 0
  · rw [hQ, Polynomial.mahlerMeasure_zero, Real.log_zero, neg_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hd : Q.natDegree ∈ Finset.range ((finSuccEquiv ℤ n P).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (slice_degree P _))
  calc
    _ ≤ -log ‖Q.leadingCoeff‖ :=
      neg_le_neg (Real.log_le_log h Q.leadingCoeff_le_mahlerMeasure)
    _ ≤ |log ‖Q.leadingCoeff‖| := neg_le_abs _
    _ = |sample ((finSuccEquiv ℤ n P).coeff Q.natDegree) θ| := by
      change |log ‖(slice P (torusPoint θ)).coeff Q.natDegree‖| = _
      rw [slice_coeff]
      rfl
    _ ≤ coeffBound P θ := Finset.single_le_sum (f := fun j =>
      |sample ((finSuccEquiv ℤ n P).coeff j) θ|) (fun _ _ => abs_nonneg _) hd

lemma inner_norm_le (P : MvPolynomial (Fin (n+1)) ℤ) (θ : Space n)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖pointValue P x‖ ≤ B) :
    ‖∫ a, ‖sample P (separate n (a,θ))‖ ∂segment‖ ≤
      (∫ _ : ℝ, 2*B ∂segment) + coeffBound P θ := by
  have hs : Integrable (fun a => sample P (separate n (a,θ))) segment := by
    simp_rw [separated]
    exact unit_integrable _
  have nonneg : 0 ≤ ∫ a, ‖sample P (separate n (a,θ))‖ ∂segment :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
  have hc : Integrable (fun _ : ℝ => 2*B) segment := integrable_const _
  calc
    _ ≤ ∫ a, 2*B - sample P (separate n (a,θ)) ∂segment := by
      apply integral_mono hs.norm (hc.sub hs)
      intro a
      have h : sample P (separate n (a,θ)) ≤ B :=
        (Real.log_le_self (norm_nonneg _)).trans (hb _)
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (∫ _ : ℝ, 2*B ∂segment) + -inner P θ := by
      rw [integral_sub hc hs,inner_eq,sub_eq_add_neg]
    _ ≤ _ := add_le_add le_rfl (neg_inner_le P θ)

theorem integrable (P : MvPolynomial (Fin n) ℤ) : Integrable (sample P) (box n) := by
  induction n with
  | zero =>
    have h : sample P = fun _ => sample P 0 :=
      funext fun θ => congrArg _ (Subsingleton.elim θ 0)
    rw [h]
    exact integrable_const _
  | succ n ih =>
    have hm : Measurable (sample P ∘ separate n) :=
      (sample_measurable P).comp (separate n).measurable
    rw [← (separate_mp n).integrable_comp_emb (separate n).measurableEmbedding]
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · refine Filter.Eventually.of_forall fun θ => ?_
      simp only [Function.comp_apply, separated]
      exact unit_integrable _
    · obtain ⟨B,hB,hb⟩ := point_bounded P
      have hc : Integrable (coeffBound P) (box n) := by
        unfold coeffBound
        apply integrable_finsetSum
        exact fun _ _ => (ih _).abs
      let _ : IsFiniteMeasure (box n) := by rw [box_pi]; infer_instance
      apply ((integrable_const (∫ _ : ℝ, 2*B ∂segment)).add hc).mono'
      · exact (hm.norm.stronglyMeasurable.integral_prod_left' (μ := segment)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun θ => inner_norm_le P θ hB hb

theorem jensen (P : MvPolynomial (Fin (n+1)) ℤ) :
    Integrable (inner P) (box n) ∧
      logMahlerMeasure (P.map (Int.castRingHom ℂ)) = ∫ θ, inner P θ ∂box n :=
  jensen_of_integrable P (integrable P)

end Boyd.Low
