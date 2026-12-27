import Low.Cayley
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A signed layer integral for a real logarithm

For a positive argument below 1, use the negative interval (-1,-u].
This lets the two signs use the same integrand 1/t, so the final period
will require no more variables than the input polynomial.
-/

noncomputable section
namespace Boyd.Low

open MeasureTheory Real Set

def strip (u : ℝ) : Set ℝ :=
  {t | (1 < t ∧ t ≤ u) ∨ (0 < u ∧ -1 < t ∧ t ≤ -u)}

def layer (u : ℝ) : ℝ → ℝ := (strip u).indicator (fun t => t⁻¹)

lemma strip_upper {u : ℝ} (hu : 1 ≤ u) : strip u = Ioc 1 u := by
  ext t
  simp only [strip, mem_ofPred_eq, mem_Ioc]
  constructor
  · rintro (h|⟨_,h₁,h₂⟩)
    · exact h
    · linarith
  · exact Or.inl

lemma strip_lower {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : strip u = Ioc (-1) (-u) := by
  ext t
  simp only [strip, mem_ofPred_eq, mem_Ioc]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨_,h⟩)
    · linarith
    · exact h
  · exact fun h => Or.inr ⟨hu,h⟩

lemma layer_zero : layer 0 = 0 := by
  have h : strip 0 = ∅ := by
    ext t
    simp only [strip, mem_ofPred_eq, mem_empty_iff_false]
    simp only [lt_self_iff_false, false_and, or_false, iff_false]
    intro h
    linarith [h.1, h.2]
  rw [layer,h,indicator_empty]
  rfl

private lemma inv_int {a b : ℝ} (h : ∀ t ∈ Icc a b, t ≠ 0) :
    Integrable ((Ioc a b).indicator (fun t : ℝ => t⁻¹)) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact ((continuousOn_id.inv₀ h).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma layer_integrable {u : ℝ} (hu : 0 ≤ u) : Integrable (layer u) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [layer_zero]
    exact integrable_zero _ _ _
  rcases le_total 1 u with h | h
  · rw [layer,strip_upper h]
    exact inv_int fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  · rw [layer,strip_lower hu h]
    exact inv_int fun _ ht => (ht.2.trans_lt (neg_neg_of_pos hu)).ne

lemma integral_layer {u : ℝ} (hu : 0 ≤ u) : (∫ t, layer u t) = log u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [layer_zero]
  rcases le_total 1 u with h | h
  · rw [layer, strip_upper h, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le h, integral_inv_of_pos zero_lt_one hu,div_one]
  · rw [layer,strip_lower hu h,integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_neg h), integral_inv_of_neg
        (by norm_num) (neg_neg_of_pos hu), neg_div_neg_eq,div_one]

lemma integral_layer_norm {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, ‖layer u t‖) = ‖log u‖ := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [layer_zero]
  rcases le_total 1 u with h | h
  · have hsign (t : ℝ) : ‖layer u t‖ = layer u t := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      rw [layer, strip_upper h]
      exact indicator_nonneg (fun _ ht => inv_nonneg.mpr (zero_le_one.trans ht.1.le)) _
    simp_rw [hsign]
    rw [integral_layer hu.le, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h)]
  · have hsign (t : ℝ) : ‖layer u t‖ = -layer u t := by
      rw [Real.norm_eq_abs, abs_of_nonpos]
      rw [layer,strip_lower hu h]
      exact indicator_nonpos (fun _ ht => inv_nonpos.mpr (ht.2.trans (neg_nonpos.mpr hu.le))) _
    simp_rw [hsign]
    rw [integral_neg, integral_layer hu.le, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hu.le h)]

variable {n : ℕ}

/-- Integration of the weighted logarithm by a single signed subgraph. -/
theorem integrate_layer (f w : Space n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable (fun x => w x * log (f x)))
    (region : MeasurableSet {p : ℝ × Space n | p.1 ∈ strip (f p.2)}) (hw : Measurable w) :
    let F := fun p : ℝ × Space n => w p.2 * layer (f p.2) p.1
    Integrable F (volume.prod volume) ∧
      (∫ p, F p ∂volume.prod volume) = ∫ x, w x * log (f x) := by
  intro F
  have hF : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' ?_).mpr
    · constructor
      · exact Filter.Eventually.of_forall fun x => (layer_integrable (hf x)).const_mul (w x)
      · refine hi.norm.congr (Filter.Eventually.of_forall fun x => ?_)
        change ‖w x * log (f x)‖ = ∫ y, ‖w x * layer (f x) y‖
        simp_rw [norm_mul]
        rw [integral_const_mul,integral_layer_norm (hf x)]
    · have he : F = fun p : ℝ × Space n => w p.2 *
          {t : ℝ × Space n | t.1 ∈ strip (f t.2)}.indicator (fun t => t.1⁻¹) p := by
        funext p
        by_cases hm : p.1 ∈ strip (f p.2)
        · rw [show F p = w p.2 * layer (f p.2) p.1 from rfl,layer,
            indicator_of_mem hm,indicator_of_mem (show p ∈ {t : ℝ × Space n |
              t.1 ∈ strip (f t.2)} from hm)]
        · rw [show F p = w p.2 * layer (f p.2) p.1 from rfl,layer,
            indicator_of_notMem hm,indicator_of_notMem (show p ∉ {t : ℝ × Space n |
              t.1 ∈ strip (f t.2)} from hm)]
      rw [he]
      exact ((hw.comp measurable_snd).mul (measurable_fst.inv.indicator region)).aestronglyMeasurable
  refine ⟨hF,?_⟩
  rw [integral_prod_symm F hF]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y, w x * layer (f x) y) = _
  rw [integral_const_mul,integral_layer (hf x)]

end Boyd.Low
