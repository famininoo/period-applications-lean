import CMRelative.Box
import CMRelative.Weight
import CM.Translate

/-!
# Exact dimension for products at arbitrary rational Hurwitz arguments

A denominator need not be minimal. The arguments range from zero
(excluded) to one (included). No restrictions on how the different
arguments or weights overlap are imposed.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open ChowlaMilnor.Hypercube
open ZMod
namespace ChowlaMilnor.Dimension

variable {k q a d : ℕ} [NeZero q]

theorem graded_residue (hk : 2 ≤ k) (a : ZMod q) : Graded k (residue k a) := by
  let : FreeLine := FreeLine.assembled
  rw [residue_fourier hk]
  apply Graded.scale _ (IsAlgebraic.inv (isAlgebraic_natCast _))
  refine graded_sum _ _ (fun j _ => ?_)
  exact (of_period (expo_period PeriodInputs.paths hk j)).scale (root_algebraic _)

theorem graded_H (hk : 2 ≤ k) (a : ℕ) : Graded k (H k q a) := by
  have e : H k q a = (q:ℂ)^k * residue k (a:ZMod q) := by
    rw [H,residue,toAddCircle_natCast,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))),one_mul]
  rw [e]
  exact (graded_residue hk _).scale ((isAlgebraic_natCast _).pow k)

theorem sharp {z : ℝ} (hg : Graded k z) (hz : z ≠ 0) :
    ∀ d < k, (z:ℂ) ∉ integralSpan d ∧ ¬IsRealPeriodIn d z := by
  intro d hd
  have hn : (z:ℂ) ∉ integralSpan d :=
    fun h => hd.not_ge (hg.lower (Complex.ofReal_ne_zero.mpr hz) h)
  exact ⟨hn,fun h => hn (Submodule.subset_span ⟨z,⟨d,le_rfl,h⟩,rfl⟩)⟩

theorem one (hk : 2 ≤ k) (ha : 1 ≤ a) (haq : a ≤ q) :
    ∃ z : ℝ, (z:ℂ) = H k q a ∧ IsRealPeriodIn k z ∧
      ∀ d < k, (z:ℂ) ∉ integralSpan d ∧ ¬IsRealPeriodIn d z := by
  exact ⟨_,sum_eq hk haq,upper hk ha,sharp (by rw [sum_eq hk haq]; exact graded_H hk a) (sum_pos hk a).ne'⟩

variable {I : Type} [Fintype I] {n m b : I → ℕ} [∀ i, NeZero (m i)]

theorem presentation (hn : ∀ i, 2 ≤ n i) (hb : ∀ i, 1 ≤ b i) (hm : ∀ i, b i ≤ m i) :
    ∃ z : ℝ, (z:ℂ) = ∏ i, H (n i) (m i) (b i) ∧ IsRealPeriodIn (∑ i, n i) z ∧
      Graded (∑ i, n i) z ∧ z ≠ 0 := by
  let f (i : I) : ℝ := sumReal (n i) (m i) (b i)
  have he : ((∏ i, f i:ℝ):ℂ) = ∏ i, H (n i) (m i) (b i) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => sum_eq (hn i) (hm i)
  refine ⟨_,he,prod_upper _ _ _ (fun i _ => upper (hn i) (hb i)),?_,
    (Finset.prod_pos (fun i _ => sum_pos (hn i) (b i))).ne'⟩
  rw [he]
  exact graded_prod _ _ _ (fun i _ => graded_H (hn i) (b i))

/-- The minimum number of real integration variables is the sum of the weights. -/
theorem product (hn : ∀ i, 2 ≤ n i) (hb : ∀ i, 1 ≤ b i) (hm : ∀ i, b i ≤ m i) :
    ∃ z : ℝ, (z:ℂ) = ∏ i, H (n i) (m i) (b i) ∧ IsRealPeriodIn (∑ i, n i) z ∧
      ∀ d < ∑ i, n i, (z:ℂ) ∉ integralSpan d ∧ ¬IsRealPeriodIn d z := by
  obtain ⟨z,he,hp,hg,hz⟩ := presentation hn hb hm
  exact ⟨z,he,hp,sharp hg hz⟩

/-- The optimal degree in the algebraic linear span for polynomial
expressions in any such product. -/
theorem polynomial_product (hn : ∀ i, 2 ≤ n i) (hb : ∀ i, 1 ≤ b i) (hm : ∀ i, b i ≤ m i)
    (F : Polynomial qbar) (d : ℕ) :
    Polynomial.aeval (∏ i, H (n i) (m i) (b i)) F ∈ integralSpan d ↔
      F.natDegree * (∑ i, n i) ≤ d := by
  obtain ⟨z,he,hp,hg,hz⟩ := presentation hn hb hm
  rw [← he]
  refine ⟨hg.bound (Complex.ofReal_ne_zero.mpr hz) F,fun hd => ?_⟩
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ (fun j hj => (integralSpan d).smul_mem _ ?_)
  have hj' : j ≤ F.natDegree := by have := Finset.mem_range.mp hj;omega
  exact Submodule.subset_span ⟨z^j,⟨j * ∑ i, n i,(Nat.mul_le_mul_right _ hj').trans hd,
    Polylog.Power.power_presentation hp j⟩,Complex.ofReal_pow _ _⟩

end ChowlaMilnor.Dimension
