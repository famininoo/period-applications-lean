import CMRelative.Positive

/-!
# Exact Wan degrees for multiple zeta values and rational Hurwitz products

All semialgebraic sets here are over the real algebraic numbers.
The definition allows unbounded sets with finite volume.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Dimension
open ChowlaMilnor.Hypercube
namespace ChowlaMilnor.Fibers

theorem graded_power {n : ℕ} {x : ℝ} (h : Graded n x) (j : ℕ) :
    Graded (j*n) ((x^j:ℝ):ℂ) := by
  rw [Complex.ofReal_pow]
  induction j with
  | zero =>
    rw [zero_mul,pow_zero]
    exact graded_constant isAlgebraic_one
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul h

/-- In particular, the volume degree of every positive power of a multiple
zeta value is one more than its weight, counting the multiplicity. -/
theorem wan_mzv {s : List ℕ} (hs : Admissible s) (j : ℕ) :
    Wan (mzv s ^ j) (j*s.sum+1) :=
  wan_of_positive ((positive_mzv hs).power j) (pow_ne_zero _ hs.mzv_pos.ne')
    (graded_power (Multiple.graded_mzv hs) j)

variable {I J : Type} [Fintype I] [Fintype J]

lemma all_mzv (s : I → List ℕ) (hs : ∀ i, Admissible (s i)) :
    PositiveIn (∑ i, (s i).sum) (∏ i, mzv (s i)) ∧
    0 < ∏ i, mzv (s i) ∧
    Graded (∑ i, (s i).sum) ((∏ i, mzv (s i):ℝ):ℂ) := by
  refine ⟨positive_product _ _ _ (fun i _ => positive_mzv (hs i)),
      Finset.prod_pos (fun i _ => (hs i).mzv_pos),?_⟩
  rw [Complex.ofReal_prod]
  exact graded_prod _ _ _ (fun i _ => Multiple.graded_mzv (hs i))

variable {n q a : J → ℕ} [∀ j, NeZero (q j)]

lemma all_hurwitz (hn : ∀ j, 2 ≤ n j) (ha : ∀ j, 1 ≤ a j) (hq : ∀ j, a j ≤ q j) :
    ∃ x : ℝ, (x:ℂ) = ∏ j, H (n j) (q j) (a j) ∧
      PositiveIn (∑ j, n j) x ∧ 0 < x ∧ Graded (∑ j, n j) x := by
  let z (j : J) := sumReal (n j) (q j) (a j)
  have he : ((∏ j, z j:ℝ):ℂ) = ∏ j, H (n j) (q j) (a j) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => sum_eq (hn j) (hq j)
  refine ⟨_,he,positive_product _ _ _ (fun j _ => positive_hurwitz (hn j) (ha j)),
    Finset.prod_pos (fun j _ => sum_pos (hn j) (a j)),?_⟩
  rw [he]
  exact graded_prod _ _ _ (fun j _ => graded_H (hn j) (a j))

theorem wan_hurwitz (hn : ∀ j, 2 ≤ n j) (ha : ∀ j, 1 ≤ a j) (hq : ∀ j, a j ≤ q j) :
    ∃ x : ℝ, (x:ℂ) = ∏ j, H (n j) (q j) (a j) ∧ Wan x ((∑ j, n j)+1) := by
  obtain ⟨x,he,hp,hx,hg⟩ := all_hurwitz hn ha hq
  exact ⟨x,he,wan_of_positive hp hx.ne' hg⟩

/-- The dimensions of a product of ordinary multiple zeta values
and rational-argument Hurwitz zeta values. Both products may be empty. -/
theorem wan_mixed (s : I → List ℕ) (hs : ∀ i, Admissible (s i))
    (hn : ∀ j, 2 ≤ n j) (ha : ∀ j, 1 ≤ a j) (hq : ∀ j, a j ≤ q j) :
    ∃ x : ℝ, (x:ℂ) = (∏ i, (mzv (s i):ℂ)) * ∏ j, H (n j) (q j) (a j) ∧
      Wan x ((∑ i, (s i).sum)+(∑ j, n j)+1) ∧
      IsRealPeriodIn ((∑ i, (s i).sum)+(∑ j, n j)) x ∧
      ∀ d < (∑ i, (s i).sum)+(∑ j, n j), (x:ℂ) ∉ semiSpan d := by
  obtain ⟨hp,hx,hg⟩ := all_mzv s hs
  obtain ⟨y,he,hp',hy,hg'⟩ := all_hurwitz hn ha hq
  have hz : Graded ((∑ i, (s i).sum)+(∑ j, n j)) (((∏ i, mzv (s i)) * y:ℝ):ℂ) := by
    rw [Complex.ofReal_mul]
    exact hg.mul hg'
  have hm : IsRealPeriodIn (∑ i, (s i).sum) (∏ i, mzv (s i)) :=
    prod_upper _ _ _ fun i _ => Multiple.mzv_upper (hs i)
  obtain ⟨w,hw,hr,_⟩ := presentation hn ha hq
  have hyw : y=w := Complex.ofReal_injective (he.trans hw.symm)
  rw [← hyw] at hr
  refine ⟨_,?_,wan_of_positive (hp.mul hp') (mul_pos hx hy).ne' hz,
    Polylog.Power.product_presentation hm hr,?_⟩
  · rw [Complex.ofReal_mul,Complex.ofReal_prod,he]
  · intro d hd hu
    exact hd.not_ge (semi_lower hz (Complex.ofReal_ne_zero.mpr (mul_pos hx hy).ne') hu)

end ChowlaMilnor.Fibers
