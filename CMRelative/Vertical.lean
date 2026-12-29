import CMRelative.Cuts
import OAI.NumberTheory.Transcendence.Geo.SA.Points
import Mathlib.Algebra.Polynomial.Roots

/-!
# Integrating a semialgebraic indicator in one variable

Quantifier elimination followed by specialization in the last variable
gives a uniform bound for the number of frontier points. The length
relation can therefore be expressed by a fixed finite formula.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Geo
open Filter Set MeasureTheory
open scoped ENNReal Topology
namespace ChowlaMilnor.Fibers

variable {n : ℕ}

/-- Uniform over arbitrarily large real parameters. -/
theorem cuts [SA.QE] (S : (Fin n → ℝ) → Set ℝ)
    (hs : SA ∅ (fun z : (Fin n → ℝ) × ℝ => z.2 ∈ S z.1)) :
    ∃ B : ℕ, ∀ x, ∃ F : Finset ℝ, frontier (S x) ⊆ (F : Set ℝ) ∧ F.card ≤ B := by
  classical
  let p := fun z : Option (Fin n) → ℝ => z none ∈ S (fun i => z (some i))
  have hp : SA ∅ p := by unfold p;sadef
  let b : Option (Fin n) → Polynomial (MvPolynomial (Fin n) ℤ) :=
    fun i => i.elim Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j))
  let e := Int.castRingHom ℝ
  obtain ⟨T,hT⟩ := (hp.qf_empty e).curve MvPolynomial.C b
  refine ⟨∑ P ∈ T, P.natDegree, fun x => ?_⟩
  let g := MvPolynomial.eval₂Hom e x
  let roots := fun P : Polynomial (MvPolynomial (Fin n) ℤ) => (P.map g).roots.toFinset
  refine ⟨T.biUnion roots,?_,?_⟩
  · intro t ht
    rcases hT g (by simp [g]) t with hl|⟨P,hP,hn,he⟩
    · have he (u : ℝ) :
          p (fun i => (b i).eval₂ g u) ↔ u ∈ S x := by simp [p,b,g]
      simp only [he] at hl
      rw [frontier_eq_closure_inter_closure] at ht
      obtain ⟨_,hu,hv⟩ := ((mem_closure_iff_frequently.mp ht.1).and_eventually hl).exists
      obtain ⟨_,hw,hz⟩ := ((mem_closure_iff_frequently.mp ht.2).and_eventually hl).exists
      exact False.elim (hw (hz.mp (hv.mpr hu)))
    · refine Finset.mem_biUnion.mpr ⟨P,hP,?_⟩
      unfold roots
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,
          Polynomial.IsRoot,Polynomial.eval_map]
      exact he
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun P _ => ?_)
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      Polynomial.natDegree_map_le)

theorem sa_length (r : ℕ) {X : Type} [SACoord X]
    (S : X → Set ℝ) (hs : SA ∅ (fun z : X × ℝ => z.2 ∈ S z.1))
    (y : X → ℝ) (hy : SA ∅ y) : SA ∅ (fun x => Length r (S x) (y x)) := by
  induction r generalizing X with
  | zero => simp only [Length];sadef
  | succ r ih =>
    simp only [Length]
    apply SA.or
    · sadef
    apply SA.real_exists
    apply SA.real_exists
    apply SA.real_exists
    apply SA.and
    · unfold Step
      sadef
    apply ih
    · simp only [Set.mem_inter_iff,Set.mem_Ici]
      sadef
    · sadef

theorem sa_volume [SA.QE] (S : (Fin n → ℝ) → Set ℝ)
    (hs : SA ∅ (fun z : (Fin n → ℝ) × ℝ => z.2 ∈ S z.1)) :
    SA ∅ (fun x => volume.real (S x)) := by
  obtain ⟨B,hB⟩ := cuts S hs
  have he : SA ∅ (fun z : (Fin n → ℝ) × ℝ => Length B (S z.1) z.2) :=
    sa_length B (fun z => S z.1) (by sadef) Prod.snd (by sadef)
  refine SA.of_iff (fun x y => Length B (S x) y ∨
    (¬(∃ z, Length B (S x) z)) ∧ y = 0) (by sadef) ?_
  intro x y
  obtain ⟨F,hf,hc⟩ := hB x
  constructor
  · rintro rfl
    by_cases h : volume (S x) = ∞
    · exact Or.inr ⟨fun ⟨_,e⟩ => e.sound.1 h,by simp [Measure.real,h]⟩
    exact Or.inl (complete h F hf hc)
  rintro (h|⟨hn,rfl⟩)
  · exact h.sound.2
  have h : volume (S x) = ∞ := by
    by_contra e
    exact hn ⟨_,complete e F hf hc⟩
  simp [Measure.real,h]

end ChowlaMilnor.Fibers
