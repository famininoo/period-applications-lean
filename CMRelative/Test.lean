import CMRelative.Spectrum
import CMRelative.Rank

/-!
# A finite symbolic test for the minimal span dimension

The right hand side is an identity in a polynomial ring for each
total weight above the cutoff. All but finitely many are empty sums.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ.Degree
open Strict.Motion (base)
open ChowlaMilnor.Hypercube
open ChowlaMilnor.Relative
open MvPolynomial
namespace ChowlaMilnor.Dimension

lemma positive_fraction {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ q ∧ ∀ k : ℕ, value k a = H k q b := by
  have he (b : ℕ) (hb : (b:ZMod q) = a) (k : ℕ) : value k a = H k q b := by
    rw [value,H,← ZMod.toAddCircle_natCast b, hb, ZMod.toAddCircle_apply]
  by_cases h : (a:ZMod q).val = 0
  · refine ⟨q,NeZero.pos q,le_rfl,he _ ?_⟩
    have hz := ZMod.natCast_zmod_val (a:ZMod q)
    rw [h,Nat.cast_zero] at hz
    exact (ZMod.natCast_self q).trans hz
  exact ⟨_,Nat.one_le_iff_ne_zero.mpr h,(a:ZMod q).val_lt.le,he _ (ZMod.natCast_zmod_val _)⟩

variable {N : ℕ} [NeZero N] {J : Type} {I : J → Type} [∀ j, Fintype (I j)]
  {m : ∀ j, I j → ℕ} [∀ j i, NeZero (m j i)]

theorem products_test (s : Finset J) (k : ∀ j, I j → Weight 0)
    (h : ∀ j i, m j i ∣ N) (a : ∀ j (i : I j), (ZMod (m j i))ˣ)
    (c : J → qbar) (d : ℕ) :
    ∑ j ∈ s, (c j:ℂ) * (∏ i, value (k j i).val (a j i)) ∈ integralSpan d ↔
      ∀ r > d, ∑ j ∈ s with (∑ i, (k j i).val) = r,
        C (algebraMap qbar (base 0) (c j)) *
          (∏ i, normal (k j i) (h j i) (a j i)) = 0 := by
  choose b hb hm he using fun j i => positive_fraction (a j i)
  have hh := products_span_iff s (n:=fun j i => (k j i).val)
    (fun j i => (k j i).property.1) hb hm c d
  simp_rw [← he] at hh
  rw [hh]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  have hin := algebraicIndependent_iff_injective_aeval.mp (coordinates 0 N)
  rw [← hin.eq_iff,map_zero,map_sum]
  simp only [map_mul,aeval_C,map_prod,eval_normal]
  rfl

end ChowlaMilnor.Dimension
