import CM.NumberField

/-!
# The rational statements from number-field descent
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open HurwitzZeta

noncomputable section
namespace ChowlaMilnor

theorem rational_direct [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q) :
    LinearIndependent ℚ (fun i : Option {a : ℕ // 1≤a ∧ a<q ∧ a.Coprime q} =>
      Option.elim i (1:ℂ)
        (fun a => hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) k)) := by
  let : NeZero q := ⟨by omega⟩
  let K : IntermediateField ℚ ℂ := ⊥
  have h := strong_K_reduced hp hk K (q:=q) (inf_bot_eq _)
  exact h.restrict_scalars (by simpa [Algebra.smul_def] using (Rat.cast_injective (α:=K)))

theorem simultaneous_direct [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (f : ∀ n, (ZMod (Q n))ˣ → ℚ)
    (hne : ∃ n ∈ S, ∃ a, f n a≠0) :
    Transcendental ℚ (∑ n ∈ S, ∑ a : (ZMod (Q n))ˣ,
      (f n a:ℂ) * hurwitzZeta ((((a:ZMod (Q n)).val:ℝ) / Q n:ℝ) : UnitAddCircle) n) := by
  let K : ℕ → IntermediateField ℚ ℂ := fun _ => ⊥
  obtain ⟨n,hn,a,ha⟩ := hne
  exact varying hp hs K (Q:=Q) (fun _ _ => inf_bot_eq _) (fun n i => (f n i:ℂ))
    (fun n _ i => (K n).algebraMap_mem (f n i)) ⟨n,hn,a,Rat.cast_ne_zero.mpr ha⟩

end ChowlaMilnor
