import CMRelative.Normal

/-!
# Exact ranks of arbitrary finite families of products

The smaller coefficient field need not be linearly disjoint from
a cyclotomic field. Repetitions of weights, conductors, individual
residues, rows, and factors are allowed.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Strict.Motion (base)
open MvPolynomial Module
namespace ChowlaMilnor.Relative

variable {d N : ℕ} [NeZero N]
variable (K : Type) [Field K] [Algebra K (base d)] [Algebra K ℂ]
  [IsScalarTower K (base d) ℂ]

/-- Equality of the ranks over any subfield acting through the field of constants. -/
theorem specializations_rank {J : Type} (P : J → RingAt d N) :
    finrank K (Submodule.span K (Set.range (fun j => aeval coordinate (P j)))) =
      finrank K (Submodule.span K (Set.range P)) := by
  let F : RingAt d N →ₗ[K] ℂ :=
    (aeval coordinate : RingAt d N →ₐ[base d] ℂ).toLinearMap.restrictScalars K
  have hin : Function.Injective F :=
    algebraicIndependent_iff_injective_aeval.mp (coordinates d N)
  have he := (Submodule.equivMapOfInjective F hin (Submodule.span K (Set.range P))).finrank_eq
  rw [Submodule.map_span,← Set.range_comp] at he
  exact he.symm

theorem specializations_independent {J : Type} (P : J → RingAt d N) :
    LinearIndependent K (fun j => aeval coordinate (P j)) ↔ LinearIndependent K P := by
  let F : RingAt d N →ₗ[K] ℂ :=
    (aeval coordinate : RingAt d N →ₐ[base d] ℂ).toLinearMap.restrictScalars K
  have hin : Function.Injective F :=
    algebraicIndependent_iff_injective_aeval.mp (coordinates d N)
  exact ⟨fun h => LinearIndependent.of_comp F h,
    fun h => h.map' F (LinearMap.ker_eq_bot.mpr hin)⟩

/-- Arbitrary products of rational-argument Hurwitz zeta values. The
empty product is 1 and can be included as a row. -/
theorem product_rank {J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    {m : ∀ j, I j → ℕ} [∀ j i, NeZero (m j i)]
    (k : ∀ j, I j → Weight d) (h : ∀ j i, m j i ∣ N)
    (a : ∀ j (i : I j), (ZMod (m j i))ˣ) :
    finrank K (Submodule.span K (Set.range (fun j => ∏ i, value (k j i).val (a j i)))) =
      finrank K (Submodule.span K
        (Set.range (fun j => ∏ i, normal (k j i) (h j i) (a j i)))) := by
  have hm : (fun j => aeval coordinate (∏ i, normal (k j i) (h j i) (a j i))) =
      (fun j => ∏ i, value (k j i).val (a j i)) := by
    funext j
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => eval_normal _ _ _
  rw [← hm]
  exact specializations_rank K (fun j => ∏ i, normal (k j i) (h j i) (a j i))

/-- Linear independence, allowing even an infinite indexing set of rows. -/
theorem product_independent_iff {J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    {m : ∀ j, I j → ℕ} [∀ j i, NeZero (m j i)]
    (k : ∀ j, I j → Weight d) (h : ∀ j i, m j i ∣ N)
    (a : ∀ j (i : I j), (ZMod (m j i))ˣ) :
    LinearIndependent K (fun j => ∏ i, value (k j i).val (a j i)) ↔
      LinearIndependent K (fun j => ∏ i, normal (k j i) (h j i) (a j i)) := by
  have he := specializations_independent K (fun j => ∏ i, normal (k j i) (h j i) (a j i))
  simp only [map_prod,eval_normal] at he
  exact he

end ChowlaMilnor.Relative
