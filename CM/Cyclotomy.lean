import CM.Residue
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-! # Automorphisms fixing a coefficient field and acting on a cyclotomic field -/

noncomputable section

namespace ChowlaMilnor
open ZMod IntermediateField Polynomial
open OAI.NumberTheory.Transcendence

variable {q : ℕ} [NeZero q]

def rootsField (q : ℕ) [NeZero q] : IntermediateField ℚ ℂ :=
  ℚ⟮stdAddChar (1 : ZMod q)⟯

theorem rootsField_isCyclotomic :
    IsCyclotomicExtension {q} ℚ (rootsField q) := by
  have hp := root_primitive (1:(ZMod q)ˣ)
  rw [Units.val_one] at hp
  change IsCyclotomicExtension {q} ℚ (ℚ⟮stdAddChar (1 : ZMod q)⟯).toSubalgebra
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (root_algebraic _)]
  exact hp.adjoin_isCyclotomicExtension ℚ

instance rootsField_finite : FiniteDimensional ℚ (rootsField q) :=
  let _ := rootsField_isCyclotomic (q:=q)
  IsCyclotomicExtension.finiteDimensional {q} ℚ _

instance rootsField_galois : IsGalois ℚ (rootsField q) :=
  let _ := rootsField_isCyclotomic (q:=q)
  IsCyclotomicExtension.isGalois {q} ℚ _

lemma minpoly_fixed (K : IntermediateField ℚ ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z)
    (hdis : (ℚ⟮z⟯).LinearDisjoint K) :
    (minpoly ℚ z).map (algebraMap ℚ K) = minpoly K z := by
  have hk : IsIntegral K z := hz.isIntegral.tower_top
  have hf : adjoin K (ℚ⟮z⟯ : Set ℂ) = adjoin K {z} := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
    · exact (show ℚ⟮z⟯ ≤ (adjoin K {z}).restrictScalars ℚ from
        adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K z))
    · exact IntermediateField.subset_adjoin K _ (mem_adjoin_simple_self ℚ z)
  let _ := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have hr := hdis.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  rw [hf] at hr
  have hdeg := congrArg Cardinal.toNat hr
  change Module.finrank K (adjoin K {z}) = Module.finrank ℚ (ℚ⟮z⟯) at hdeg
  rw [adjoin.finrank hk,adjoin.finrank hz.isIntegral] at hdeg
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hk)
    ((minpoly.monic hz.isIntegral).map _) (minpoly.dvd K z ?_) ?_
  · rw [aeval_map_algebraMap, minpoly.aeval]
  · rw [natDegree_map,hdeg]

theorem cyclotomic_irreducible_of_disjoint (K : IntermediateField ℚ ℂ)
    (hdis : (rootsField q).LinearDisjoint K) : Irreducible (cyclotomic q K) := by
  have hp := root_primitive (1:(ZMod q)ˣ)
  rw [Units.val_one] at hp
  rw [← map_cyclotomic q (algebraMap ℚ K), cyclotomic_eq_minpoly_rat hp (NeZero.pos _),
      minpoly_fixed K _ (root_algebraic _) hdis]
  exact minpoly.irreducible ((root_algebraic _).isIntegral.tower_top)

theorem action_of_irreducible (K : IntermediateField ℚ ℂ)
    (hir : Irreducible (cyclotomic q K)) (t : (ZMod q)ˣ) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ j : ZMod q, σ (stdAddChar j) = stdAddChar (j*(t:ZMod q)) := by
  let z := stdAddChar (1 : ZMod q)
  have hz : IsAlgebraic ℚ z := root_algebraic _
  have hk : IsIntegral K z := hz.isIntegral.tower_top
  let b := adjoin.powerBasis hk
  have he : aeval (stdAddChar (t:ZMod q)) (minpoly K b.gen) = 0 := by
    have h₁ : minpoly K b.gen = minpoly K z := by
      rw [← minpoly.algHom_eq (adjoin K {z}).val (adjoin K {z}).val.injective]
      rfl
    have hp := root_primitive (1:(ZMod q)ˣ)
    rw [Units.val_one] at hp
    rw [h₁, ← show cyclotomic q K = minpoly K z from
        hp.minpoly_eq_cyclotomic_of_irreducible hir,
        (root_primitive t).minpoly_eq_cyclotomic_of_irreducible hir, minpoly.aeval]
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton z) (b.lift _ he)
  have hσz : σ z = stdAddChar (t : ZMod q) := (hσ b.gen).trans (b.lift_gen _ he)
  refine ⟨σ, fun j => ?_⟩
  have hj : z ^ j.val = stdAddChar j := by
    unfold z; rw [root_power, mul_one]
  rw [← hj,map_pow,hσz,root_power]

theorem cyclotomic_action (K : IntermediateField ℚ ℂ)
    (hdis : (rootsField q).LinearDisjoint K) (t : (ZMod q)ˣ) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ j : ZMod q, σ (stdAddChar j) = stdAddChar (j*(t:ZMod q)) :=
  action_of_irreducible K (cyclotomic_irreducible_of_disjoint K hdis) t

theorem action_of_inf (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hdis : (rootsField q) ⊓ K = ⊥) (t : (ZMod q)ˣ) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ j : ZMod q, σ (stdAddChar j) = stdAddChar (j*(t:ZMod q)) :=
  cyclotomic_action K (LinearDisjoint.of_inf_eq_bot hdis) t

end ChowlaMilnor
