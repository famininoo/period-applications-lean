import Strict.Sequence
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Exact transcendence degree of adjoining the next Mahler layer

This works for any countable intermediate field contained in the low period
field.  In particular one can include π or work just with the measures.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion

open Cardinal
open MultivariableMahlerMeasure (intLogMahlerSet)

def layer (n : ℕ) : Set ℂ :=
  Complex.ofReal '' MultivariableMahlerMeasure.intLogMahlerSet n

def mahlerField (n : ℕ) := IntermediateField.adjoin qbar (layer n)

lemma countable_layer (n : ℕ) : (layer n).Countable := by
  have : Countable (MvPolynomial (Fin n) ℤ) := mk_le_aleph0_iff.mp <|
    MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  apply Set.Countable.image
  apply (Set.countable_range (@Orbit.measurement n)).mono
  rintro _ ⟨P,_,rfl⟩
  exact ⟨P,rfl⟩

lemma countable_adjoin (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    {s : Set ℂ} (hs : s.Countable) : Countable (IntermediateField.adjoin K s) := by
  have := hs.to_subtype
  apply mk_le_aleph0_iff.mp
  exact (IntermediateField.cardinalMk_adjoin_le K s).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)

lemma countable_mahler (n : ℕ) : Countable (mahlerField n) := by
  have : Countable qbar := mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans
      (max_le mk_le_aleph0 le_rfl)
  exact countable_adjoin qbar (countable_layer n)

lemma mahler_le {n : ℕ} (hn : 1 ≤ n) : mahlerField n ≤ base n := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact set_mem hn hx

lemma restrict_ai {K L : IntermediateField qbar ℂ} (h : K ≤ L)
    {ι : Type} {x : ι → ℂ} (hx : AlgebraicIndependent L x) :
    AlgebraicIndependent K x := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.restrictScalars (algebraMap K L).injective

lemma trdeg_countable (K : IntermediateField qbar ℂ) [Countable K] {s : Set ℂ}
    (hs : s.Countable) {x : ℕ → ℂ} (h : ∀ j, x j ∈ s)
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg K (IntermediateField.adjoin K s) = ℵ₀ := by
  let A := IntermediateField.adjoin K s
  let y : ℕ → A := fun j => ⟨x j,IntermediateField.subset_adjoin K s (h j)⟩
  have hy : AlgebraicIndependent K y := AlgebraicIndependent.of_comp A.val hx
  refine le_antisymm ?_ (mk_nat ▸ hy.cardinalMk_le_trdeg)
  have : Countable A := countable_adjoin K hs
  change Algebra.trdeg K A ≤ _
  exact ciSup_le' (fun i => (mk_set_le i.val).trans mk_le_aleph0)

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog in
theorem trdeg_of_le {n : ℕ} (hn : 1 ≤ n) (K : IntermediateField qbar ℂ)
    [Countable K] (hk : K ≤ base n) :
    Algebra.trdeg K (IntermediateField.adjoin K (layer (n+1))) = ℵ₀ := by
  obtain ⟨x,_,_,hmem,hx⟩ := gap_sequence hp hlog hn
  exact trdeg_countable K (countable_layer (n+1)) (fun j =>
    ⟨x j,(hmem j).1,rfl⟩) (restrict_ai hk hx)

include hp hlog in
theorem mahler_step {n : ℕ} (hn : 1 ≤ n) :
    Algebra.trdeg (mahlerField n) (IntermediateField.adjoin (mahlerField n)
      (layer (n+1))) = ℵ₀ := by
  have := countable_mahler n
  exact trdeg_of_le hp hlog hn _ (mahler_le hn)

end Strict.Motion
