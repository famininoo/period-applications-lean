import Strict.Trdeg

/-! # Exact gaps even after adjoining all lower-dimensional real periods. -/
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

lemma countable_presentations (n : ℕ) : Countable (KZ.Presentation n) := by
  have : Countable realAlg := mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℝ)).trans
      (max_le mk_le_aleph0 le_rfl)
  have : Countable (MvPolynomial (Fin n) realAlg) := mk_le_aleph0_iff.mp <|
    MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  let f (p : KZ.Presentation n) := (p.region,p.numerator,p.denominator)
  have h : Function.Injective f := by
    rintro ⟨r,p,q⟩ ⟨r',p',q'⟩
    simp [f]
  exact h.countable

lemma countable_generators (n : ℕ) : (generators n).Countable := by
  let := countable_presentations
  have h := Set.countable_range (fun p : Σ k, KZ.Presentation k =>
    (p.2.value:ℂ))
  apply Set.Countable.insert
  apply h.mono
  rintro z ⟨k,_,x,⟨p,_,e⟩,rfl⟩
  exact ⟨⟨k,p⟩,congrArg Complex.ofReal e⟩

lemma countable_base (n : ℕ) : Countable (base n) := by
  have : Countable qbar := mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans
      (max_le mk_le_aleph0 le_rfl)
  exact countable_adjoin qbar (countable_generators n)

def relativeDegree {K L : IntermediateField qbar ℂ} (h : K ≤ L) : Cardinal :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  Algebra.trdeg K L

theorem exact_of_seq {K L : IntermediateField qbar ℂ} (h : K ≤ L)
    (hc : Countable L) {x : ℕ → ℂ} (hs : ∀ j, x j ∈ L)
    (hx : AlgebraicIndependent K x) :
    relativeDegree h = ℵ₀ := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let y : ℕ → L := fun j => ⟨x j,hs j⟩
  have hy : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K L ℂ) hx
  change Algebra.trdeg K L = ℵ₀
  refine le_antisymm ?_ (mk_nat ▸ hy.cardinalMk_le_trdeg)
  exact ciSup_le' (fun i => (mk_set_le i.val).trans mk_le_aleph0)

theorem mahler_mono : Monotone mahlerField := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  apply IntermediateField.adjoin.mono
  exact Set.image_mono (Strict.step n)

theorem in_field {n : ℕ} {x : ℝ} (h : x ∈ MultivariableMahlerMeasure.intLogMahlerSet n) :
    (x:ℂ) ∈ mahlerField n :=
  IntermediateField.subset_adjoin qbar (layer n) ⟨x,h,rfl⟩

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog

theorem mahler_trdeg {n m : ℕ} (hn : 1 ≤ n) (hm : n < m) :
    relativeDegree (mahler_mono hm.le) = ℵ₀ := by
  obtain ⟨x,_,_,hmem,hx⟩ := gap_sequence hp hlog hn
  exact exact_of_seq _ (countable_mahler m)
    (fun j => mahler_mono hm (in_field (hmem j).1)) (restrict_ai (mahler_le hn) hx)

theorem period_trdeg {n m : ℕ} (hn : 1 ≤ n) (hm : n < m) :
    relativeDegree (base_mono hm.le) = ℵ₀ := by
  obtain ⟨x,_,_,hmem,hx⟩ := gap_sequence hp hlog hn
  exact exact_of_seq _ (countable_base m)
    (fun j => base_mono hm (set_mem (Nat.succ_pos n) (hmem j).1)) hx

theorem mixed_trdeg {n : ℕ} (hn : 1 ≤ n) :
    Algebra.trdeg (base n) (IntermediateField.adjoin (base n) (layer (n+1))) = ℵ₀ := by
  have := countable_base n
  exact trdeg_of_le hp hlog hn _ le_rfl

end Strict.Motion
