import Power.Stable

/-!
# A field of Tate periods with algebraic adjacent entries

These entries vanish under every first-shift direction and their
entry fields are stable under the selected third-shift direction.
Hence the first and all subsequent commutators annihilate the field.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
namespace Polylog.Power

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def AlgebraicAdjacent (p : TMatrix ι) : Prop :=
  HGeometric p.toSys ∧ ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ qbar

def adjacentField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar
    {z | ∃ (m : FI) (p : TMatrix m), AlgebraicAdjacent p ∧ ∃ i j, z = p.P i j}

theorem adjacent_le_iff {K : IntermediateField qbar ℂ} :
    adjacentField ≤ K ↔ ∀ {m : Type} [DecidableEq m] [Fintype m] (p : TMatrix m),
      AlgebraicAdjacent p → matrixField qbar p.P ≤ K := by
  rw [adjacentField,IntermediateField.adjoin_le_iff]
  constructor
  · intro h m _ _ p hp
    exact matrixField_le_iff.mpr fun i j => h ⟨.of m,p,hp,i,j,rfl⟩
  · rintro h z ⟨m,p,hp,i,j,rfl⟩
    exact matrixField_le_iff.mp (h p hp) i j

theorem adjacent_mzv [FreeLine] (hp : PathConjugates) (hr : Hoffman.Realization) :
    mzvField ≤ adjacentField := by
  refine Paths.mzvField_le hr _ fun n =>
    adjacent_le_iff.mp le_rfl _ ⟨(Paths.liMatrix_match hp 1 n).fst,?_⟩
  intro i j hij
  obtain ⟨r,he⟩ := liMatrix_adjacent n i j hij
  rw [← he]
  exact qbar.algebraMap_mem r

theorem adjacent_root [FreeLine] (hp : PathConjugates) {x : ℂˣ}
    (hx : IsOfFinOrder x) (n : ℕ) : series (n+2) (x:ℂ) ∈ adjacentField := by
  have hc := closed_of_torsion hx
  have hg := (Paths.pathLi_match hp (σ:=1) (ξ:=x) (η:=x) rfl hc.1 hx (n+1)).fst
  let p := TMatrix.step (n+1) (pathLi (n+1) x)
  have he : AlgebraicAdjacent p := by
    refine ⟨hg,?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p,TMatrix.step_deg] at hij <;> omega
  rw [series_eq_path hc.2 (by omega),show n+2-1=n+1 by omega]
  exact matrixField_le_iff.mp (adjacent_le_iff.mp le_rfl p he) 0 1

structure Lower (f : Direction) (A : CDer) : Prop where
  tau : A tatePeriod = 0
  log : ∀ {x}, Closed x → A (leftLog x) = (f.val (leftLog x):ℂ)
  lower : ∀ {x}, Closed x → ∀ j : ℕ,
    A (pathLi (j+1) x) = (f.val (leftLog x):ℂ) * pathLi j x
  fix : adjacentField ≤ A.constField

theorem choose_lower [FreeLine] [GeometricGeneric]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0}) (f : Direction) :
    ∃ A : CDer, Lower f A := by
  obtain ⟨D,hd,hd'⟩ := direction_derivative hlog f
  obtain ⟨A,ha⟩ := choose_part 1 D
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  refine ⟨A,ha.tau (h1.geometric hp 1),?_,?_,adjacent_le_iff.mpr ?_⟩
  · intro x hx
    exact (ha.logarithm hd (hx.geometric hp)).trans (hd' _ hx.log_mem)
  · intro x hx j
    rw [ha.lower hd (hx.geometric hp),hd' (Complex.log (x:ℂ)) hx.log_mem]
    rfl
  · intro m _ _ p h
    exact first_kills p h.1 h.2 ha hd

theorem Lower.fix_bracket {f : Direction} {A B : CDer} (ha : Lower f A)
    (hb : Third B) (m : ℕ) : adjacentField ≤ (raise A B (m+1)).constField := by
  have h0 : adjacentField ≤ (raise A B 1).constField := by
    rw [adjacent_le_iff]
    intro κ _ _ p hp
    have hh : matrixField qbar p.P ≤ A.constField := adjacent_le_iff.mp ha.fix _ hp
    apply matrixField_le_iff.mpr
    intro i j
    apply CDer.mem_constField.mpr
    rw [raise,raise,Derivation.commutator_apply,CDer.mem_constField.mp
      (matrixField_le_iff.mp hh i j), map_zero,
      CDer.mem_constField.mp (hb.stable p hp.1 _ hh i j),sub_zero]
  induction m with
  | zero => exact h0
  | succ m ih =>
    intro z hz
    apply CDer.mem_constField.mpr
    rw [raise,Derivation.commutator_apply,CDer.mem_constField.mp (ha.fix hz),
      CDer.mem_constField.mp (ih hz),map_zero,map_zero,sub_zero]

end Polylog.Power
