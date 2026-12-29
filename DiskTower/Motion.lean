import Power.Tower
import Dilog.Axis

/-!
# Raising an arbitrary nonzero polylogarithmic velocity

We use m to index weight m + 2. Rational readings keep the entry field of
each geometric Tate matrix stable. After one bracket with the first shift,
all matrices with algebraic normalized adjacent entries are fixed.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower

open Matrix

variable {D H B A : CDer} {m : ℕ} {x : ℂˣ} {f : Direction}

/-- A motion of the extreme entry at weight m+2. -/
def Active (x : ℂˣ) (m : ℕ) : Prop :=
  ∃ D : CDer, (standard x (m+2)).toSys.velocityR D (Fin.last (m+2)) 0 ≠ 0

structure Pure (m : ℕ) (B : CDer) : Prop where
  tau : B tatePeriod = 0
  log : ∀ {y : ℂˣ}, Closed y → B (leftLog y) = 0
  off : ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, j ≠ m+1 → B (pathLi j y) = 0
  stable : ∀ {κ : Type} [DecidableEq κ] [Fintype κ] (p : TMatrix κ),
    HGeometric p.toSys → ∀ K : IntermediateField qbar ℂ,
      matrixField qbar p.P ≤ K → ∀ i j, B (p.P i j) ∈ K

section
variable [FreeLine] [GeometricGeneric] (hp : PathConjugates)

include hp in
theorem normalize_high (D : CDer) :
    ∃ H : CDer, H tatePeriod = 0 ∧ (∀ {x}, Closed x → H (leftLog x) = 0) ∧
    ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (p : TMatrix ι),
      HGeometric p.toSys → ∀ i j, 2 ≤ p.deg i - p.deg j →
        p.toSys.velocityR H i j = p.toSys.velocityR D i j := by
  obtain ⟨D₀,h₀⟩ := choose_part 0 D
  obtain ⟨D₁,h₁⟩ := choose_part 1 (D-D₀)
  have ht : (D-D₀) tatePeriod = 0 := by rw [Derivation.sub_apply,zero_tau hp h₀,sub_self]
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  refine ⟨D-D₀-D₁,?_,?_,?_⟩
  · rw [Derivation.sub_apply,ht,h₁.tau (h1.geometric hp 1),sub_self]
  · intro x hx
    rw [Derivation.sub_apply,leftLog,h₁.logarithm ht (hx.geometric hp),sub_self]
  · intro ι _ _ p hg i j hj
    rw [map_sub,map_sub,Matrix.sub_apply,Matrix.sub_apply,h₀.entry hg,h₁.entry hg,
      ite_eq_right (by omega : p.deg i-p.deg j ≠ (0:ℕ)),ite_eq_right (by omega),
      sub_zero,sub_zero]

include hp in
theorem seed (hx : Closed x) (h : Active x m) :
    ∃ B : CDer, Pure m B ∧ B (pathLi (m+1) x) ≠ 0 := by
  obtain ⟨E,he⟩ := h
  have hg := hx.geometric hp (m+2)
  obtain ⟨D,hd,hne⟩ := rational_entry hg E _ _ he
  obtain ⟨H,ht,hl,hh⟩ := normalize_high hp D
  obtain ⟨B,hb⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*(m+2:ℤ)) H
  have bt : B tatePeriod = 0 := Dilog.shift_tau hb (hx.geometric hp 2) (by omega)
  refine ⟨B,⟨bt,?_,?_,?_⟩,?_⟩
  · intro y hy
    rw [← (Dilog.read_values y B bt).2.1,Dilog.shift hb (hy.geometric hp 2),
      ite_eq_right (by simp; omega)]
  · intro y hy j hj
    rw [project_path ht (hl hy) hb j (hy.geometric hp _),ite_eq_right hj]
  · intro κ _ _ p hgeo K hk i j
    have hu : matrixField qbar p.P⁻¹ ≤ K := by rw [matrixField_inv]; exact hk
    change p.toSys.P.val.map B i j ∈ K
    rw [← RSys.velocityR_mul_P,Matrix.mul_apply]
    apply K.sum_mem
    intro a _
    apply K.mul_mem _ (matrixField_le_iff.mp hk a j)
    rw [TMatrix.velocity_part (hb hgeo)]
    split
    · rw [hh p hgeo _ _ (by omega),RSys.velocityR_eq,Matrix.mul_apply]
      apply K.sum_mem
      intro b _
      exact K.mul_mem (hd.entry_mem hgeo _ hk i b) (matrixField_le_iff.mp hu b a)
    · exact K.zero_mem
  · rw [project_path ht (hl hx) hb (m+1) hg,ite_eq_left rfl]
    rw [← hh _ hg _ _ (by simp),velocity_column ht (hl hx),
      ite_eq_left rfl,standard_zero] at hne
    simpa using hne

end

theorem Pure.higher (hb : Pure m B) (ha : Lower f A) (hx : Closed x)
    (k j : ℕ) (hj : k+m+1 < j) : raise A B k (pathLi j x) = 0 := by
  induction k generalizing j with
  | zero => exact hb.off hx j (by omega)
  | succ k ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [raise,Derivation.commutator_apply,ha.lower hx,
      constant_mul _ (SubfieldClass.ratCast_mem qbar _),ih l (by omega),
      ih (l+1) (by omega),map_zero,mul_zero,sub_zero]

theorem Pure.raised (hb : Pure m B) (ha : Lower f A) (hx : Closed x) (k : ℕ) :
    raise A B k (pathLi (k+m+1) x) =
      (f.val (leftLog x):ℂ)^k * B (pathLi (m+1) x) := by
  induction k with
  | zero => simp [raise]
  | succ k ih =>
    rw [show k+1+m+1=k+m+1+1 by omega,raise,Derivation.commutator_apply,
      ha.lower hx,constant_mul _ (SubfieldClass.ratCast_mem qbar _),
      hb.higher ha hx k (k+m+1+1) (by omega),map_zero,sub_zero,ih,pow_succ',mul_assoc]

theorem Pure.log_zero (hb : Pure m B) (ha : Lower f A) (hx : Closed x) (k : ℕ) :
    raise A B (k+1) (leftLog x) = 0 := by
  apply raise_constants
  · rw [ha.log hx]
    exact SubfieldClass.ratCast_mem qbar _
  · rw [hb.log hx]
    exact qbar.zero_mem

theorem Pure.adjacent (hb : Pure m B) (ha : Lower f A) (k : ℕ) :
    adjacentField ≤ (raise A B (k+1)).constField := by
  induction k with
  | zero =>
    rw [adjacent_le_iff]
    intro κ _ _ p hg
    have hh : matrixField qbar p.P ≤ A.constField := adjacent_le_iff.mp ha.fix _ hg
    apply matrixField_le_iff.mpr
    intro i j
    apply CDer.mem_constField.mpr
    rw [raise,raise,Derivation.commutator_apply,CDer.mem_constField.mp
      (matrixField_le_iff.mp hh i j),map_zero,
      CDer.mem_constField.mp (hb.stable p hg.1 _ hh i j),sub_zero]
  | succ k ih =>
    intro z hz
    apply CDer.mem_constField.mpr
    rw [raise,Derivation.commutator_apply,CDer.mem_constField.mp (ha.fix hz),
      CDer.mem_constField.mp (ih hz),map_zero,map_zero,sub_zero]

end Tower
end Polylog.Power
