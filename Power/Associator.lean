import Power.Iterated
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths

/-!
# The degree-one directions annihilate all multiple zeta values

A Tate matrix has zero first subdiagonal velocity if the normalized
entries there are algebraic and the derivation kills the Tate period.
For the associator this follows from rationality of adjacent entries.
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

open Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {A D H F : CDer}

theorem adjacent_zero (p : TMatrix ι) (ht : D tatePeriod = 0)
    (hadj : ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ qbar)
    {i j : ι} (h : p.deg i - p.deg j = 1) :
    p.toSys.velocityR D i j = 0 := by
  rw [RSys.velocityR_eq,TMatrix.toSys_P,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h1 : p.deg a < p.deg j
  · have hn : a ≠ j := fun e => (ne_of_lt h1) (congrArg p.deg e)
    rw [p.triangular_inv a j h1.le,ite_eq_right hn,mul_zero]
  have hx : D (p.P i a) = 0 := by
    apply CDer.mem_constField.mp
    by_cases h2 : p.deg i ≤ p.deg a
    · rw [p.triangular i a h2]
      split
      · exact zpow_mem (show tatePeriod ∈ D.constField from ht) _
      · exact D.constField.zero_mem
    have hu := D.eq_zero_qbar (hadj i a (by omega))
    have he : p.P i a = p.unip i a * tatePeriod ^ p.deg i := by
      rw [p.unip_apply,div_mul_cancel₀ _ (zpow_ne_zero _ tatePeriod_ne_zero)]
    rw [he]
    exact D.constField.mul_mem hu (zpow_mem (show tatePeriod ∈ D.constField from ht) _)
  rw [Matrix.map_apply,hx,zero_mul]

theorem first_kills (p : TMatrix ι) (hp : HGeometric p.toSys)
    (hadj : ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ qbar)
    (h : Part 1 D A) (ht : D tatePeriod = 0) :
    matrixField qbar p.P ≤ A.constField := by
  rw [← TMatrix.toSys_P, ← RSys.velocityR_zero_iff]
  ext i j
  rw [h.entry hp,Matrix.zero_apply]
  split
  · exact adjacent_zero p ht hadj (by omega)
  · rfl

theorem preserve_zero (p : TMatrix ι) (hp : HGeometric p.toSys)
    {w : ℤ} (h : WeightVelocity HGeometric w H F)
    (hz : matrixField qbar p.P ≤ H.constField) :
    matrixField qbar p.P ≤ F.constField := by
  rw [← TMatrix.toSys_P, ← RSys.velocityR_zero_iff] at hz ⊢
  ext i j
  rw [TMatrix.velocity_part (h hp), hz, Matrix.zero_apply, ite_self]

theorem nest_kills (p : TMatrix ι) {A B C : CDer} (m : ℕ)
    (ha : matrixField qbar p.P ≤ A.constField)
    (hb : matrixField qbar p.P ≤ B.constField)
    (hc : matrixField qbar p.P ≤ C.constField) :
    matrixField qbar p.P ≤ (nest A B C m).constField :=
  fun _ hz => nest_zero (ha hz) (hb hz) (hc hz) m

theorem first_associator [FreeLine] (hp : PathConjugates)
    (h : Part 1 D A) (ht : D tatePeriod = 0) (n : ℕ) :
    matrixField qbar (liMatrix 1 n).P ≤ A.constField := by
  apply first_kills _ (Paths.liMatrix_match hp 1 n).fst _ h ht
  intro i j hij
  obtain ⟨r,hr⟩ := liMatrix_adjacent n i j hij
  rw [← hr]
  exact qbar.algebraMap_mem r

end Polylog.Power
