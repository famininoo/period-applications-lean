import Power.Normalize

/-!
# A pure third shift preserving each geometric Tate entry field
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

variable {D H F B : CDer} {ι : Type} [DecidableEq ι] [Fintype ι]

theorem RationalVelocity.stable_third (hD : RationalVelocity D)
    (hn : Normalized D H) (hF : WeightVelocity HGeometric (-2*(1+2:ℤ)) H F)
    (hB : Part 3 F B) (p : TMatrix ι) (hp : HGeometric p.toSys)
    (K : IntermediateField qbar ℂ) (hk : matrixField qbar p.P ≤ K) (i j : ι) :
    B (p.P i j) ∈ K := by
  have hu : matrixField qbar p.P⁻¹ ≤ K := by rw [matrixField_inv];exact hk
  change p.toSys.P.val.map B i j ∈ K
  rw [← RSys.velocityR_mul_P,projection_agrees (m:=1) hF hB p hp,Matrix.mul_apply]
  apply K.sum_mem
  intro a _
  apply K.mul_mem _ (matrixField_le_iff.mp hk a j)
  rw [TMatrix.velocity_part (hF hp)]
  split
  · rw [hn.third p hp _ _ (by omega),RSys.velocityR_eq,Matrix.mul_apply]
    apply K.sum_mem
    intro b _
    exact K.mul_mem (hD.entry_mem hp _ hk i b) (matrixField_le_iff.mp hu b a)
  · exact K.zero_mem

structure Third (B : CDer) : Prop where
  tau : B tatePeriod = 0
  log : ∀ {y : ℂˣ}, Closed y → B (leftLog y) = 0
  off : ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, j ≠ 2 → B (pathLi j y) = 0
  stable : ∀ {κ : Type} [DecidableEq κ] [Fintype κ] (p : TMatrix κ),
    HGeometric p.toSys → ∀ K : IntermediateField qbar ℂ,
      matrixField qbar p.P ≤ K → ∀ i j, B (p.P i j) ∈ K
  short : shortField HGeometric ≤ B.constField
  pure : ∃ F : CDer, Part 3 F B

theorem choose_third [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    {x : ℂˣ} (hx : Positive x) :
    ∃ B : CDer, Third B ∧ B (pathLi 2 x) ≠ 0 := by
  obtain ⟨D,hD,hne⟩ := hx.cubic_motion hp
  obtain ⟨H,hn⟩ := normalize hp D
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*(1+2:ℤ)) H
  obtain ⟨B,hB⟩ := choose_part 3 F
  have formula {y : ℂˣ} (hy : Closed y) (j : ℕ) : B (pathLi j y) =
      if j=2 then H (pathLi j y) else 0 := by
    rw [projection_value (m:=1) hF hB j (hy.geometric hp _),
      project_path (m:=1) hn.tau (hn.log hy) hF j (hy.geometric hp _)]
  have hc := hx.point.closed
  refine ⟨B,⟨hB.tau (hc.geometric hp 1),high_log_zero hp hB,?_,
    hD.stable_third hn hF hB,projection_short hB (hF.short_le (by norm_num)),⟨F,hB⟩⟩,?_⟩
  · intro y hy j hj
    rw [formula hy j,ite_eq_right hj]
  · rw [formula hc 2,ite_eq_left rfl,hn.read (hc.geometric hp 3) hc]
    exact hne

end Polylog.Power
