import Power.Dimension

/-!
# Rational coordinates for a nonzero geometric velocity

Apply the entrywise rational action on Betti velocities. A nonzero
de Rham coordinate stays nonzero for some rational-valued choice.
On every individual period matrix this choice stabilizes its entry field.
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

abbrev Dual := ℂ →ₗ[ℚ] ℚ

private def readings : ℂ →ₗ[ℚ] (Dual → ℂ) where
  toFun z := fun f => (f z:ℂ)
  map_add' z w := by ext f; simp
  map_smul' a z := by
    funext f
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul]
    simp [Rat.smul_def]

theorem reconstruct :
    ∃ L : (Dual → ℂ) →ₗ[ℂ] ℂ, ∀ z : ℂ, L (fun f => (f z:ℂ)) = z := by
  let b := Module.Free.chooseBasis ℚ ℂ
  let y := fun i (f : Dual) => f (b i)
  have hi : LinearIndependent ℚ y := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h := congrFun hc (b.coord i)
    simpa [y,Finset.sum_apply,Module.Basis.coord_apply,Finsupp.single_apply,hi] using h
  obtain ⟨L,hL⟩ := Fields.exists_linearMap (independent_cast y hi) b
  have he : (L.restrictScalars ℚ).comp readings = LinearMap.id := b.ext hL
  exact ⟨L,fun z => LinearMap.congr_fun he z⟩

def RationalVelocity (E : CDer) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {X : HSys ι}, HGeometric X →
    ∀ i j, X.velocity E i j ∈ qbar

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : HSys ι}

theorem rational_entry [GeometricGeneric] (hx : HGeometric X) (D : CDer)
    (i j : ι) (hn : X.velocityR D i j ≠ 0) :
    ∃ E : CDer, RationalVelocity E ∧ X.velocityR E i j ≠ 0 := by
  classical
  obtain ⟨L,hL⟩ := reconstruct
  choose e he using fun f : Dual =>
    geometric_generic.toIsGeneric.velocity_map ((Algebra.linearMap ℚ ℂ).comp f) D
  have hr (f : Dual) : RationalVelocity (e f) := by
    intro κ _ _ Y hy a b
    rw [he f hy, Matrix.map_apply]
    exact qbar.algebraMap_mem _
  have heq : X.velocity (CDer.combine L e) = X.velocity D := by
    ext a b
    rw [RSys.velocity_combine]
    simp_rw [fun f => he f hx,Matrix.map_apply]
    exact hL _
  have hde := congrArg (X.dR X) heq
  rw [RSys.dR_velocity,RSys.dR_velocity] at hde
  by_contra! h
  apply hn
  rw [← hde,RSys.velocityR_combine]
  simp_rw [fun f => h (e f) (hr f)]
  exact map_zero _

theorem RationalVelocity.entry_mem {E : CDer} (he : RationalVelocity E)
    (hx : HGeometric X) (K : IntermediateField qbar ℂ)
    (hk : matrixField qbar X.P ≤ K) (i j : ι) : E (X.P i j) ∈ K := by
  change X.P.val.map E i j ∈ K
  rw [← RSys.P_mul_velocity,Matrix.mul_apply]
  apply K.sum_mem
  intro a _
  exact K.mul_mem (matrixField_le_iff.mp hk i a) (K.algebraMap_mem ⟨_,he hx a j⟩)

end Polylog.Power
