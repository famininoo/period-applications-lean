import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import PeriodInputs

/-!
# Rational simultaneous Betti velocity, normalized on π

The inverse matrix identity is adapted from OpenAI,
MixedTate.Modular.Velocity, openai/math 0364b3e06d1c, Apache 2.0.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
namespace ChowlaMilnor.Automorphisms

open Matrix
local instance : GeometricGeneric := PeriodInputs.generic
local instance : ArchTateTheory := ArchTateTheory.assembled

def RationalVelocity (D : CDer) : Prop :=
  ∀ {I : Type} [DecidableEq I] [Fintype I] {X : HSys I}, HGeometric X →
    ∀ i j, X.velocity D i j ∈ qbar

lemma projection :
    ∃ φ : ℂ →ₗ[ℚ] ℂ, φ (-2) = 1 ∧ ∀ x, φ x ∈ qbar := by
  have hl : LinearIndependent ℚ (fun _ : Unit => (-2:ℂ)) :=
    linearIndependent_unique_iff.mpr (by norm_num)
  obtain ⟨L,hL⟩ := Fields.exists_linearMap hl (fun _ => (1:ℚ))
  let φ := (Algebra.linearMap ℚ ℂ).comp L
  refine ⟨φ,?_,fun x => qbar.algebraMap_mem (L x)⟩
  change algebraMap ℚ ℂ (L (-2)) = 1
  rw [hL (),map_one]

theorem rational_velocity : ∃ D : CDer, D (Real.pi:ℂ) = Real.pi ∧ RationalVelocity D := by
  obtain ⟨φ,hφ,hq⟩ := projection
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight φ
  refine ⟨D,?_,?_⟩
  · let p := TMatrix.tate 1
    have hp : HGeometric p.toSys := by
      unfold p
      rw [TMatrix.tate_one_toSys]
      exact geometric_hTate
    have hw : p.toSys.wtInf id () () = -2 := by
      rw [TMatrix.wtInf_eq, Matrix.mul_apply,Fintype.sum_unique,Matrix.mul_diagonal,
        p.triangular_inv _ _ le_rfl,ite_eq_left rfl]
      simp [p]
      field_simp
    have he : p.toSys.velocity D () () = 1 := by
      rw [hD hp,Matrix.map_apply,hw,hφ]
    have hτ : D tatePeriod = tatePeriod := by
      have e := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) (p.toSys.P_mul_velocity D)
      have h1 : p.P.val () () = tatePeriod := by rw [TMatrix.tate_P_apply,zpow_one]
      simp only [TMatrix.toSys_P, Matrix.mul_apply,Fintype.sum_unique,h1,he,mul_one,
        Matrix.map_apply] at e
      exact e.symm
    have hz : D Complex.I = 0 := CDer.eq_zero_qbar _ (Complex.isIntegral_I ℚ)
    rw [tatePeriod,D.leibniz,hz,smul_zero,zero_add,D.leibniz,
      show D 2 = 0 from CDer.eq_zero_qbar _ (by simp),smul_zero,add_zero,smul_eq_mul,smul_eq_mul] at hτ
    apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 from
      mul_ne_zero (by norm_num) Complex.I_ne_zero)
    linear_combination hτ
  · intro I inst it X hx i j
    rw [hD hx,Matrix.map_apply]
    exact hq _

lemma neg_velocity_mul_inv {I : Type} [DecidableEq I] [Fintype I]
    (V : HSys I) (D : CDer) :
    -V.velocity D * (V.P⁻¹).val = (V.P⁻¹).val.map D := by
  have leib (A B : Matrix I I ℂ) :
      (A * B).map D = A * B.map D + A.map D * B := by
    ext i j
    simp only [map_apply, Matrix.add_apply, mul_apply, map_sum, D.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, mul_comm (B _ _) (D _)]
  have h := leib (V.P⁻¹).val V.P.val
  have hz : (1 : Matrix I I ℂ).map D = 0 := by
    ext i j
    rw [map_apply, Matrix.one_apply]
    split <;> simp
  rw [Units.inv_mul, hz, ← RSys.velocity_eq] at h
  rw [neg_eq_of_add_eq_zero_right h.symm, mul_assoc, Units.mul_inv, mul_one]

end ChowlaMilnor.Automorphisms
