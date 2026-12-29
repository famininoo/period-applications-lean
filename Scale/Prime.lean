import Scale.Action
import Poly.PrimeDerivCore
import Poly.Standard
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity

/-! # Prescribing the Kummer entries of a rational Betti velocity -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix

namespace PeriodScaling

theorem reading (a : Nat.Primes → qbar) :
    ∃ f : ℂ →ₗ[ℚ] ℂ, f (-2) = 1 ∧ (∀ z, f z ∈ qbar) ∧
      ∀ p, f (-2 * primeLog p / tatePeriod) = a p := by
  obtain ⟨L,hL⟩ := Fields.exists_linearMap linearIndependent_tatePeriod_primeLog
    (fun i => i.elim (1:qbar) a)
  let g := (LinearMap.mulLeft ℚ (tatePeriod / (-2)))
  let u := (qbar.val.toLinearMap).comp (L.comp g)
  have hv (x : ℂ) : u x = (L (tatePeriod / (-2) * x) : ℂ) := rfl
  refine ⟨u,?_,fun z => (L (g z)).property,?_⟩
  · rw [hv,div_mul_cancel₀ _ (by norm_num : (-2:ℂ) ≠ 0)]
    exact congrArg (fun z : qbar => (z:ℂ)) (hL none)
  intro p
  have ht := tatePeriod_ne_zero
  rw [hv,show tatePeriod/(-2) * (-2 * primeLog p / tatePeriod) = primeLog p by field_simp]
  exact congrArg (fun z : qbar => (z:ℂ)) (hL (some p))

lemma matrix_entries (x : ℂˣ) :
    (standard x 1).P.val = !![1,0; pathLi 0 x,tatePeriod] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [standard_P,entry]

lemma infinitesimal (x : ℂˣ) :
    (standard x 1).toSys.wtInf id = !![0,0; -2 * pathLi 0 x / tatePeriod,-2] := by
  rw [TMatrix.wtInf_eq,mul_assoc]
  have ht := tatePeriod_ne_zero
  let w : Matrix (Fin 2) (Fin 2) ℂ := !![0,0; -2 * pathLi 0 x / tatePeriod,-2]
  have h : (diagonal (fun i => ((-2 * (standard x 1).deg i : ℤ):ℂ))) *
      (standard x 1).P.val = (standard x 1).P.val * w := by
    rw [matrix_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [w,Matrix.diagonal_mul,Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply]
    all_goals first | ring1 | field_simp
  rw [h,← mul_assoc,Units.inv_mul,one_mul]

lemma read (x : ℂˣ) (D : CDer) (f : ℂ →ₗ[ℚ] ℂ) (hf : f (-2) = 1)
    (h : (standard x 1).toSys.velocity D = ((standard x 1).toSys.wtInf id).map f) :
    D tatePeriod = tatePeriod ∧ D (pathLi 0 x) = tatePeriod * f (-2*pathLi 0 x / tatePeriod) := by
  have he := (standard x 1).toSys.P_mul_velocity D
  rw [h,infinitesimal,TMatrix.toSys_P,matrix_entries] at he
  have row (i : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 i) he
  constructor
  · simpa [Matrix.mul_apply,Fin.sum_univ_two,hf] using (row 1).symm
  · simpa [Matrix.mul_apply,Fin.sum_univ_two] using (row 0).symm

end PeriodScaling
