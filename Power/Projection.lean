import Power.First

/-!
# A single weight projection is diagonal on all classical polylogarithms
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
variable {H F : CDer} {x : ℂˣ} {m : ℕ}

theorem velocity_column (ht : H tatePeriod = 0) (hl : H (leftLog x) = 0)
    (i b : Fin (m+1)) : (standard x m).toSys.velocityR H i b =
      if (0:Fin (m+1)) = b then H ((standard x m).P i 0) else 0 := by
  let p := standard x m
  rw [RSys.velocityR_eq,TMatrix.toSys_P, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.map_apply,p.triangular_inv 0 b (by simp [p,standard_deg])]
    split
    · simp [p,standard_deg]
    · exact mul_zero _
  · intro a _ hne
    have hn : a.val ≠ 0 := fun he => hne (Fin.ext he)
    have hz : H (p.P i a) = 0 := by
      rw [show p.P.val i a = _ from standard_pos x m i a hn]
      split
      · apply CDer.mem_constField.mp
        apply H.constField.div_mem
        · exact H.constField.mul_mem (pow_mem (show tatePeriod ∈ H.constField from ht) _)
            (pow_mem (show Complex.log (x:ℂ) ∈ H.constField from hl) _)
        · exact H.constField.natCast_mem _
      · exact map_zero _
    rw [Matrix.map_apply,hz,zero_mul]
  · simp

theorem project_path (ht : H tatePeriod = 0) (hl : H (leftLog x) = 0)
    (hv : WeightVelocity HGeometric (-2*(m+2:ℤ)) H F)
    (j : ℕ) (hx : HGeometric (standard x (j+1)).toSys) :
    F (pathLi j x) = if j = m+1 then H (pathLi j x) else 0 := by
  let i := Fin.last (j+1)
  let p := standard x (j+1)
  have h := congrArg (fun M : Matrix (Fin (j+1+1)) (Fin (j+1+1)) ℂ => M i 0)
    (p.toSys.velocityR_mul_P F)
  simp only [TMatrix.toSys_P, Matrix.map_apply, Matrix.mul_apply] at h
  rw [Finset.sum_eq_single 0] at h
  · rw [TMatrix.velocity_part (hv hx),velocity_column ht hl,ite_eq_left rfl] at h
    have hdeg : -2 * (p.deg i - p.deg 0) = -2 * (m+2:ℤ) ↔ j = m+1 := by
      simp only [p,i,standard_deg, Fin.val_last,Fin.val_zero]
      omega
    simp only [hdeg,p,standard_zero,i,Fin.val_last,Fin.val_zero,Nat.succ_ne_zero,
      ite_true,ite_false,Nat.add_sub_cancel,mul_one] at h
    exact h.symm
  · intro b _ hn
    rw [TMatrix.velocity_part (hv hx),velocity_column ht hl,ite_eq_right (Ne.symm hn),
      ite_self,zero_mul]
  · simp

end Polylog.Power
