import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric

/-!
# Coefficients of the Galois-conjugate degree cocharacter

The top coefficient of a row is the corresponding Galois-conjugate
row, up to one common nonzero Tate factor. The constant coefficient
at the unit column can instead be used for single-valued expressions.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix

noncomputable section
namespace Polylog

variable {n : Type} [DecidableEq n] [Fintype n] (p : TMatrix n) (σ : GalC)

/-- Point of the comparison torsor obtained by a conjugated scaling. -/
def move (t : ℂˣ) : GL n ℂ :=
  p.P * twist σ (p.P⁻¹) * gradeUnit p.deg t * twist σ p.P

lemma twist_grade (t : ℂˣ) : twist σ (gradeUnit p.deg t) = gradeUnit p.deg (twist σ t) := by
  apply Units.ext
  ext i j
  change σ ((gradeUnit p.deg t).val i j) = _
  rw [gradeUnit_val,gradeUnit_val, diagonal_apply,diagonal_apply,apply_ite σ,map_zero,
    Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,map_zpow₀]
  rfl

theorem move_mem (t : ℂˣ) : move p σ t ∈ p.toSys.torsor := by
  have h := p.toSys.definedOver_group σ (.rat σ)
    (p.toSys.T_mem_group ((twist σ.symm t)⁻¹,1))
  rw [TMatrix.toSys_T, mul_one, inv_inv, twist_mul, twist_mul, twist_grade, twist_twist_symm] at h
  have e := (p.toSys.P_mul_mem_torsor _).mpr h
  rw [TMatrix.toSys_P, ← mul_assoc, ← mul_assoc] at e
  exact e

theorem move_closure [GeometricGeneric] (hp : HGeometric p.toSys) (t : ℂˣ) :
    move p σ t ∈ zClosureOver qbar {p.P} :=
  (geometric_generic.generic hp).ge (move_mem p σ t)

theorem move_expansion (t : ℂˣ) (i j : n) :
    move p σ t i j = ∑ l, (t:ℂ) ^ (p.deg l) *
      ((p.P.val * (p.P⁻¹).val.map σ) i l * σ (p.P l j)) := by
  have h (A : GL n ℂ) : (twist σ A).val=A.val.map σ := rfl
  rw [move,Units.val_mul,Units.val_mul,Units.val_mul,gradeUnit_val,
    h,h,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_diagonal,Units.val_zpow_eq_zpow_val,Matrix.map_apply]
  ring

theorem move_coeff (i j : n) (r : ℤ) :
    wtCoeff r (fun t => move p σ t i j) =
      ∑ l, if p.deg l = r then (p.P.val * (p.P⁻¹).val.map σ) i l * σ (p.P l j) else 0 := by
  have h : (fun t => move p σ t i j) = ∑ l, fun t : ℂˣ => (t:ℂ) ^ (p.deg l) *
      ((p.P.val * (p.P⁻¹).val.map σ) i l * σ (p.P l j)) := by
    funext t
    rw [move_expansion, Finset.sum_apply]
  rw [h,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => wtCoeff_monomial ..)

theorem move_const (i j : n) (hj : p.deg j=0) (hj' : ∀ l, p.deg l=0 → l=j) :
    wtCoeff 0 (fun t => move p σ t i j) = (p.P.val * (p.P⁻¹).val.map σ) i j := by
  rw [move_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ite_eq_left hj, p.triangular j j le_rfl, ite_eq_left rfl, hj,
      zpow_zero,map_one,mul_one]
  · intro l _ h
    rw [ite_eq_right (fun e => h (hj' l e))]

theorem move_top (i j : n) :
    wtCoeff (p.deg i) (fun t => move p σ t i j) =
       (tatePeriod * σ (tatePeriod⁻¹)) ^ p.deg i * σ (p.P i j) := by
  have h := p.triangular.mul (p.triangular_inv.map σ.toRingHom)
  rw [move_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
    have e : (p.P.val * (p.P⁻¹).val.map σ) i i =
        (tatePeriod * σ (tatePeriod⁻¹)) ^ p.deg i :=
      (h i i le_rfl).trans (ite_eq_left rfl)
    rw [e]
  · intro l _ ne
    split
    · rename_i e
      have he : (p.P.val * (p.P⁻¹).val.map σ) i l = 0 :=
        (h i l e.ge).trans (ite_eq_right (Ne.symm ne))
      rw [he,zero_mul]
    · rfl

theorem move_above (i j : n) {r : ℤ} (hr : p.deg i < r) :
    wtCoeff r (fun t => move p σ t i j) = 0 := by
  have h := p.triangular.mul (p.triangular_inv.map σ.toRingHom)
  rw [move_coeff]
  refine Finset.sum_eq_zero fun l _ => ?_
  split
  · rename_i e
    have hlt := hr.trans_eq e.symm
    have he : (p.P.val * (p.P⁻¹).val.map σ) i l = 0 :=
      (h i l hlt.le).trans (ite_eq_right (ne_of_apply_ne _ hlt.ne))
    rw [he,zero_mul]
  · rfl

end Polylog
