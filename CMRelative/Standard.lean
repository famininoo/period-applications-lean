import CMRelative.Points
import Poly.Quotient

/-!
# Affine motion of a standard polylogarithm comparison matrix

When the automorphism fixes the Tate period and the argument logarithm,
all columns except column zero are fixed. Multiplication by the conjugate
inverse therefore changes only column zero in the identity matrix.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ.Degree
open Polylog Matrix
namespace ChowlaMilnor.Transport

variable {σ : GalC} {ξ : ℂˣ} {k : ℕ}

lemma fixed_column (hτ : σ tatePeriod = tatePeriod)
    (hl : k = 1 ∨ σ (Complex.log (ξ:ℂ)) = Complex.log (ξ:ℂ))
    (i j : Fin (k+1)) (hj : j ≠ 0) :
    ((standard ξ k).P.val * ((standard ξ k).P⁻¹).val.map σ) i j =
      if i=j then 1 else 0 := by
  let p := standard ξ k
  have he (a : Fin (k+1)) :
      p.P.val i a * σ ((p.P⁻¹).val a j) = σ (p.P.val i a * (p.P⁻¹).val a j) := by
    rw [map_mul]
    by_cases ha : a=0
    · subst a
      have h : p.deg 0 ≤ p.deg j := by simp [p]
      rw [p.triangular_inv _ _ h,ite_eq_right (Ne.symm hj),map_zero,mul_zero,mul_zero]
    have hz : σ (p.P.val i a) = p.P.val i a := by
      unfold p
      rw [standard_pos ξ k i a (fun e => ha (Fin.ext e))]
      split
      · rename_i hd
        rcases hl with he|he
        · have hn : a.val ≠ 0 := fun e => ha (Fin.ext e)
          simp [show i.val - a.val = 0 by omega,hτ]
        · simp [hτ,he]
      · rw [map_zero]
    rw [hz]
  change (p.P.val * (p.P⁻¹).val.map σ) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply,he,← map_sum,← Matrix.mul_apply,Units.mul_inv,
    Matrix.one_apply,apply_ite σ,map_one,map_zero]

lemma column_value (hτ : σ tatePeriod = tatePeriod)
    (hl : k = 1 ∨ σ (Complex.log (ξ:ℂ)) = Complex.log (ξ:ℂ))
    (u : ℂˣ) (hk : 1 ≤ k) :
    ((standard ξ k).P * (nu (standard ξ k).toSys σ u)⁻¹).val (Fin.last k) 0 =
      pathLi (k-1) ξ + ((u:ℂ)^k-1) * σ (pathLi (k-1) ξ) := by
  let p := standard ξ k
  let i := Fin.last k
  have hi : i ≠ 0 := by simp [i,show k ≠ 0 by omega]
  let b := (p.P.val * (p.P⁻¹).val.map σ) i 0
  have action (v : ℂˣ) :
      (move p σ v).val i 0 = b + (v:ℂ)^k * σ (pathLi (k-1) ξ) := by
    rw [move_expansion,← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin (k+1))),
        Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)]
    · rw [fixed_column hτ hl i i hi,ite_eq_left rfl]
      simp only [b,p,i,ite_true,standard_deg,
        Fin.val_zero,Fin.val_last, Nat.cast_zero,zpow_zero,one_mul,standard_zero,
        ite_eq_right (by omega : k ≠ 0),map_one,mul_one,zpow_natCast]
    · intro j hj hne
      rw [fixed_column hτ hl _ _ (Finset.mem_erase.mp hj).1,
        ite_eq_right (Ne.symm hne),zero_mul,mul_zero]
  have hb := action 1
  have h1 : move p σ 1 = p.P := by
    rw [← transposed,nu]
    simp [TMatrix.toSys_T]
  rw [h1] at hb
  have he : p.P.val i 0 = pathLi (k-1) ξ := by
    rw [standard_zero,ite_eq_right (by simp [i,show k ≠ 0 by omega])]
    rfl
  rw [he,Units.val_one,one_pow,one_mul] at hb
  rw [transposed,action u,show b = pathLi (k-1) ξ - σ (pathLi (k-1) ξ) from
    eq_sub_of_add_eq hb.symm]
  ring

theorem series_shift {t : ℂ} (hτ : σ tatePeriod = tatePeriod)
    (hl : σ (Complex.log (ξ:ℂ)) = Complex.log (ξ:ℂ))
    (hq : (ξ:ℂ) ∈ qbar) (hx : ‖(ξ:ℂ)‖ ≤ 1) (hk : 2 ≤ k) :
    Shift σ t k (series k (ξ:ℂ)) := by
  let : FreeLine := FreeLine.assembled
  rw [series_eq_path hx hk]
  let z := pathLi (k-1) ξ
  let F : Polynomial ℂ := .C z + (Polynomial.X^k-1) * Polynomial.C (σ z)
  refine ⟨.of _,(standard ξ k).toSys,standard_geometric PeriodInputs.paths hq hx k,
    Strict.Orbit.get (Fin.last k) 0,?_,F,?_,?_⟩
  · rw [Strict.Orbit.read_get,TMatrix.toSys_P,inv_one,mul_one,standard_zero,
      Fin.val_last,ite_eq_right (by omega)]
  · intro u
    rw [Strict.Orbit.read_get,TMatrix.toSys_P,column_value hτ (.inr hl) u (by omega)]
    simp [F,z]
  · simp [F,z]

end ChowlaMilnor.Transport
