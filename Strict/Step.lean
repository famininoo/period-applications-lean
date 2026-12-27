import Strict.Motion

/-! # Differentiating the adjacent and extreme rows of a polylogarithm period matrix. -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion

variable {D E : CDer} {ξ : ℂˣ} {d m : ℕ}

lemma Part.run (h : Part d D E) (p : TMatrix (Fin (m+1))) (hp : HGeometric p.toSys)
    (hdeg : ∀ i, p.deg i = (i.val:ℤ))
    (i j b : Fin (m+1)) (hb : b.val + d = i.val) :
    E (p.P i j) = p.toSys.velocityR D i b * p.P b j := by
  have eq := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℂ => M i j)
    (p.toSys.velocityR_mul_P E)
  simp only [TMatrix.toSys_P, Matrix.map_apply, Matrix.mul_apply] at eq
  rw [← eq, Finset.sum_eq_single b, h.entry hp,hdeg,hdeg,ite_eq_left (by omega)]
  · intro a _ hne
    have ne : a.val ≠ b.val := fun e => hne (Fin.ext e)
    rw [h.entry hp,hdeg,hdeg,ite_eq_right (by omega),zero_mul]
  · simp

lemma Part.low_entry (h : Part d D E) (p : TMatrix (Fin (m+1))) (hp : HGeometric p.toSys)
    (hdeg : ∀ i, p.deg i = (i.val:ℤ))
    (i j : Fin (m+1)) (hi : i.val < d) : E (p.P i j) = 0 := by
  have eq := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℂ => M i j)
    (p.toSys.velocityR_mul_P E)
  simp only [TMatrix.toSys_P, Matrix.map_apply, Matrix.mul_apply] at eq
  rw [← eq]
  exact Finset.sum_eq_zero (fun a _ => by
    rw [h.entry hp,hdeg,hdeg,ite_eq_right (by omega),zero_mul])

lemma Part.tau (h : Part (d+1) D E)
    (hξ : HGeometric (standard ξ 1).toSys) : E tatePeriod = 0 := by
  have e : (standard ξ 1).P.val 1 1 = tatePeriod := by
    rw [standard_pos _ _ _ _ (by decide)]
    norm_num
  rw [← e]
  cases d with
  | zero =>
    rw [h.run _ hξ (standard_deg ξ 1) 1 1 0 rfl, standard_pos ξ 1 0 1 (by decide)]
    simp
  | succ d =>
    apply h.low_entry _ hξ (standard_deg ξ 1)
    simp

private lemma subdiagonal {m : ℕ} (D : CDer) (hD : D tatePeriod = 0)
    (i b : Fin (m+1)) (hi : b.val + 1 = i.val) (hb : b.val ≠ 0) (ξ : ℂˣ) :
    (standard ξ m).toSys.velocityR D i b = D (Complex.log (ξ:ℂ)) := by
  let P := standard ξ m
  rw [RSys.velocityR_eq, TMatrix.toSys_P, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.map_apply,standard_pos ξ m i b hb,
      ite_eq_left (by omega : b.val ≤ i.val),
      show i.val-b.val = 1 by omega, Nat.factorial_one, Nat.cast_one,
      div_one,pow_one, P.triangular_inv b b le_rfl, ite_eq_left rfl]
    change D (tatePeriod ^ b.val * Complex.log (ξ:ℂ)) * (tatePeriod⁻¹)^((b.val:ℤ)) = _
    rw [zpow_natCast,inv_pow,D.leibniz,D.leibniz_pow,hD,smul_zero,smul_zero,smul_zero,
      add_zero,smul_eq_mul,mul_comm (tatePeriod^b.val),mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ tatePeriod_ne_zero),mul_one]
  · intro a _ hne
    have ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    by_cases h : a.val < b.val
    · have hlt : P.deg a ≤ P.deg b := by
        change (a.val:ℤ) ≤ b.val
        omega
      rw [P.triangular_inv a b hlt, ite_eq_right hne, mul_zero]
    · rw [Matrix.map_apply,standard_pos ξ m i a (by omega)]
      by_cases ha : a.val ≤ i.val
      · have he : i.val-a.val = 0 := by omega
        rw [ite_eq_left ha,he,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
          mul_one,D.leibniz_pow,hD,smul_zero,smul_zero,zero_mul]
      · rw [ite_eq_right ha,map_zero,zero_mul]
  · simp

lemma Part.lower (h : Part 1 D E) (hD : D tatePeriod = 0)
    (hξ : ∀ d, HGeometric (standard ξ d).toSys) (n : ℕ) :
    E (pathLi (n+1) ξ) = D (Complex.log (ξ:ℂ)) * pathLi n ξ := by
  let i := Fin.last (n+2)
  let b : Fin (n+2+1) := ⟨n+1,by omega⟩
  have he := h.run _ (hξ (n+2)) (standard_deg ξ (n+2)) i 0 b rfl
  rw [subdiagonal D hD i b rfl (by dsimp [b];omega), standard_zero, standard_zero] at he
  simpa only [i,b,Fin.val_last,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega] using he

lemma Part.logarithm (h : Part 1 D E) (hD : D tatePeriod = 0)
    (hξ : ∀ d, HGeometric (standard ξ d).toSys) :
    E (Complex.log (ξ:ℂ)) = D (Complex.log (ξ:ℂ)) := by
  have he := h.run _ (hξ 2) (standard_deg ξ 2) 2 1 1 (by decide)
  rw [subdiagonal D hD 2 1 (by decide) (by decide), standard_pos _ _ 2 1 (by decide),
      standard_pos _ _ 1 1 (by decide)] at he
  norm_num at he
  rw [h.tau (hξ 1),mul_zero,add_zero,mul_comm _ tatePeriod] at he
  exact mul_left_cancel₀ tatePeriod_ne_zero he

lemma Part.high (h : Part (d+1) D E) (hD : D tatePeriod = 0)
    (hlog : d = 0 ∨ D (Complex.log (ξ:ℂ)) = 0)
    (hξ : HGeometric (standard ξ (d+1)).toSys) :
    E (pathLi d ξ) = D (pathLi d ξ) := by
  let p := standard ξ (d+1)
  let i := Fin.last (d+1)
  have e : p.P.val i 0 = pathLi d ξ := by
    rw [standard_zero];simp [i]
  have hi := h.run p hξ (standard_deg ξ (d+1)) i 0 0 (by simp [i])
  rw [e,show p.P.val 0 0 = 1 from by simp [p,standard_zero], mul_one] at hi
  rw [hi,RSys.velocityR_eq,TMatrix.toSys_P,Matrix.mul_apply,Finset.sum_eq_single 0]
  · rw [Matrix.map_apply,e,p.triangular_inv 0 0 le_rfl,ite_eq_left rfl]
    simp [p,standard_deg]
  · intro a _ hne
    have hn : a.val ≠ 0 := fun e => hne (Fin.ext e)
    have hz : D (p.P i a) = 0 := by
      rw [show p.P.val i a = _ from standard_pos ξ (d+1) i a hn]
      split
      · rename_i ha
        apply CDer.mem_constField.mp
        apply D.constField.div_mem
        · refine D.constField.mul_mem (pow_mem (show tatePeriod ∈ D.constField from hD) _) ?_
          rcases hlog with hzero|hz
          · have he : i.val - a.val = 0 := by simp only [i,Fin.val_last] at *; omega
            rw [he,pow_zero]
            exact D.constField.one_mem
          · exact pow_mem (show Complex.log (ξ:ℂ) ∈ D.constField from hz) _
        · exact D.constField.natCast_mem _
      · exact map_zero _
    rw [Matrix.map_apply,hz,zero_mul]
  · simp

end Strict.Motion
