import Strict.Pole

/-! # The constant term of a conjugated polylogarithm orbit -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Orbit

open Finset

lemma binom (n : ℕ) (x y : ℂ) :
    (∑ i ∈ range (n+1), (x^(n-i) / (n-i).factorial : ℂ) * (y^i / i.factorial)) =
      (x+y)^n / n.factorial := by
  rw [add_comm x y, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Nat.cast_choose ℂ hi']
  field_simp

private lemma sum_shift {d : ℕ} (j : Fin (d+1)) (f : Fin (d+1) → ℂ) (g : ℕ → ℂ)
    (lo : ∀ i, i.val < j.val → f i = 0)
    (hi : ∀ i, j.val ≤ i.val → f i = g (i.val - j.val)) :
    (∑ i, f i) = ∑ m ∈ range (d-j.val+1), g m := by
  let u (i : ℕ) := if j.val ≤ i then g (i-j.val) else 0
  have e (i : Fin (d+1)) : f i = u i.val := by
    unfold u
    split
    · exact hi i ‹_›
    · exact lo i (by omega)
  simp_rw [e]
  have split := sum_range_add u j.val (d-j.val+1)
  rw [show j.val+(d-j.val+1) = d+1 by omega] at split
  rw [Fin.sum_univ_eq_sum_range,split]
  have zero : ∑ t ∈ range j.val, u t = 0 := by
    refine sum_eq_zero fun t ht => ?_
    exact ite_eq_right (not_le.mpr (mem_range.mp ht))
  rw [zero,zero_add]
  simp [u]

def radLog (ξ : ℂˣ) : ℂ := ((2 * Real.log ‖(ξ:ℂ)‖ : ℝ) : ℂ)

def w (ξ : ℂˣ) (d i : ℕ) : ℂ :=
  (-1:ℂ)^i * (radLog ξ ^ (d-i) / (d-i).factorial)

def jval (ξ : ℂˣ) (d : ℕ) : ℂ :=
  pathLi (d-1) ξ - ∑ i : Fin d, w ξ d (i.val+1) * conj (pathLi i.val ξ)

def topRow (ξ : ℂˣ) (d : ℕ) (i : Fin (d+1)) : ℂ :=
  if i.val = 0 then jval ξ d else w ξ d i.val

lemma top_mul_pos (ξ : ℂˣ) (d : ℕ) (j : Fin (d+1)) (hj : j.val ≠ 0) :
    (∑ i : Fin (d+1), topRow ξ d i * conj ((standard ξ d).P.val i j)) =
      (standard ξ d).P.val (Fin.last d) j := by
  let v := -(conj (Complex.log (ξ:ℂ)))
  let g (m : ℕ) : ℂ := tatePeriod^j.val *
    (radLog ξ ^ (d-j.val-m) / (d-j.val-m).factorial * (v^m / m.factorial))
  rw [sum_shift j _ g]
  · rw [standard_pos _ _ _ _ hj, Fin.val_last, ite_eq_left (by omega : j.val ≤ d)]
    have e : radLog ξ + v = Complex.log (ξ:ℂ) := by
      unfold radLog v
      rw [← Complex.log_re, ← Complex.add_conj]
      ring
    unfold g
    rw [← mul_sum, binom, e, mul_div_assoc]
  · intro i hi
    rw [standard_pos _ _ _ _ hj, ite_eq_right (not_le.mpr hi), map_zero, mul_zero]
  · intro i hi
    have hne : i.val ≠ 0 := by omega
    rw [topRow,ite_eq_right hne,standard_pos _ _ _ _ hj,ite_eq_left hi]
    unfold g w v
    rw [show d-j.val-(i.val-j.val) = d-i.val by omega,
        map_div₀,map_mul,map_pow,map_pow,conj_tatePeriod,map_natCast,
        neg_pow tatePeriod, neg_pow (conj _)]
    have coeff : (-1:ℂ)^i.val * (-1:ℂ)^j.val = (-1:ℂ)^(i.val-j.val) := by
      rw [← pow_add, show i.val+j.val = (i.val-j.val) + 2*j.val by omega, pow_add,
        pow_mul]
      norm_num
    simp only [div_eq_mul_inv]
    linear_combination (radLog ξ ^ (d-i.val) * ((d-i.val).factorial:ℂ)⁻¹ *
      tatePeriod ^ j.val * (conj (Complex.log (ξ:ℂ))) ^ (i.val-j.val) *
      ((i.val-j.val).factorial:ℂ)⁻¹) * coeff

lemma top_mul (ξ : ℂˣ) {d : ℕ} (hd : 0 < d) :
    topRow ξ d ᵥ* (twist cc (standard ξ d).P).val = (standard ξ d).P.val (Fin.last d) := by
  funext j
  rw [Matrix.vecMul_apply,dotProduct]
  change (∑ i, topRow ξ d i * conj ((standard ξ d).P.val i j)) = _
  by_cases hj : j.val = 0
  · have h0 : j = 0 := Fin.ext hj
    subst j
    rw [Fin.sum_univ_succ]
    simp only [topRow,Fin.val_zero,ite_true,standard_zero,map_one,mul_one,Fin.val_succ,
      Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Fin.val_last,ne_of_gt hd,jval,
      sub_add_cancel]
  · exact top_mul_pos ξ d j hj

theorem jump_value (ξ : ℂˣ) {d : ℕ} (hd : 0 < d) :
    (bridge ξ d).val (Fin.last d) 0 = jval ξ d := by
  let M := twist cc (standard ξ d).P
  have he : (bridge ξ d).val (Fin.last d) = topRow ξ d := by
    change ((standard ξ d).P.val (Fin.last d)) ᵥ* (M⁻¹).val = _
    rw [← top_mul ξ hd, Matrix.vecMul_vecMul, show
      (twist cc (standard ξ d).P).val * (M⁻¹).val = 1 from M.mul_inv, Matrix.vecMul_one]
  exact (congrFun he 0).trans (by simp [topRow])

end Strict.Orbit
