import Strict.Odd
/-! # No cancellation at the boundary of the cocharacter orbit -/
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

open Complex (I)

def factor (r : ℝ) (d j : ℕ) := (-2 * Real.log r)^(d-j) / (d-j).factorial

lemma factor_nonneg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (d j : ℕ) :
    0 ≤ factor r d j := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact pow_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos h0.le h1.le)) _

variable {r : ℝ}
lemma weight (ξ : ℂˣ) (hr : ‖(ξ:ℂ)‖ = r) {d j : ℕ} (hj : j ≤ d) :
    w ξ d j = (-1:ℂ)^d * factor r d j := by
  unfold w radLog factor
  rw [hr]
  push_cast
  rw [show (-2:ℂ) * (Real.log r:ℂ) = -((2:ℂ) * (Real.log r:ℂ)) by ring,
    neg_pow ((2:ℂ) * (Real.log r:ℂ)), ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← pow_add]
  rw [show d+(d-j) = j+2*(d-j) by omega,pow_add,pow_mul]
  norm_num

lemma signed_term (n : ℕ) (h0 : 0 < r) (h1 : r < 1) (j : Fin (n+1)) :
    let a := argU n r h0
    w a (n+1) (j.val+1) * conj (pathLi j.val a) -
      w (-a) (n+1) (j.val+1) * conj (pathLi j.val (-a)) =
    -(2*I^n * ((factor r (n+1) (j.val+1) * series n j.val r:ℝ):ℂ)) := by
  let a := argU n r h0
  have hn : ‖((-a:ℂˣ):ℂ)‖ = r := by
    rw [Units.val_neg,norm_neg,norm_argU]
  have hj : j.val+1 ≤ n+1 := j.isLt
  dsimp only
  rw [weight _ (norm_argU n h0) hj,weight (-a) hn hj, ← mul_sub, ← map_sub,
    odd_delta n j.val h0 h1, map_mul, map_mul, map_pow, Complex.conj_I,
    Complex.conj_ofReal,map_ofNat,neg_pow I,Complex.ofReal_mul]
  have e : (-1:ℂ)^(n+1)*(-1:ℂ)^n = -1 := by
    rw [← pow_add, show n+1+n=2*n+1 by omega,pow_succ,pow_mul]
    norm_num
  linear_combination (2 * I^n * (factor r (n+1) (j.val+1):ℂ) *
    (series n j.val r : ℂ)) * e

lemma jump (n : ℕ) (h0 : 0 < r) (h1 : r < 1) :
    let a := argU n r h0
    (bridge a (n+1)).val (Fin.last (n+1)) 0 ≠
      (bridge (-a) (n+1)).val (Fin.last (n+1)) 0 := by
  dsimp only
  rw [jump_value _ (Nat.succ_pos _), jump_value _ (Nat.succ_pos _)]
  apply sub_ne_zero.mp
  rw [jval,jval,sub_sub_sub_comm,Nat.succ_sub_one, ← Finset.sum_sub_distrib,
    odd_delta n n h0 h1]
  have hs : 0 < series n n r + ∑ j : Fin (n+1),
      factor r (n+1) (j.val+1) * series n j.val r :=
    add_pos_of_pos_of_nonneg (series_pos n n h0 h1) <|
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (factor_nonneg h0 h1 _ _) (series_pos n j.val h0 h1).le
  simp_rw [signed_term n h0 h1]
  rw [Finset.sum_neg_distrib,sub_neg_eq_add,← Finset.mul_sum,← mul_add,
    ← Complex.ofReal_sum, ← Complex.ofReal_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero n Complex.I_ne_zero))
    (Complex.ofReal_ne_zero.mpr hs.ne')

theorem odd_not_period [FreeLine] (hp : PathConjugates)
    (deg : DegreeBound) (rd : RingDescription) (n : ℕ) (h0 : 0 < r) (h1 : r < 1)
    (halg : (r:ℂ) ∈ qbar) :
    (2 * I^n * (series n n r : ℂ)) / tatePeriod ∉ periodRing := by
  let a := argU n r h0
  have ha : (a:ℂ) ∈ qbar :=
    qbar.mul_mem (qbar.pow_mem (Complex.isIntegral_I ℚ) n) halg
  have ha' : ((-a:ℂˣ):ℂ) ∈ qbar := qbar.neg_mem ha
  have hx : ‖(a:ℂ)‖ ≤ 1 := (norm_argU n h0).le.trans h1.le
  have hy : ‖((-a:ℂˣ):ℂ)‖ ≤ 1 := by rw [Units.val_neg,norm_neg];exact hx
  have h := outside_of_jump a (-a) (Nat.succ_pos n) deg rd
    (standard_geometric hp ha hx _) (standard_geometric hp ha' hy _) (jump n h0 h1)
  exact (show delta a (-a) (n+1) = 2 * I^n * (series n n r : ℂ) from
    odd_delta n n h0 h1) ▸ h

end Strict.Orbit
