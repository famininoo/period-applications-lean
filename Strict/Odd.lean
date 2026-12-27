import Strict.WeightOne
/-! # Odd parts of the disk polylogarithms and the sign of each weight -/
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

def oddTerm (n d : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (-1:ℝ)^(j*n) * r^(2*j+1) / (2*(j:ℝ)+1)^(d+1)

def series (n d : ℕ) (r : ℝ) : ℝ := ∑' j, oddTerm n d r j

variable {r : ℝ}

lemma summable_odd (n d : ℕ) (h0 : 0 < r) (h1 : r < 1) :
    Summable (oddTerm n d r) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one h0.le h1) (fun i => ?_)
  unfold oddTerm
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (by positivity)]
  exact (div_le_self (by positivity) (one_le_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) i)]))).trans
    (pow_le_pow_of_le_one h0.le h1.le (by omega))

private lemma odd_pair (n d j : ℕ) (h0 : 0 < r) (h1 : r < 1) :
    0 < oddTerm n d r (2*j) + oddTerm n d r (2*j+1) := by
  let m := 2*j
  have hsign : (-1:ℝ)^(m*n) = 1 := by
    rw [show m*n = 2*(j*n) by dsimp [m]; ring, pow_mul]
    norm_num
  have hsign' : -1 ≤ (-1:ℝ)^((m+1)*n) :=
    neg_le_of_abs_le (by simp)
  have hlt : r^(2*(m+1)+1) < r^(2*m+1) := by
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, pow_add]
    exact mul_lt_of_lt_one_right (by positivity)
      (by rw [pow_two]; exact (mul_lt_of_lt_one_right h0 h1).trans h1)
  have ha : (0:ℝ) < (2*(m:ℝ)+1)^(d+1) := by positivity
  have hb : (2*(m:ℝ)+1)^(d+1) ≤ (2*((m+1 : ℕ):ℝ)+1)^(d+1) :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  have hdiv := (div_le_div_of_nonneg_left (by positivity : 0 ≤ r^(2*(m+1)+1)) ha hb).trans_lt
    (div_lt_div_of_pos_right hlt ha)
  change 0 < oddTerm n d r m + oddTerm n d r (m+1)
  unfold oddTerm
  rw [hsign, one_mul]
  have hi := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsign' (by positivity : 0 ≤ r^(2*(m+1)+1))) (ha.le.trans hb)
  rw [neg_one_mul, neg_div] at hi
  exact neg_lt_iff_pos_add'.mp ((neg_lt_neg hdiv).trans_le hi)

lemma series_pos (n d : ℕ) (h0 : 0 < r) (h1 : r < 1) : 0 < series n d r := by
  have hs := summable_odd n d h0 h1
  have he : Summable fun j => oddTerm n d r (2*j) :=
    hs.comp_injective (show Function.Injective (fun j : ℕ => 2*j) by
      intro i j h; dsimp at h; omega)
  have ho : Summable fun j => oddTerm n d r (2*j+1) :=
    hs.comp_injective (show Function.Injective (fun j : ℕ => 2*j+1) by
      intro i j h; dsimp at h; omega)
  rw [series, ← tsum_even_add_odd (f := oddTerm n d r) he ho, ← he.tsum_add ho]
  exact (he.add ho).tsum_pos (fun i => (odd_pair n d i h0 h1).le) 0 (odd_pair n d 0 h0 h1)

def argU (n : ℕ) (r : ℝ) (h0 : 0 < r) : ℂˣ :=
  Units.mk0 (I^n * (r:ℂ))
    (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr h0.ne'))

lemma norm_argU (n : ℕ) (h0 : 0 < r) : ‖(argU n r h0:ℂ)‖ = r := by
  simp [argU, abs_of_pos h0]

lemma phase (n j : ℕ) (h0 : 0 < r) :
    ((argU n r h0:ℂ))^(2*j+1) =
      I^n * ((-1:ℂ)^(j*n) * (r:ℂ)^(2*j+1)) := by
  rw [argU, Units.val_mk0, mul_pow, pow_succ (I^n), pow_mul,
    ← pow_mul I n 2, Nat.mul_comm n 2, pow_mul I 2 n, Complex.I_sq,
    ← pow_mul, Nat.mul_comm n j]
  ring

lemma odd_delta (n d : ℕ) (h0 : 0 < r) (h1 : r < 1) :
    let a := argU n r h0
    pathLi d a - pathLi d (-a) = 2 * I^n * (series n d r : ℂ) := by
  let a := argU n r h0
  have ha : ‖(a:ℂ)‖ < 1 := (norm_argU n h0).trans_lt h1
  have hb : ‖((-a:ℂˣ):ℂ)‖ < 1 := by rwa [Units.val_neg,norm_neg]
  let f (m : ℕ) := (a:ℂ)^m / (m:ℂ)^(d+1) - ((-a:ℂˣ):ℂ)^m / (m:ℂ)^(d+1)
  have hs : HasSum f (pathLi d a - pathLi d (-a)) :=
    (open_series ha d).sub (open_series hb d)
  have he (j : ℕ) : f (2*j) = 0 := by
    unfold f
    rw [Units.val_neg, pow_mul, pow_mul (-((a:ℂ))), neg_sq,sub_self]
  have ho (j : ℕ) : f (2*j+1) = 2 * I^n * ((oddTerm n d r j : ℝ):ℂ) := by
    unfold f
    have hh : (-((a:ℂ)))^(2*j+1) = -((a:ℂ)^(2*j+1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
    rw [Units.val_neg, hh, show (a:ℂ)^(2*j+1) = _ from phase n j h0]
    unfold oddTerm
    push_cast
    ring
  change pathLi d a - pathLi d (-a) = _
  rw [← hs.tsum_eq, ← tsum_even_add_odd (f := f)
    (hs.summable.comp_injective (show Function.Injective (fun j : ℕ => 2*j) by
       intro i j h; dsimp at h; omega))
    (hs.summable.comp_injective (show Function.Injective (fun j : ℕ => 2*j+1) by
       intro i j h; dsimp at h; omega))]
  simp only [he,ho,tsum_zero,zero_add,tsum_mul_left,series,Complex.ofReal_tsum]

end Strict.Orbit
