import Strict.Ground
import Strict.Selector
/-! # Detecting the Mahler measure with a derivation. -/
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

open Real
open Complex (I)
open Strict.Orbit (measurement series)

def value (n : ℕ) (p : Point) : ℂ :=
  (measurement (_root_.Witness.P n p.val):ℂ)

lemma const_mul_iff {D : CDer} {x : ℂ} (hx : x ∈ D.constField) (hne : x ≠ 0) (z : ℂ) :
    D (x*z) = 0 ↔ D z = 0 := by
  rw [D.leibniz,CDer.mem_constField.mp hx,smul_zero,add_zero,smul_eq_mul,
    mul_eq_zero,or_iff_right hne]

lemma value_zero {D : CDer} {n : ℕ} (hn : 1 ≤ n) (p : Point)
    (hp : 2^(n+1) ≤ p.val) (hD : base n ≤ D.constField) :
    D (value n p) = 0 ↔ D (diff n p n) = 0 := by
  let Q := _root_.Witness.Q n p.val
  let c : ℂ := 2^(2*n+1)/(π:ℂ)^n
  let w : ℂ := (series n n (p.val:ℝ)⁻¹:ℂ)
  have hd : diff n p n = 2 * I^n * w :=
    Strict.Orbit.odd_delta n n (inversePos p)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property))
  have h : 2 * value n p - (measurement Q : ℂ) = c * w := by
    have h0 : 2 * measurement (_root_.Witness.P n p.val) - measurement Q =
        (2:ℝ)^(2*n+1)/π^n * series n n (p.val:ℝ)⁻¹ :=
      (_root_.Witness.explicit n p.val hp).2.2
    have h1 := congrArg Complex.ofReal h0
    push_cast at h1
    exact h1
  have hc : c ∈ D.constField :=
    D.constField.div_mem (pow_mem (by simp : (2:ℂ) ∈ D.constField) _)
      (pow_mem (hD (pi_mem n)) _)
  have hc' : c ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  have hi : 2 * I^n ∈ D.constField :=
    D.constField.mul_mem (by simp) (pow_mem (I_mem_field D.constField) _)
  have hi' : 2 * I^n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ Complex.I_ne_zero)
  rw [hd,const_mul_iff hi hi',←const_mul_iff hc hc' w,←h,map_sub,
     CDer.mem_constField.mp (hD (low_mem hn Q)), sub_zero,
     const_mul_iff (by simp : (2:ℂ) ∈ D.constField) (by norm_num)]

end Strict.Motion
