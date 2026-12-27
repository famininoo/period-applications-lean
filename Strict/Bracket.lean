import Strict.Step
import Mathlib.RingTheory.Derivation.Lie

/-! # A nested commutator isolating each polylogarithmic weight. -/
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

def raise (A B : CDer) : ℕ → CDer
  | 0 => B
  | n+1 => ⁅raise A B n, A⁆

lemma raise_zero {A B : CDer} {z : ℂ} (ha : A z = 0) (hb : B z = 0) (n : ℕ) :
    raise A B n z = 0 := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [raise, Derivation.commutator_apply, ha, ih, map_zero, map_zero, sub_zero]

lemma raise_constants {A B : CDer} {z : ℂ}
    (ha : A z ∈ qbar) (hb : B z ∈ qbar) (n : ℕ) :
    raise A B (n+1) z = 0 := by
  induction n with
  | zero =>
    rw [raise,raise,Derivation.commutator_apply,B.eq_zero_qbar ha,A.eq_zero_qbar hb,sub_zero]
  | succ n ih =>
    rw [raise,Derivation.commutator_apply,(raise A B (n+1)).eq_zero_qbar ha,ih,
      map_zero,sub_zero]

lemma constant_mul (A : CDer) {z : ℂ} (hz : z ∈ qbar) (x : ℂ) :
    A (z*x) = z * A x := by
  rw [A.leibniz, A.eq_zero_qbar hz, smul_zero, add_zero, smul_eq_mul]

variable {A B : CDer} {a b : ℂ} {L : ℕ → ℂ}
    (ha : a ∈ qbar) (hb : b ∈ qbar)
    (ah : ∀ j : ℕ, A (L (j+1)) = a * L j)
    (bh : ∀ j : ℕ, B (L (j+1)) = b * L j)

include ha hb ah bh

lemma first_bracket (j : ℕ) :
    raise A B 1 (L (j+1)) = a * B (L j) - b * A (L j) := by
  rw [raise,raise,Derivation.commutator_apply,ah,bh,constant_mul B ha,constant_mul A hb]

lemma high_zero (n j : ℕ) (h : n+1 < j) :
    raise A B (n+1) (L j) = 0 := by
  induction n generalizing j with
  | zero =>
    obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    rw [ei,show i+2=i+1+1 by omega, first_bracket ha hb ah bh, ah,bh]
    ring
  | succ n ih =>
    obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [ei,raise,Derivation.commutator_apply,ah,constant_mul _ ha,
       ih i (by omega),ih (i+1) (by omega),map_zero,mul_zero,sub_zero]

theorem bracket (n : ℕ) :
    raise A B (n+1) (L (n+1)) = a^n * (a * B (L 0) - b * A (L 0)) := by
  induction n with
  | zero => rw [first_bracket ha hb ah bh,pow_zero,one_mul]
  | succ n ih =>
    rw [raise,Derivation.commutator_apply,ah,constant_mul _ ha,
      high_zero ha hb ah bh n (n+1+1) (by omega), map_zero,sub_zero,ih,pow_succ']
    ring

end Strict.Motion
