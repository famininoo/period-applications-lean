import Power.Base
import Strict.Endpoint

/-!
# Independent choices for the first two letters and all later letters

The initial commutator gives the alternating symbol. Repeated commutation
with a third derivation multiplies the symbol by an independently chosen
logarithmic coordinate.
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

def nest (A B C : CDer) (m : ℕ) : CDer := raise C (raise A B 1) m

section
variable {A B C : CDer} {a b c : ℂ} {L : ℕ → ℂ}
    (ha : a ∈ qbar) (hb : b ∈ qbar) (hc : c ∈ qbar)
    (ah : ∀ j : ℕ, A (L (j+1)) = a * L j)
    (bh : ∀ j : ℕ, B (L (j+1)) = b * L j)
    (ch : ∀ j : ℕ, C (L (j+1)) = c * L j)
include ha hb hc ah bh ch

theorem nest_higher (m j : ℕ) (h : m+1 < j) : nest A B C m (L j) = 0 := by
  induction m generalizing j with
  | zero => exact high_zero ha hb ah bh 0 j h
  | succ m ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [nest,raise,Derivation.commutator_apply,ch,constant_mul _ hc,
      show raise C (raise A B 1) m = nest A B C m from rfl,
      ih i (by omega),ih (i+1) (by omega),map_zero,mul_zero,sub_zero]

theorem nest_top (m : ℕ) :
    nest A B C m (L (m+1)) = c^m * (a * B (L 0) - b * A (L 0)) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact first_bracket ha hb ah bh 0
  | succ m ih =>
    rw [nest,raise,Derivation.commutator_apply,ch,constant_mul _ hc,
      show raise C (raise A B 1) m = nest A B C m from rfl,
      nest_higher ha hb hc ah bh ch m (m+1+1) (by omega),map_zero,sub_zero,
      ih,pow_succ',mul_assoc]

end

variable {A B C : CDer}

theorem nest_zero {z : ℂ} (ha : A z = 0) (hb : B z = 0) (hc : C z = 0) (m : ℕ) :
    nest A B C m z = 0 := raise_zero hc (raise_zero ha hb 1) m

theorem nest_constants {z : ℂ} (ha : A z ∈ qbar) (hb : B z ∈ qbar)
    (hc : C z ∈ qbar) (m : ℕ) : nest A B C m z = 0 := by
  cases m with
  | zero => exact raise_constants ha hb 0
  | succ m =>
    exact raise_constants hc (show raise A B 1 z ∈ qbar by
      rw [raise_constants ha hb 0]; exact qbar.zero_mem) m

end Polylog.Power
