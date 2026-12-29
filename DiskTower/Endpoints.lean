import Dilog.Small
import Mathlib.NumberTheory.ZetaValues

/-! # The two real endpoints in even weight -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower

lemma endpoint_sum {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun j : ℕ => z^j / (j:ℂ)^n) (series n z) := by
  let x := Units.mk0 z (norm_ne_zero_iff.mp (by rw [hz];norm_num))
  have h : ‖(x:ℂ)‖ ≤ 1 := hz.le
  change HasSum _ (series n (x:ℂ))
  rw [series_eq_path h hn]
  exact series_path h hn

lemma duplication {n : ℕ} (hn : 2 ≤ n) :
    series n (-1) + series n 1 = (2:ℂ)/2^n * series n 1 := by
  have h := endpoint_sum (z:=1) norm_one hn
  have g := (endpoint_sum (z:=-1) (by simp) hn).add h
  apply g.unique
  have t := h.mul_left ((2:ℂ)/2^n)
  rw [← add_zero ((2:ℂ)/2^n * series n 1)]
  apply HasSum.even_add_odd
  · apply t.congr_fun
    intro m
    simp only [one_pow,pow_mul,neg_sq,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    ring
  · apply hasSum_zero.congr_fun
    intro m
    simp [pow_succ,pow_mul,neg_div]

lemma even_endpoints {z : ℂ} (hz : z = 1 ∨ z = -1) {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    series n z ∈ logField := by
  have h : series n 1 ∈ logField := by
    obtain ⟨k,hk⟩ := he
    rw [← two_mul] at hk
    subst n
    have hs := Complex.hasSum_ofReal.mpr (hasSum_zeta_nat (k:=k) (by omega))
    have eq := (endpoint_sum (z:=1) norm_one hn).unique (hs.congr_fun
      (by intro j;simp))
    rw [eq]
    push_cast
    refine logField.div_mem (logField.mul_mem (logField.mul_mem
      (logField.mul_mem (pow_mem (by simp) _) (pow_mem (by simp) _))
      (pow_mem Dilog.pi_logarithmic _)) (SubfieldClass.ratCast_mem _ _)) (by simp)
  rcases hz with rfl|rfl
  · exact h
  · rw [eq_sub_of_add_eq (duplication hn)]
    exact logField.sub_mem (logField.mul_mem
      (logField.div_mem (by simp) (pow_mem (by simp) _)) h) h

end Tower
end Polylog.Power
