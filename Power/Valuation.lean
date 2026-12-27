import Power.Base
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Rational logarithms and integral valuations
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
namespace Polylog.Power

def twoPrime : Nat.Primes := ⟨2,Nat.prime_two⟩
def threePrime : Nat.Primes := ⟨3,Nat.prime_three⟩

def natLog (n : ℕ) : ℂ := (Real.log (n:ℝ):ℂ)

theorem exp_natLog (n : ℕ) (hn : n ≠ 0) : Complex.exp (natLog n) = n := by
  rw [natLog,← Complex.ofReal_exp,Real.exp_log (by positivity)]
  norm_cast

theorem eq_of_exp (f : Direction) {x y : ℂ} (h : Complex.exp x = Complex.exp y) :
    f.val x = f.val y := by
  have he : Complex.exp (x-y) = 1 := by
    rw [Complex.exp_sub,h,div_self (Complex.exp_ne_zero _)]
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
  have hx : x-y = m • tatePeriod := by
    rw [zsmul_eq_mul]
    exact hm
  rw [← sub_eq_zero,← map_sub,hx,map_zsmul,f.property,smul_zero]

theorem valuation_direction (p : Nat.Primes) :
    ∃ f : Direction, ∀ n : ℕ, n ≠ 0 → f.val (natLog n) = (padicValNat p.val n:ℚ) := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  obtain ⟨f,hf⟩ := Fields.exists_linearMap linearIndependent_tatePeriod_primeLog
    (fun o => o.elim 0 (fun r => (padicValNat p.val r.val:ℚ)))
  refine ⟨⟨f,hf none⟩,?_⟩
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h => (h rfl).elim
  | one => intro _; simp [natLog]
  | prime q hq => exact fun _ => hf (some ⟨q,hq⟩)
  | mul a b ha hb =>
    intro hab
    obtain ⟨hna,hnb⟩ := mul_ne_zero_iff.mp hab
    have he : natLog (a*b) = natLog a + natLog b := by
      simp only [natLog,Nat.cast_mul,Real.log_mul (by positivity : (a:ℝ) ≠ 0)
        (by positivity : (b:ℝ) ≠ 0),Complex.ofReal_add]
    rw [he,map_add,ha hna,hb hnb,padicValNat.mul hna hnb,Nat.cast_add]

noncomputable def valuation (p : Nat.Primes) : Direction := (valuation_direction p).choose

theorem valuation_nat (p : Nat.Primes) (n : ℕ) (hn : n ≠ 0) :
    (valuation p).val (natLog n) = (padicValNat p.val n:ℚ) :=
  (valuation_direction p).choose_spec n hn

theorem valuation_log (p : Nat.Primes) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (valuation p).val (Complex.log ((a:ℂ)/b)) =
      (padicValNat p.val a:ℚ) - (padicValNat p.val b:ℚ) := by
  have he : Complex.exp (Complex.log ((a:ℂ)/b)) =
      Complex.exp (natLog a - natLog b) := by
    rw [Complex.exp_log (div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)),
      Complex.exp_sub,exp_natLog a ha,exp_natLog b hb]
  rw [eq_of_exp (valuation p) he,map_sub,valuation_nat p a ha,valuation_nat p b hb]

theorem valuation_right (p : Nat.Primes) {x : ℂˣ} {a b : ℕ}
    (hx : (x:ℂ) = (a:ℂ)/b) (hb : a < b) :
    (valuation p).val (rightLog x) =
      (padicValNat p.val b:ℚ) - (padicValNat p.val (b-a):ℚ) := by
  have h0 : (b:ℂ) ≠ 0 := by exact_mod_cast (show b≠0 by omega)
  have he : 1-(x:ℂ) = ((b-a:ℕ):ℂ)/b := by
    rw [hx,Nat.cast_sub hb.le,sub_div,div_self h0]
  rw [rightLog,he,map_neg,valuation_log p (by omega) (by omega),neg_sub]

end Polylog.Power
