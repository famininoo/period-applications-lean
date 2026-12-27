import Power.Tower
import Power.Prime

/-!
# Applications to the binary ladder and arbitrary reciprocal prime powers

There is one chosen exponent at each prime. The theorem includes p = 2.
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

open OAI.NumberTheory.Transcendence.KZ

def primePoint (p : Nat.Primes) (d : ℕ) : ℂˣ :=
  Units.mk0 (((p.val:ℂ)^d)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)))

theorem primePoint_positive (p : Nat.Primes) {d : ℕ} (hd : 0 < d) :
    Positive (primePoint p d) := by
  refine ⟨qbar.inv_mem (pow_mem (qbar.natCast_mem _) _),((p.val:ℝ)^d)⁻¹,
    inv_pos.mpr (pow_pos (by exact_mod_cast p.prop.pos) d),?_,?_⟩
  · exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast p.prop.one_lt) hd.ne')
  · simp [primePoint]

theorem primePoint_multiplicative {d : Nat.Primes → ℕ} (hd : ∀ p, 0 < d p) :
    Multiplicative (fun p => primePoint p (d p)) := by
  intro c s h p hp
  have he := prime_mult_independent (fun q => -(d q:ℤ) * c q) s (by
    refine Eq.trans (Finset.prod_congr rfl (fun q _ => ?_)) h
    rw [zpow_mul,zpow_neg,zpow_natCast]
    rfl) p hp
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (by exact_mod_cast (hd p).ne'))

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog in
theorem all_prime_powers (d : Nat.Primes → ℕ) (hd : ∀ p, 0 < d p) (r : ℕ) :
    AlgebraicIndependent (cubicField r)
      (fun z : Nat.Primes × HighWeight r =>
        series (z.2.val+4) (((z.1.val:ℂ) ^ d z.1)⁻¹)) :=
  positive_tower hp hlog (x:=fun p => primePoint p (d p))
    (fun p => primePoint_positive p (hd p)) (primePoint_multiplicative hd) r

include hp hlog in
theorem all_primes (r : ℕ) :
    AlgebraicIndependent (cubicField r)
      (fun z : Nat.Primes × HighWeight r => series (z.2.val+4) (z.1.val:ℂ)⁻¹) := by
  simpa only [pow_one] using all_prime_powers hp hlog (fun _ => 1) (fun _ => by decide) r

include hp hlog in
theorem binary (r : ℕ) :
    AlgebraicIndependent (cubicField r) (fun z : HighWeight r =>
      series (z.val+4) ((2:ℂ)⁻¹)) := by
  have h := (all_primes hp hlog r).comp (fun z : HighWeight r => (twoPrime,z))
    (fun _ _ e => (Prod.mk.inj e).2)
  simpa only [Function.comp_def, twoPrime,Nat.cast_ofNat] using h

end Polylog.Power
