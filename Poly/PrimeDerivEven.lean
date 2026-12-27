import Poly.PrimeDerivCore
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary logarithmic separation for even exponents

A rational multiple of a logarithm is dealt with by raising its exponential
to the denominator. At an even exponent the ratio has zero valuation at p.

The real ratios in this even-exponent case require a separate argument
from the imaginary ratios in Henriksson, hexagon:2612.07714v1, §7.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Complex (exp I)
namespace Polylog

theorem exp_rat_smul_pow_den (a : ℚ) (x : ℂ) :
    exp (a • x) ^ a.den = exp x ^ a.num := by
  rw [← Complex.exp_nat_mul, Rat.smul_def, ← mul_assoc,
    show (a.den : ℂ) * a = (a.num : ℂ) by exact_mod_cast a.den_mul_eq_num,
    Complex.exp_int_mul]

private theorem rational_log_outside (p : Nat.Primes) {N : ℕ} (hN : 1 < N)
    (hp : p.val ∣ N) {r : ℚ}
    (hr : 0 < r) (hne : r ≠ 1) (hv : padicValRat p.val r = 0)
    {z : ℂ} (hz : exp z = (r : ℂ)) :
    z ∉ Submodule.span ℚ {tatePeriod, integerLog N} := by
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  intro h
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp h
  have heq : r ^ (a.den*b.den) = (N : ℚ) ^ (b.num * (a.den:ℤ)) := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [← hz, Complex.exp_add, mul_pow, pow_mul, exp_rat_smul_pow_den,
      exp_tatePeriod, one_zpow, one_pow, one_mul, Nat.mul_comm, pow_mul,
      exp_rat_smul_pow_den, exp_integerLog hN, zpow_mul, zpow_natCast]
  have hh := congrArg (padicValRat p.val) heq
  rw [padicValRat.pow, hv, mul_zero, padicValRat.zpow,
    padicValRat.of_nat] at hh
  have hvN : padicValNat p.val N ≠ 0 :=
    (dvd_iff_padicValNat_ne_zero (by omega : N ≠ 0)).mp hp
  have hzero := (mul_eq_zero.mp hh.symm).resolve_right (by exact_mod_cast hvN)
  rw [hzero,zpow_zero] at heq
  apply hne
  exact (pow_left_strictMonoOn₀ (Nat.mul_pos a.den_pos b.den_pos).ne').injOn hr.le
    zero_le_one (by simpa using heq)

private theorem plus_ratio (p : Nat.Primes) {N : ℕ} (hp : 1 < N) (hd : p.val ∣ N) :
    ∃ r : ℚ, (r:ℂ) = ((N:ℂ)+1)/((N:ℂ)-1) ∧
      1 < r ∧ padicValRat p.val r = 0 := by
  have h1 : 1 ≤ N := by omega
  have h2 : 0 < N-1 := by omega
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  refine ⟨((N+1:ℕ):ℚ)/((N-1:ℕ):ℚ), ?_, ?_, ?_⟩
  · push_cast [Nat.cast_sub h1]
    rfl
  · rw [one_lt_div (by exact_mod_cast h2)]
    exact_mod_cast (show N-1 < N+1 by omega)
  have hp1 : ¬p.val ∣ N + 1 := fun h =>
    p.prop.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
  have hp2 : ¬p.val ∣ N - 1 := fun h =>
    p.prop.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (by rwa [Nat.sub_add_cancel h1]))
  rw [padicValRat.div (by positivity) (by positivity),padicValRat.of_nat,
    padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hp1,
    padicValNat.eq_zero_of_not_dvd hp2,sub_self]

theorem ratio_log_even_nat (n N : ℕ) (hp : 1 < N) (hn : Even n) :
    let z := Complex.log (((N:ℂ)+I^n)/((N:ℂ)-I^n))
    z ∈ logSpace ∧ z ∉ Submodule.span ℚ {tatePeriod,integerLog N} := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  let p : Nat.Primes := ⟨q,hq⟩
  obtain ⟨r,hr,hr1,hv⟩ := plus_ratio p hp hd
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hs : ∃ s : ℚ, (s:ℂ) = ((N:ℂ)+I^n)/((N:ℂ)-I^n) ∧
      0 < s ∧ s ≠ 1 ∧ padicValRat p.val s = 0 := by
    obtain ⟨m,rfl⟩ := hn
    rw [← two_mul,pow_mul,Complex.I_sq]
    rcases neg_one_pow_eq_or ℂ m with h | h
    · rw [h]
      exact ⟨r,hr,hr0,hr1.ne',hv⟩
    · rw [h]
      refine ⟨r⁻¹,?_,inv_pos.mpr hr0,inv_ne_one.mpr hr1.ne',?_⟩
      · rw [Rat.cast_inv,hr,inv_div,sub_neg_eq_add,← sub_eq_add_neg]
      · let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
        rw [padicValRat.inv,hv,neg_zero]
  obtain ⟨s,he,hs0,hs1,hsv⟩ := hs
  dsimp only
  rw [← he]
  have he' := Complex.exp_log (show (s:ℂ) ≠ 0 by exact_mod_cast hs0.ne')
  refine ⟨?_,rational_log_outside p hp hd hs0 hs1 hsv he'⟩
  rw [mem_logSpace,he']
  exact qbar.algebraMap_mem s

theorem ratio_log_even (n : ℕ) (p : Nat.Primes) (hp : 5 ≤ p.val) (hn : Even n) :
    let z := Complex.log (((p.val:ℂ)+I^n)/((p.val:ℂ)-I^n))
    z ∈ logSpace ∧ z ∉ Submodule.span ℚ {tatePeriod,primeLog p} := by
  exact ratio_log_even_nat n p.val (by omega) hn

end Polylog
