import Poly.PrimeDerivEven
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Elementary logarithmic separation for odd exponents

If a logarithm of a unit-circle algebraic number lies in the rational
span of the Tate period and the real prime logarithms, the number has
finite order. The ratios here violate integrality of the trace.

The same trace obstruction for (p+i)/(p−i) appears in Adam Henriksson,
*A proof of the sharp four exponentials conjecture*, hexagon:2612.07714v1
(25 December 2026), §7, proof of Proposition 6, p. 11. This proof treats
both conjugate ratios at once using a square root of −1.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Complex (exp I)
open scoped ComplexConjugate

namespace Polylog

private theorem conjugate_difference {z : ℂ}
    (h : z ∈ Submodule.span ℚ (insert tatePeriod (Set.range Complex.ofReal))) :
    ∃ a : ℚ, z - conj z = a • tatePeriod := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨q,rfl⟩
    · exact ⟨2, by simp [two_smul]⟩
    · exact ⟨0, by rw [zero_smul, Complex.conj_ofReal, sub_self]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [map_add, add_smul, ← ha, ← hb]
    abel
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨c*a,?_⟩
    rw [mul_smul,← ha,smul_sub]
    simp [Rat.smul_def]

private theorem integral_trace_of_log_span {z r : ℂ} (hz : exp z = r)
    (hr : conj r = r⁻¹)
    (h : z ∈ Submodule.span ℚ (insert tatePeriod (Set.range Complex.ofReal))) :
    IsIntegral ℤ (r+r⁻¹) := by
  obtain ⟨a,ha⟩ := conjugate_difference h
  have he : r^(2*a.den) = 1 := by
    have hd := exp_rat_smul_pow_den a tatePeriod
    rw [← ha, Complex.exp_sub, Complex.exp_conj, hz, hr, exp_tatePeriod,
      one_zpow, div_inv_eq_mul, ← sq, ← pow_mul] at hd
    exact hd
  have hm : 0 < 2*a.den := Nat.mul_pos (by decide) a.den_pos
  exact (IsIntegral.of_pow hm (he.symm ▸ isIntegral_one : IsIntegral ℤ (r^(2*a.den)))).add
    (IsIntegral.of_pow hm (by rw [inv_pow,he,inv_one]; exact isIntegral_one))

private theorem nonintegral_trace {t : ℚ} (h1 : 1 < t) (h2 : t < 2) :
    ¬IsIntegral ℤ (t:ℂ) := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  intro ht
  have hi : IsIntegral ℤ t := (isIntegral_algebraMap_iff (B := ℂ)).mp ht
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (m:ℚ) = t at hm
  rw [← hm] at h1 h2
  norm_cast at h1 h2
  omega

private theorem ratio_trace (p : ℕ) (hp : 1 < p) {a : ℂ} (ha : a^2 = -1) :
    let r := ((p:ℂ)+a)/((p:ℂ)-a)
    r ≠ 0 ∧ ¬IsIntegral ℤ (r+r⁻¹) := by
  have hpq : (2:ℚ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  let t : ℚ := 2*((p:ℚ)^2-1)/((p:ℚ)^2+1)
  have ht0 : (0:ℚ) < (p:ℚ)^2+1 := by positivity
  have ht1 : 1 < t := by
    unfold t
    rw [lt_div_iff₀ ht0]
    nlinarith
  have ht2 : t < 2 := by
    unfold t
    rw [div_lt_iff₀ ht0]
    nlinarith
  have he : ((p:ℂ)+a)*((p:ℂ)-a) = (p:ℂ)^2+1 := by
    rw [← sq_sub_sq, ha,sub_neg_eq_add]
  have hd : (p:ℂ)^2+1 ≠ 0 := by exact_mod_cast ht0.ne'
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (he.symm ▸ hd :
    ((p:ℂ)+a)*((p:ℂ)-a) ≠ 0)
  dsimp only
  refine ⟨div_ne_zero h1 h2,?_⟩
  have heq : ((p:ℂ)+a)/((p:ℂ)-a) +
      (((p:ℂ)+a)/((p:ℂ)-a))⁻¹ = (t:ℂ) := by
    unfold t
    push_cast
    rw [inv_div,← he]
    field_simp
    linear_combination 2 * ha
  rw [heq]
  exact nonintegral_trace ht1 ht2

theorem ratio_log_odd_nat (n : ℕ) (p : ℕ) (hp : 1 < p) (hn : Odd n) :
    let z := Complex.log (((p:ℂ)+I^n)/((p:ℂ)-I^n))
    z ∈ logSpace ∧ z ∉ Submodule.span ℚ (insert tatePeriod (Set.range Complex.ofReal)) := by
  have ha : (I^n)^2 = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,Complex.I_sq, hn.neg_pow, one_pow]
  have hc : conj (I^n) = -(I^n) := by rw [map_pow,Complex.conj_I,hn.neg_pow]
  obtain ⟨hr,ht⟩ := ratio_trace p hp ha
  dsimp only
  refine ⟨?_,fun h => ht (integral_trace_of_log_span (Complex.exp_log hr) ?_ h)⟩
  · rw [mem_logSpace,Complex.exp_log hr]
    have hu : I^n ∈ qbar := by
      change IsIntegral ℚ (I^n)
      apply IsIntegral.of_pow (show 0 < 2 by decide)
      rw [ha]
      exact isIntegral_one.neg
    exact qbar.div_mem (qbar.add_mem (qbar.natCast_mem _) hu)
      (qbar.sub_mem (qbar.natCast_mem _) hu)
  · rw [map_div₀,map_add,map_sub,map_natCast,hc,sub_neg_eq_add,← sub_eq_add_neg,inv_div]

theorem ratio_log_odd (n : ℕ) (p : Nat.Primes) (hp : 5 ≤ p.val) (hn : Odd n) :
    let z := Complex.log (((p.val:ℂ)+I^n)/((p.val:ℂ)-I^n))
    z ∈ logSpace ∧ z ∉ Submodule.span ℚ (insert tatePeriod (Set.range primeLog)) := by
  obtain ⟨h,ht⟩ := ratio_log_odd_nat n p.val (by omega) hn
  refine ⟨h,fun e => ht (Submodule.span_mono ?_ e)⟩
  rintro _ (rfl|⟨q,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨Real.log q.val,rfl⟩

end Polylog
