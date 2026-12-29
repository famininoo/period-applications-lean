import CMMeasure.Endpoint
import Strict.Levels

/-!
# The affine orbit of the normalized explicit Mahler witnesses

The odd polylogarithm difference transforms affinely. The term
πⁿ log N has the same transformation because the automorphism fixes
both factors and the Hodge orbit gives the total weight n+1.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
open Real
open Complex (I)
namespace ChowlaMilnor.Transport
variable {z w t : ℂ} {σ : GalC} {k : ℕ}

lemma At.pow (h : At σ t z w) (n : ℕ) : At σ t (z^n) (w^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact fixed qbar.one_mem
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Shift.add (h : Shift σ t k z) (g : Shift σ t k w) : Shift σ t k (z+w) := by
  unfold Shift
  rw [map_add,mul_add,add_add_add_comm]
  exact At.add h g

lemma Shift.neg (h : Shift σ t k z) : Shift σ t k (-z) := by
  simpa only [neg_one_mul] using
    h.scale (qbar.neg_mem qbar.one_mem) (by rw [map_neg,map_one])

end ChowlaMilnor.Transport
open ChowlaMilnor.Transport
namespace ChowlaMilnor.Witnesses

def normalized (n : ℕ) (p : Point) : ℂ :=
  (π:ℂ)^n * Strict.Motion.value n p

lemma expansion {n : ℕ} (hn : 1 ≤ n) (p : Point) (hp : 2^(n+1) ≤ p.val) :
    normalized n p =
    (2:ℂ)^n * ((π:ℂ)^n * coord p) + ((2:ℂ)^(2*n) / (2*I^n)) * diff n p n := by
  let a := Strict.Orbit.series n n (p.val:ℝ)⁻¹
  have he : Strict.Orbit.measurement (Witness.P n p.val) =
      (2:ℝ)^n * Real.log p.val + (2:ℝ)^(2*n)/π^n*a :=
    Witness.exact_P hn hp
  have hz := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat] at hz
  have hv : Strict.Motion.value n p = (2:ℂ)^n*coord p + (2:ℂ)^(2*n)/(π:ℂ)^n*a := hz
  have hd : diff n p n = 2 * I^n * (a:ℂ) :=
    Strict.Orbit.odd_delta n n (inversePos p)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property))
  rw [normalized,hv,hd,mul_add,mul_left_comm _ ((2:ℂ)^n)]
  congr 1
  rw [← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero)),
      ← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ Complex.I_ne_zero))]

variable (σ : ℂ ≃ₐ[base 1] ℂ) (t : ℂ)

lemma fixed_one {z : ℂ} (h : z ∈ base 1) : σ.toRingEquiv z = z :=
  σ.commutes ⟨_,h⟩

lemma fixed_τ : σ.toRingEquiv tatePeriod = tatePeriod :=
  fixed_one σ ((tatePeriod_mem_iff_pi (base 1)).mpr (pi_mem 1))

lemma tate_log (n : ℕ) (p : Point) :
    Shift σ.toRingEquiv t (n+1) ((π:ℂ)^n * coord p) := by
  have he := fixed_one σ (log_mem p)
  have h := ((pi_move σ.toRingEquiv t).pow n).mul (log_motion (t:=t) (fixed_τ σ) p he)
  unfold Shift
  rw [map_mul,map_pow,fixed_one σ (pi_mem 1),he,show (π:ℂ)^n * coord p +
    (t^(n+1)-1) * ((π:ℂ)^n * coord p) = (t*π)^n * (t*coord p) by ring]
  exact h

lemma endpoint_shift {n : ℕ} (hn : 1 ≤ n) {z : ℂˣ}
    (hq : (z:ℂ) ∈ qbar) (hz : ‖(z:ℂ)‖ ≤ 1) (hl : Complex.log z ∈ base 1) :
    Shift σ.toRingEquiv t (n+1) (pathLi n z) := by
  have h := series_shift (t:=t) (ξ:=z) (fixed_τ σ) (fixed_one σ hl) hq hz
    (show 2 ≤ n+1 by omega)
  rwa [Polylog.series_eq_path hz (by omega),Nat.add_sub_cancel] at h

lemma normalized_shift {n : ℕ} (hn : 1 ≤ n) (p : Point) (hp : 2^(n+1) ≤ p.val) :
    Shift σ.toRingEquiv t (n+1) (normalized n p) := by
  have ha := algebraic n p
  have hl := endpoints n p
  have h₁ := endpoint_shift σ t (z:=endpoint n p) hn ha (endpoint_lt n p).le hl.1
  have h₂ := endpoint_shift σ t (z:=-(endpoint n p)) hn
    (qbar.neg_mem ha) (neg_lt n p).le hl.2
  have hI : (2:ℂ)^(2*n) / (2*I^n) ∈ qbar :=
    qbar.div_mem (pow_mem (by simp) _) (qbar.mul_mem (by simp)
      (pow_mem (Complex.isIntegral_I ℚ) _))
  rw [expansion hn p hp,diff,sub_eq_add_neg]
  exact ((tate_log σ t n p).scale (pow_mem (by simp) _)
    (by rw [map_pow,map_ofNat])).add ((h₁.add h₂.neg).scale hI
      (fixed_one σ ((base 1).algebraMap_mem ⟨_,hI⟩)))

end ChowlaMilnor.Witnesses
