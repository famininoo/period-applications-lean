import CMMeasure.Orbit
import CMMeasure.Contraction
import Mahler

/-!
# The field of explicit Mahler witnesses contains no new effective periods

Parameters are required to be multiplicatively independent within each
level separately. Parameters at different levels may coincide.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open ChowlaMilnor.Transport
open ChowlaMilnor.Witnesses
open MultivariableMahlerMeasure
open MvPolynomial Real
namespace ChowlaMilnor.Contraction

variable {I : Type} [Finite I] (n : I → ℕ) (p : I → Point)
    (hn : ∀ i, 1 ≤ n i) (hp : ∀ i, 2^(n i+1) ≤ (p i).val)
    (hi : ∀ a, MulIndependent (fun i : {i // n i = a} => p i.val))

include hn hp hi

omit [Finite I] in
theorem independent_scaled :
    AlgebraicIndependent (base 1) (fun i => normalized (n i) (p i)) := by
  let c (i : I) : base 1 := ⟨((π:ℂ)^(n i))⁻¹,(base 1).inv_mem (pow_mem (pi_mem 1) _)⟩
  have hπ (i : I) : (π:ℂ)^n i ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine Relative.remove_factors (joint_independence n p hn hn hp hi) c
    (fun i => inv_ne_zero (hπ i)) ?_
  intro i
  change Strict.Motion.value (n i) (p i) = (π:ℂ)^n i * _ * ((π:ℂ)^n i)⁻¹
  rw [mul_comm ((π:ℂ)^n i),mul_inv_cancel_right₀ (hπ i)]

theorem normalized_cover :
    Covers (withPi (fun i => normalized (n i) (p i))) := by
  refine reaches_over (pi_mem 1) (fun i => n i+1) (fun i => Nat.succ_pos _)
    (independent_scaled n p hn hp hi) ?_
  exact fun i σ t => normalized_shift σ t (hn i) (p i) (hp i)

theorem mahler_quotient (P Q : MvPolynomial (Option I) qbar)
    (hne : aeval (withPi (fun i => normalized (n i) (p i))) Q ≠ 0) :
    aeval (withPi (fun i => normalized (n i) (p i))) P /
      aeval (withPi (fun i => normalized (n i) (p i))) Q ∈ periodRing ↔ Q ∣ P := by
  refine (normalized_cover n p hn hp hi).quotient_iff ?_ P Q hne
  rintro (_|i)
  · exact Strict.Bridge.pi_mem
  have h := (exact_period_order (hn i) (hp i) (n i)).mpr le_rfl
  rw [Complex.ofReal_mul,Complex.ofReal_pow] at h
  exact h

/-- The field generated over the algebraic numbers by the *unscaled*
logarithmic Mahler measures meets the effective period ring exactly in
the algebraic numbers. -/
theorem mahler_intersection {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin qbar
      (Set.range (fun i => Strict.Motion.value (n i) (p i)))) :
    z ∈ periodRing ↔ IsAlgebraic ℚ z := by
  rw [← mem_algebraicClosure_iff]
  exact intersection hn (with_pi (pi_mem 1) (joint_independence n p hn hn hp hi))
    (normalized_cover n p hn hp hi) hz

end ChowlaMilnor.Contraction
