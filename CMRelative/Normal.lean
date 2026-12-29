import CMRelative.Alphabet
import CMRelative.Fourier

/-!
# Normal forms for Hurwitz values and products over lower-dimensional periods

Fix any common multiple N of the denominators. The formulas below use
only Euler factors, finite character sums, Bernoulli polynomials, roots
of unity and π as constants. Variables are indexed by the weights above
the threshold and all noncritical characters modulo N.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Strict.Motion (base pi_mem)
open MvPolynomial DirichletCharacter
namespace ChowlaMilnor.Relative

variable {d N q : ℕ} [NeZero N] [NeZero q]

abbrev RingAt (d N : ℕ) := MvPolynomial (Index d N) (base d)

open scoped Classical in
def letter (k : Weight d) (χ : DirichletCharacter ℂ N) : RingAt d N :=
  if hc : χ (-1) = (-1:ℂ)^k.val then C (criticalScalar (base d) (pi_mem d) k.val χ)
  else X ⟨k,χ,hc⟩

lemma eval_letter (k : Weight d) (χ : DirichletCharacter ℂ N) :
    aeval coordinate (letter k χ) = L k.val χ := by
  rw [letter]
  split
  · rename_i hc
    rw [aeval_C]
    exact critical_eq (base d) (pi_mem d) k.property.1 χ hc
  · rw [aeval_X]
    rfl

def raised (k : Weight d) (h : q ∣ N) (χ : DirichletCharacter ℂ q) : RingAt d N :=
  letter k (changeLevel h χ) * C (euler (base d) k.val N χ)⁻¹

lemma eval_raised (k : Weight d) (h : q ∣ N) (χ : DirichletCharacter ℂ q) :
    aeval coordinate (raised k h χ) = L k.val χ := by
  rw [raised,map_mul,aeval_C,map_inv₀,eval_letter,euler_product (base d) k.property.1 h χ]
  exact mul_inv_cancel_right₀ (euler_ne (base d) k.property.1 h χ) _

/-- The affine polynomial representing one reduced Hurwitz value. -/
def normal (k : Weight d) (h : q ∣ N) (a : (ZMod q)ˣ) : RingAt d N :=
  C ((q:base d)^k.val / (q.totient:base d)) *
    ∑ χ : DirichletCharacter ℂ q, C (charK (base d) χ ((a:ZMod q)⁻¹)) * raised k h χ

lemma eval_normal (k : Weight d) (h : q ∣ N) (a : (ZMod q)ˣ) :
    aeval coordinate (normal k h a) = value k.val a := by
  rw [normal,map_mul,aeval_C,map_div₀,map_pow,map_natCast,map_natCast,map_sum]
  have he : ∀ z : base d, algebraMap (base d) ℂ z = (z:ℂ) := fun _ => rfl
  simp only [map_mul,aeval_C,eval_raised,he,charK_coe]
  rw [invert k.property.1,lifted,← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')]

/-- The test is an identity of formal polynomials, including when
there are coincidences of weights or common prime factors among moduli. -/
theorem polynomial_iff {I : Type} {m : I → ℕ} [∀ i, NeZero (m i)]
    (k : I → Weight d) (h : ∀ i, m i ∣ N) (a : ∀ i, (ZMod (m i))ˣ)
    (P : MvPolynomial I (base d)) :
    aeval (fun i => value (k i).val (a i)) P = (0:ℂ) ↔
      aeval (fun i => normal (k i) (h i) (a i)) P = 0 := by
  have hin := algebraicIndependent_iff_injective_aeval.mp (coordinates d N)
  rw [← hin.eq_iff,map_zero,MvPolynomial.comp_aeval_apply]
  simp only [eval_normal]

end ChowlaMilnor.Relative
