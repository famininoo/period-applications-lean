import CM.Residue
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Recovering rational coefficients from all multiplicative translates

All the Dirichlet series used here are in their half-plane of absolute
convergence. The Fourier matrix on the group of units is invertible.
-/

noncomputable section
namespace ChowlaMilnor
open ZMod Finset DirichletCharacter
variable {q : ℕ} [NeZero q]

/-- A rational linear combination shifted by multiplication by a unit. -/
def packet (n : ℕ) (f : (ZMod q)ˣ → ℚ) (t : (ZMod q)ˣ) : ℂ :=
  ∑ a, (f a : ℂ) * residue n ((a:ZMod q) * (t:ZMod q))

lemma character_sum_ne_zero {n : ℕ} (hn : 2 ≤ n) (χ : DirichletCharacter ℂ q) :
    ∑ a : (ZMod q)ˣ, χ a * residue n (a:ZMod q) ≠ 0 := by
  have h1 : 1 < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1<n from hn)
  have h := χ.LSeries_ne_zero_of_one_lt_re h1
  rw [← ZMod.LFunction_eq_LSeries _ h1] at h
  suffices e : ∑ a : (ZMod q)ˣ, χ a * residue n (a:ZMod q) = ZMod.LFunction χ n by
    rwa [e]
  trans ∑ a : ZMod q, χ a * residue n a
  · refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ => (a:ZMod q))
      Units.val_injective _ _ ?_ (fun _ => rfl)
    intro a ha
    rw [χ.map_nonunit (fun h' => ha ⟨h'.unit,h'.unit_spec⟩), zero_mul]
  · rw [ZMod.LFunction, Complex.cpow_neg, Complex.cpow_natCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma translate_character {n : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    (∑ t : (ZMod q)ˣ, χ t * residue n ((a:ZMod q)*(t:ZMod q))) =
      χ ((a:ZMod q)⁻¹) * ∑ t : (ZMod q)ˣ, χ t * residue n (t:ZMod q) := by
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro t
  rw [show (Equiv.mulLeft a) t=a*t from rfl, Units.val_mul, ← mul_assoc, ← map_mul, ← mul_assoc,
    ZMod.inv_coe_unit, Units.inv_mul, one_mul]

lemma Fourier_zero {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℚ)
    (h : ∀ t, packet n f t=0) (χ : DirichletCharacter ℂ q) :
    ∑ a : (ZMod q)ˣ, (f a : ℂ) * χ ((a : ZMod q)⁻¹) = 0 := by
  have zero : (∑ t : (ZMod q)ˣ, χ t * packet n f t) = 0 := by simp [h]
  unfold packet at zero
  simp only [Finset.mul_sum] at zero
  rw [Finset.sum_comm] at zero
  apply (mul_left_inj' (character_sum_ne_zero hn χ)).mp
  rw [zero_mul, Finset.sum_mul, ← zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← translate_character, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem packet_injective {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℚ)
    (h : ∀ t, packet n f t=0) : ∀ a, f a = 0 := by
  intro b
  have zero : (∑ χ : DirichletCharacter ℂ q,
      (∑ a : (ZMod q)ˣ, (f a : ℂ) * χ ((a:ZMod q)⁻¹)) * χ b) = 0 := by
    refine Finset.sum_eq_zero (fun χ _ => ?_)
    rw [Fourier_zero hn f h,zero_mul]
  simp only [Finset.sum_mul, mul_assoc] at zero
  rw [Finset.sum_comm] at zero
  simp only [← Finset.mul_sum, sum_char_inv_mul_char_eq ℂ (Units.isUnit _),
    Units.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at zero
  have hq : (q.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  exact_mod_cast (mul_eq_zero.mp zero).resolve_right hq

end ChowlaMilnor
