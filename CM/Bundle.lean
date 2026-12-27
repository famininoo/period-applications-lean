import CM.Characters

/-! # The multiplicative-translation test with arbitrary complex coefficients -/

noncomputable section
namespace ChowlaMilnor
open ZMod Finset DirichletCharacter
variable {q : ℕ} [NeZero q]

def bundle (n : ℕ) (f : (ZMod q)ˣ → ℂ) (t : (ZMod q)ˣ) : ℂ :=
  ∑ a, f a * residue n ((a:ZMod q) * (t:ZMod q))

lemma Fourier_zero_complex {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℂ)
    (h : ∀ t, bundle n f t=0) (χ : DirichletCharacter ℂ q) :
    ∑ a : (ZMod q)ˣ, f a * χ ((a : ZMod q)⁻¹) = 0 := by
  have zero : (∑ t : (ZMod q)ˣ, χ t * bundle n f t) = 0 := by simp [h]
  unfold bundle at zero
  simp only [Finset.mul_sum] at zero
  rw [Finset.sum_comm] at zero
  apply (mul_left_inj' (character_sum_ne_zero hn χ)).mp
  rw [zero_mul, Finset.sum_mul, ← zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← translate_character, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem bundle_injective {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℂ)
    (h : ∀ t, bundle n f t=0) : ∀ a, f a = 0 := by
  intro b
  have zero : (∑ χ : DirichletCharacter ℂ q,
      (∑ a : (ZMod q)ˣ, f a * χ ((a:ZMod q)⁻¹)) * χ b) = 0 := by
    refine Finset.sum_eq_zero (fun χ _ => ?_)
    rw [Fourier_zero_complex hn f h,zero_mul]
  simp only [Finset.sum_mul, mul_assoc] at zero
  rw [Finset.sum_comm] at zero
  simp only [← Finset.mul_sum, sum_char_inv_mul_char_eq ℂ (Units.isUnit _),
    Units.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at zero
  have hq : (q.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  exact (mul_eq_zero.mp zero).resolve_right hq

end ChowlaMilnor
