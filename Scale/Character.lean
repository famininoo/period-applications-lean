import Scale.Action
import OAI.NumberTheory.Transcendence.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A multiplicative character with any prescribed algebraic value at one
-/
noncomputable section
open OAI.NumberTheory.Transcendence
namespace PeriodScaling

lemma alg_fraction (c : qbar) (hc : c ≠ 0) (q : ℚ) :
    Complex.exp ((q:ℂ)*Complex.log c) ∈ qbar := by
  have h0 : (c:ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
  have he : (q.den:ℂ) * q = q.num := by
    have h : (q.den:ℚ)*q = q.num := by
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)).mp q.num_div_den |>.symm
    exact_mod_cast h
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow q.den_pos
  rw [← Complex.exp_nat_mul,← mul_assoc,he,Complex.exp_int_mul,Complex.exp_log h0]
  exact mem_algebraicClosure_iff.mp (zpow_mem c.property _)

theorem character (c : qbar) (hc : c ≠ 0) :
    ∃ χ : qbar → qbar, χ 0 = 1 ∧ χ 1 = c ∧ ∀ a b, χ (a+b) = χ a * χ b := by
  obtain ⟨f,_,hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ qbar) →ₗ[ℚ] ℚ) (v:=1) (by simp) 1
  let χ := fun a => (⟨Complex.exp ((f a:ℂ)*Complex.log c),alg_fraction c hc _⟩ : qbar)
  refine ⟨χ,Subtype.ext ?_,Subtype.ext ?_,fun a b => Subtype.ext ?_⟩
  · simp [χ]
  · have h0 : (c:ℂ) ≠ 0 := fun h => hc (Subtype.ext h)
    simp [χ,hf,Complex.exp_log h0]
  · change Complex.exp ((f (a+b):ℂ)*Complex.log c) =
      Complex.exp ((f a:ℂ)*Complex.log c) * Complex.exp ((f b:ℂ)*Complex.log c)
    rw [map_add,Rat.cast_add,add_mul,Complex.exp_add]

end PeriodScaling
