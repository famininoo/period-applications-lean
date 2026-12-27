import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Lifts

/-!
# One-variable logarithmic Mahler measures

Every polynomial with algebraic complex coefficients has logarithmic
Mahler measure equal to the logarithm of a positive real algebraic number.
The zero polynomial is included using Mathlib's convention log 0 = 0.
-/

open Polynomial

namespace Strict

theorem algebraic_norm {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ ‖z‖ := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  apply (isAlgebraic_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp
  rw [map_pow]
  change IsAlgebraic ℚ ((‖z‖ : ℂ)^2)
  rw [← Complex.mul_conj']
  exact hz.mul (IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom hz)

theorem algebraic_root {P : Polynomial ℂ} (hP : ∀ n, IsAlgebraic ℚ (P.coeff n))
    {z : ℂ} (hz : z ∈ P.roots) : IsAlgebraic ℚ z := by
  let K := Subalgebra.algebraicClosure ℚ ℂ
  have liftP : P ∈ Polynomial.lifts (algebraMap K ℂ) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨P.coeff n,hP n⟩,rfl⟩
  obtain ⟨q,rfl⟩ := (mem_lifts P).mp liftP
  have root : z ∈ q.rootSet ℂ := by
    classical
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def]
    exact hz
  exact (isAlgebraic_of_mem_rootSet root).restrictScalars ℚ

private theorem algebraic_root_product (s : Multiset ℂ)
    (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (s.map (fun z => max 1 ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ))
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsAlgebraic.mul ?_ (ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)))
    rcases le_total 1 ‖a‖ with h|h
    · rw [max_eq_right h]
      exact algebraic_norm (hs a (Multiset.mem_cons_self _ _))
    · rw [max_eq_left h]
      exact isAlgebraic_one

theorem algebraic_mahlerMeasure (P : Polynomial ℂ)
    (hP : ∀ n, IsAlgebraic ℚ (P.coeff n)) : IsAlgebraic ℚ P.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  exact (algebraic_norm (hP P.natDegree)).mul
    (algebraic_root_product P.roots fun _ hz => algebraic_root hP hz)

theorem one_algebraic (P : Polynomial ℂ) (hP : ∀ n, IsAlgebraic ℚ (P.coeff n)) :
    ∃ a : ℝ, 0 < a ∧ IsAlgebraic ℚ a ∧ P.logMahlerMeasure = Real.log a := by
  by_cases h : P = 0
  · exact ⟨1, one_pos, isAlgebraic_one, by simp [h]⟩
  · exact ⟨P.mahlerMeasure, mahlerMeasure_pos_of_ne_zero h, algebraic_mahlerMeasure P hP,
      logMahlerMeasure_eq_log_MahlerMeasure⟩

/-- The one-variable input for the first strict inclusion. -/
theorem one (P : Polynomial ℤ) :
    ∃ a : ℝ, 0 < a ∧ IsAlgebraic ℚ a ∧
      (P.map (Int.castRingHom ℂ)).logMahlerMeasure = Real.log a := by
  apply one_algebraic
  intro n
  rw [coeff_map]
  exact isAlgebraic_intCast _

end Strict
