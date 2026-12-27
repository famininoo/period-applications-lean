import CM.Characters
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Rationality under translation and separation by degree

The polynomial representing the critical part has rational coefficients.
A zero at the standard primitive root is therefore a zero at every one
of its coprime powers. Allowing several weights costs a polynomial in the
Tate period, which is transcendental.
-/

noncomputable section
namespace ChowlaMilnor
open ZMod Complex Polynomial Finset
open scoped Real

variable {q : ℕ} [NeZero q]

def packetPoly (n : ℕ) (f : (ZMod q)ˣ → ℚ) : Polynomial ℚ :=
  ∑ a, C (f a) * kernel n (a:ZMod q)

theorem critical {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℚ) (t : (ZMod q)ˣ) :
    packet n f t + (-1 : ℂ)^n * packet n f (-t) =
      tate^n * aeval (stdAddChar (t:ZMod q)) (packetPoly n f) := by
  unfold packet packetPoly
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.val_neg, mul_neg,mul_left_comm ((-1:ℂ)^n), ← mul_add, reflected_residue hn,
    map_mul, aeval_C]
  change _ = tate^n * ((f a:ℂ) * _)
  rw [mul_left_comm]

theorem critical_zero {n : ℕ} (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℚ)
    (h : aeval (stdAddChar (1:ZMod q)) (packetPoly n f) = 0)
    (t : (ZMod q)ˣ) :
    packet n f t + (-1 : ℂ)^n * packet n f (-t) = 0 := by
  have ht := minpoly.dvd ℚ _ h
  have r := root_primitive (1:(ZMod q)ˣ)
  rw [Units.val_one] at r
  rw [← cyclotomic_eq_minpoly_rat r (NeZero.pos _),
    cyclotomic_eq_minpoly_rat (root_primitive t) (NeZero.pos _)] at ht
  rw [critical hn, aeval_eq_zero_of_dvd_aeval_eq_zero ht (minpoly.aeval _ _), mul_zero]

abbrev Alg := algebraicClosure ℚ ℂ

theorem algebraic_eval (P : Polynomial ℚ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    aeval z P ∈ Alg := by
  have h : Algebra.adjoin ℚ {z} ≤ Alg.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff.mpr hz))
  exact h (Polynomial.aeval_mem_adjoin_singleton ℚ z)

theorem tate_transcendental (hπ : Transcendental ℚ (π:ℂ)) :
    Transcendental Alg tate := by
  apply Transcendental.extendScalars (R:=ℚ) Alg
  intro h
  apply hπ
  have ha : IsAlgebraic ℚ I := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Complex.I_sq]
    exact IsAlgebraic.neg isAlgebraic_one
  have hn : (2:ℂ)*I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn)
    ((show IsAlgebraic ℚ (2:ℂ) by simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2)).mul ha)
  rw [mul_right_comm]
  exact h

theorem coefficient_zero {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {p : ℕ → ℂ} (hp : ∀ n, p n ∈ Alg) (hπ : Transcendental ℚ (π:ℂ))
    (h : (∑ n ∈ S, tate^n * p n) ∈ Alg) :
    ∀ k ∈ S, p k=0 := by
  let a : ℕ → Alg := fun n => ⟨p n,hp n⟩
  let b : Alg := ⟨_,h⟩
  have he : (∑ n ∈ S, C (a n) * X^n) = C b := by
    apply (transcendental_iff_injective.mp (tate_transcendental hπ))
    rw [map_sum,aeval_C]
    change (∑ n ∈ S, aeval tate _) = ∑ n ∈ S, tate^n * p n
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, mul_comm]
    rfl
  intro k hk
  have hk0 : k≠0 := Nat.ne_zero_of_lt (show 1<k from hs _ hk)
  have him := congrArg (fun P : Polynomial Alg => P.coeff k) he
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,hk,ite_true,
    coeff_C, hk0, ite_false] at him
  exact congrArg (fun z : Alg => (z:ℂ)) him

end ChowlaMilnor
