import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The two Fourier components of a residue-class Dirichlet series

The critical component is a power of the Tate period times the evaluation of
one rational polynomial at the corresponding primitive root of unity.
-/

noncomputable section
namespace ChowlaMilnor
open Complex ZMod HurwitzZeta Polynomial Finset
open scoped Real

variable {q : ℕ} [NeZero q]

/-- The contribution of a single residue class, including the factor q⁻ⁿ. -/
def residue (n : ℕ) (a : ZMod q) : ℂ :=
  ((q : ℂ)^n)⁻¹ * hurwitzZeta (toAddCircle a) n

def expo (n : ℕ) (j : ZMod q) : ℂ := expZeta (toAddCircle (-j)) n

def tate : ℂ := 2 * (π : ℂ) * I

def bernCoeff (n : ℕ) (j : ZMod q) : ℚ :=
  -((Polynomial.bernoulli n).eval (((-j).val : ℚ) / q)) / n.factorial

lemma residue_fourier {n : ℕ} (hn : 2 ≤ n) (a : ZMod q) :
    residue n a = (q : ℂ)⁻¹ * ∑ j : ZMod q, stdAddChar (a*j) * expo n j := by
  let f : ZMod q → ℂ := fun j => if j=a then 1 else 0
  have hf : LFunction f n = residue n a := by
    simp [LFunction, f, residue, Complex.cpow_neg, Complex.cpow_natCast]
  have hn1 : (n : ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  have e := LFunction_dft (𝓕⁻ f) (Or.inr hn1)
  rw [dft.apply_symm_apply] at e
  rw [← hf, e, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [invDFT_apply]
  simp [f,smul_eq_mul, expo, mul_assoc]

omit [NeZero q] in
lemma bern_rewrite (n : ℕ) (j : ZMod q) :
    (bernCoeff n j : ℂ) =
    -((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval
      ((((-j).val : ℝ) / q : ℝ) : ℂ) / n.factorial := by
  have h : ((((-j).val : ℝ) / q : ℝ) : ℂ) =
      algebraMap ℚ ℂ (((-j).val : ℚ) / q) := by
    simp only [ofReal_div, ofReal_natCast, map_div₀, map_natCast]
  rw [h, Polynomial.eval_map_apply, bernCoeff]
  push_cast
  rfl

/-- Fourier series of the Bernoulli polynomial, both parities. -/
theorem reflection {n : ℕ} (hn : 2 ≤ n) (j : ZMod q) :
    expo n j + (-1 : ℂ)^n * expo n (-j) = tate^n * (bernCoeff n j : ℂ) := by
  let x : ℝ := (-j).val / q
  have hx : x ∈ Set.Icc 0 1 := by
    exact ⟨by unfold x; positivity,
      (div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast (-j).val_lt.le)⟩
  rw [expo, expo, map_neg toAddCircle (-j), toAddCircle_apply, bern_rewrite]
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=2*k by omega, pow_mul, show (-1:ℂ)^2=1 by norm_num, one_pow, one_mul]
    have h := cosZeta_two_mul_nat (k:=k) (by omega) hx
    rw [cosZeta_eq] at h
    push_cast
    rw [(div_eq_iff (by norm_num : (2:ℂ)≠0)).mp h, tate, mul_pow (2*(π:ℂ)) I,
      show I^(2*k)=(-1:ℂ)^k by rw [pow_mul,I_sq]]
    unfold x
    push_cast
    ring
  · rw [hk, pow_succ, pow_mul, show (-1:ℂ)^2=1 by norm_num, one_pow, one_mul, neg_one_mul,
      ← sub_eq_add_neg]
    have h := sinZeta_two_mul_nat_add_one (k:=k) (by omega) hx
    rw [sinZeta_eq] at h
    push_cast
    rw [(div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ)≠0) I_ne_zero)).mp h,
      tate, mul_pow (2*(π:ℂ)) I, show I^(2*k+1)=(-1:ℂ)^k * I by rw [pow_succ,pow_mul,I_sq]]
    unfold x
    push_cast
    ring

theorem root_primitive (u : (ZMod q)ˣ) :
    IsPrimitiveRoot (stdAddChar (u : ZMod q)) q := by
  rw [stdAddChar_apply, toCircle_apply, mul_div_assoc]
  exact Complex.isPrimitiveRoot_exp_of_coprime _ _ (NeZero.ne q) (ZMod.val_coe_unit_coprime u)

theorem root_power (a b : ZMod q) :
    stdAddChar a ^ b.val = stdAddChar (b*a) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem root_algebraic (a : ZMod q) : IsAlgebraic ℚ (stdAddChar a) := by
  apply IsAlgebraic.of_pow (NeZero.pos q)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  simp [isAlgebraic_one]

/-- Coefficients lie in ℚ, independently of the shift parameter. -/
def kernel (n : ℕ) (a : ZMod q) : Polynomial ℚ :=
  C (q : ℚ)⁻¹ * ∑ j : ZMod q, C (bernCoeff n j) * X^(a*j).val

theorem kernel_eval (n : ℕ) (a t : ZMod q) :
    aeval (stdAddChar t) (kernel n a) =
      (q:ℂ)⁻¹ * ∑ j : ZMod q, stdAddChar (a*t*j) * (bernCoeff n j : ℂ) := by
  simp only [kernel,map_mul,map_sum,map_pow,aeval_C,aeval_X,map_inv₀,map_natCast,root_power]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show a*j*t = a*t*j by ring,mul_comm]
  rfl

theorem reflected_residue {n : ℕ} (hn : 2 ≤ n) (a t : ZMod q) :
    residue n (a*t) + (-1:ℂ)^n * residue n (-(a*t)) =
      tate^n * aeval (stdAddChar t) (kernel n a) := by
  rw [residue_fourier hn, residue_fourier hn, kernel_eval]
  have h := Equiv.sum_comp (Equiv.neg (ZMod q))
    (fun j => stdAddChar (-(a*t)*j) * expo n j)
  simp only [Equiv.neg_apply, neg_mul_neg] at h
  rw [← h, mul_left_comm ((-1:ℂ)^n), ← mul_add, mul_left_comm (tate^n)]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm ((-1:ℂ)^n), ← mul_add, reflection hn, mul_left_comm]

end ChowlaMilnor
