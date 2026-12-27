import Witness.Arc
import Low.Integrable

/-!
# Explicit integral polynomials

The signs are indexed by `Fin n → Bool`. Multiplying by the product
of the variables clears the negative exponents of each signed monomial.
-/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n : ℕ} {r : ℝ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev Signs (n : ℕ) := Fin n → Bool

def mon (e : Signs n) : Poly n := ∏ i, if e i then X i ^ 2 else 1
def base (n N : ℕ) : Poly n := C (N:ℤ) * ∏ i, X i
def A (n N : ℕ) : Poly n := ∏ e : Signs n, (base n N + mon e)
def B (n N : ℕ) : Poly n := ∏ e : Signs n, (base n N - mon e)
def P (n N : ℕ) : Poly (n+1) :=
  rename Fin.succ (B n N) * X 0 + rename Fin.succ (A n N)
def Q (n N : ℕ) : Poly n := A n N * B n N

def flip (z : ℂ) (b : Bool) : ℂ := if b then z else conj z
def word (x : Space n) (e : Signs n) : ℂ := ∏ i, flip (torusPoint x i) (e i)
def head (N : ℕ) (x : Space n) : ℂ := N * ∏ i, torusPoint x i
def phase (r : ℝ) (x : Space n) (e : Signs n) : ℂ := (r:ℂ) * word x e

lemma flip_square (z : ℂ) (h : ‖z‖ = 1) (b : Bool) :
    z * flip z b = if b then z^2 else 1 := by
  cases b <;> simp [flip, sq, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]

@[simp] lemma word_norm (x : Space n) (e : Signs n) : ‖word x e‖ = 1 := by
  rw [word,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  cases e i <;> simp [flip]

@[simp] lemma phase_norm (hr : 0 ≤ r) (x : Space n) (e : Signs n) :
    ‖phase r x e‖ = r := by
  rw [phase,norm_mul,word_norm,mul_one,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hr]

@[simp] lemma head_norm (N : ℕ) (x : Space n) : ‖head N x‖ = (N:ℝ) := by
  simp [head,norm_prod]

lemma eval_base (N : ℕ) (x : Space n) : pointValue (base n N) x = head N x := by
  simp [base, pointValue, head, map_prod]

lemma eval_mon (x : Space n) (e : Signs n) :
    pointValue (mon e) x = (∏ i, torusPoint x i) * word x e := by
  unfold word pointValue mon
  rw [map_prod,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [flip_square _ (norm_torusPoint x i)]
  cases e i <;> simp

lemma eval_mon_scaled {N : ℕ} (hN : 1 < N) (x : Space n) (e : Signs n) :
    pointValue (mon e) x = head N x * phase ((N:ℝ)⁻¹) x e := by
  rw [eval_mon, head, phase,Complex.ofReal_inv,Complex.ofReal_natCast]
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

lemma eval_A {N : ℕ} (hN : 1 < N) (x : Space n) :
    pointValue (A n N) x =
    ∏ e : Signs n, head N x * (1 + phase ((N:ℝ)⁻¹) x e) := by
  unfold A pointValue
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [map_add,map_add]
  change pointValue (base n N) x + pointValue (mon e) x = _
  rw [eval_base, eval_mon_scaled hN,mul_add,mul_one]

lemma eval_B {N : ℕ} (hN : 1 < N) (x : Space n) :
    pointValue (B n N) x =
    ∏ e : Signs n, head N x * (1 - phase ((N:ℝ)⁻¹) x e) := by
  unfold B pointValue
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [map_sub,map_sub]
  change pointValue (base n N) x - pointValue (mon e) x = _
  rw [eval_base, eval_mon_scaled hN,mul_sub,mul_one]

lemma radius_lt {N : ℕ} (hN : 1 < N) : (N:ℝ)⁻¹ < 1 := by
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)

lemma phase_lt {N : ℕ} (hN : 1 < N) (x : Space n) (e : Signs n) :
    ‖phase ((N:ℝ)⁻¹) x e‖ < 1 := by
  rw [phase_norm (by positivity)]
  exact radius_lt hN

lemma head_ne {N : ℕ} (hN : 1 < N) (x : Space n) : head N x ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [head_norm]
  exact_mod_cast (show N ≠ 0 by omega)

lemma pos_ne {N : ℕ} (hN : 1 < N) (x : Space n) (e : Signs n) :
    1 + phase ((N:ℝ)⁻¹) x e ≠ 0 := by
  intro h
  have ht := phase_lt hN x e
  rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at ht
  exact lt_irrefl _ ht

lemma neg_ne {N : ℕ} (hN : 1 < N) (x : Space n) (e : Signs n) :
    1 - phase ((N:ℝ)⁻¹) x e ≠ 0 := by
  intro h
  have ht := phase_lt hN x e
  rw [← sub_eq_zero.mp h,norm_one] at ht
  exact lt_irrefl _ ht

lemma A_ne {N : ℕ} (hN : 1 < N) (x : Space n) :
    pointValue (A n N) x ≠ 0 := by
  rw [eval_A hN]
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => mul_ne_zero (head_ne hN x) (pos_ne hN x e))

lemma B_ne {N : ℕ} (hN : 1 < N) (x : Space n) :
    pointValue (B n N) x ≠ 0 := by
  rw [eval_B hN]
  exact Finset.prod_ne_zero_iff.mpr (fun e _ => mul_ne_zero (head_ne hN x) (neg_ne hN x e))

def gap (N : ℕ) (x : Space n) := sample (A n N) x - sample (B n N) x

lemma gap_eq {N : ℕ} (hN : 1 < N) (x : Space n) :
    gap N x =
    ∑ e : Signs n, (log ‖1 + phase ((N:ℝ)⁻¹) x e‖ - log ‖1 - phase ((N:ℝ)⁻¹) x e‖) := by
  rw [gap,sample,sample,eval_A hN,eval_B hN,norm_prod,norm_prod,
      Real.log_prod (fun e _ => norm_ne_zero_iff.mpr
        (mul_ne_zero (head_ne hN x) (pos_ne hN x e))),
      Real.log_prod (fun e _ => norm_ne_zero_iff.mpr
        (mul_ne_zero (head_ne hN x) (neg_ne hN x e))),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [norm_mul,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (head_ne hN x)) (norm_ne_zero_iff.mpr (pos_ne hN x e)),
      Real.log_mul (norm_ne_zero_iff.mpr (head_ne hN x)) (norm_ne_zero_iff.mpr (neg_ne hN x e))]
  ring

lemma eval_Q (N : ℕ) (x : Space n) :
    pointValue (Q n N) x = pointValue (A n N) x * pointValue (B n N) x := by
  unfold pointValue Q
  rw [map_mul,map_mul]

lemma eval_P (N : ℕ) (x : Space n) (y : ℂ) :
    eval (Fin.cons y (torusPoint x)) ((P n N).map (Int.castRingHom ℂ)) =
      pointValue (B n N) x*y + pointValue (A n N) x := by
  have e : (Fin.cons y (torusPoint x)) ∘ Fin.succ = torusPoint x := by
    funext i
    exact Fin.cons_succ _ _ _
  unfold P pointValue
  rw [map_add,map_mul,map_X,map_rename,map_rename,map_add,map_mul,
      eval_rename,eval_rename,eval_X, e,Fin.cons_zero]

lemma P_ne {N : ℕ} (hN : 1 < N) (n : ℕ) : P n N ≠ 0 := by
  intro h
  have he := eval_P N (0:Space n) 0
  rw [h,map_zero,map_zero,mul_zero,zero_add] at he
  exact A_ne hN _ he.symm

lemma Q_ne {N : ℕ} (hN : 1 < N) (n : ℕ) : Q n N ≠ 0 := by
  intro h
  have he := eval_Q N (0:Space n)
  rw [h,pointValue,map_zero,map_zero] at he
  exact mul_ne_zero (A_ne hN _) (B_ne hN _) he.symm


lemma slice_P (N : ℕ) (x : Space n) :
    slice (P n N) (torusPoint x) =
      Polynomial.C (pointValue (B n N) x)*Polynomial.X + Polynomial.C (pointValue (A n N) x) := by
  apply Polynomial.funext
  intro y
  rw [slice_eval,eval_P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_C,Polynomial.eval_X]

lemma gap_point {N : ℕ} (hN : 1 < N) (x : Space n) :
    2 * inner (P n N) x - sample (Q n N) x = |gap N x| := by
  have ha := norm_pos_iff.mpr (A_ne hN x)
  have hb := norm_pos_iff.mpr (B_ne hN x)
  unfold Boyd.Low.inner gap sample
  rw [slice_P,Polynomial.mahlerMeasure_C_mul_X_add_C (B_ne hN x),eval_Q,norm_mul,
     Real.log_mul ha.ne' hb.ne']
  rcases le_total ‖pointValue (B n N) x‖ ‖pointValue (A n N) x‖ with h | h
  · rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb h))]
    ring
  · rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha h))]
    ring

theorem gap_integral {N : ℕ} (hN : 1 < N) (n : ℕ) :
    2 * logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) -
      logMahlerMeasure ((Q n N).map (Int.castRingHom ℂ)) =
        ∫ x : Space n, |gap N x| ∂box n := by
  have ⟨hi, hp⟩ := Boyd.Low.jensen (P n N)
  rw [hp]
  change 2 * (∫ x, inner (P n N) x ∂box n) - (∫ x, sample (Q n N) x ∂box n) = _
  rw [← integral_const_mul,← integral_sub (hi.const_mul (2:ℝ)) (Boyd.Low.integrable (Q n N))]
  simp_rw [gap_point hN]

end Witness
