import Low.Jensen
import Strict.Catalan
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum

noncomputable section
namespace Witness
open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

/-!
The angular variable is normalized to [0,1]. Our sign is +1 at a zero of
the first cosine. Every odd harmonic also vanishes there.
-/

def odd (j : ℕ) : ℕ := 2*j+1

lemma odd_pos (j : ℕ) : 0 < odd j := by unfold odd; omega
lemma odd_real (j : ℕ) : 0 < (odd j : ℝ) := by exact_mod_cast odd_pos j

private lemma abs_sin_nat_mul (a : ℝ) (n : ℕ) :
    |sin (n*a)| ≤ (n:ℝ) * |sin a| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

lemma cos_odd_bound (x : ℝ) (j : ℕ) :
    |cos (odd j*x)| ≤ (odd j:ℝ) * |cos x| := by
  have h := abs_sin_nat_mul (π/2-x) (odd j)
  rw [Real.sin_pi_div_two_sub,
      show ((odd j : ℝ)) * (π/2-x) = π/2 - (odd j:ℝ)*x + j*π by
        unfold odd; push_cast; ring,
      Real.sin_add_nat_mul_pi,Real.sin_pi_div_two_sub,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  exact h

def angle (x : ℝ) := 2*π*x
def mode (j : ℕ) (x : ℝ) := cos (odd j*angle x)
def mark (x : ℝ) := if 0 ≤ cos (angle x) then (1:ℝ) else -1
def weighted (j : ℕ) (x : ℝ) := mark x * mode j x

@[simp] lemma mark_abs (x : ℝ) : |mark x| = 1 := by
  unfold mark
  split <;> simp

@[simp] lemma weighted_abs (j : ℕ) (x : ℝ) :
    |weighted j x| = |mode j x| := by
  rw [weighted,abs_mul,mark_abs,one_mul]

@[simp] lemma mode_zero (x : ℝ) : mode 0 x = cos (angle x) := by simp [mode,odd]

@[simp] lemma weighted_zero (x : ℝ) : weighted 0 x = |cos (angle x)| := by
  rw [weighted,mode_zero,mark]
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

lemma weighted_le_one (j : ℕ) (x : ℝ) : |weighted j x| ≤ 1 := by
  rw [weighted_abs]
  exact abs_cos_le_one _

lemma weighted_bound (j : ℕ) (x : ℝ) :
    |weighted j x| ≤ (odd j:ℝ)*|cos (angle x)| := by
  rw [weighted_abs]
  exact cos_odd_bound _ _

@[fun_prop] lemma weighted_measurable (j : ℕ) : Measurable (weighted j) := by
  unfold weighted mode mark angle
  apply Measurable.mul
  · exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  · fun_prop

lemma weighted_int (j : ℕ) (a b : ℝ) : IntervalIntegrable (weighted j) volume a b := by
  rw [intervalIntegrable_iff]
  apply (integrableOn_const (C := (1:ℝ)) (by simp)).mono'
  · exact (weighted_measurable j).aestronglyMeasurable
  · exact .of_forall fun x => by simpa only [Real.norm_eq_abs] using weighted_le_one j x

lemma weighted_plus (j : ℕ) (x : ℝ) (h : 0 ≤ cos (angle x)) :
    weighted j x = mode j x := by simp [weighted,mark,h]

lemma weighted_minus (j : ℕ) (x : ℝ) (h : cos (angle x) ≤ 0) :
    weighted j x = -mode j x := by
  rcases h.eq_or_lt with he|hl
  · have h₁ := cos_odd_bound (angle x) j
    rw [he,abs_zero,mul_zero] at h₁
    have ht : mode j x = 0 := abs_nonpos_iff.mp h₁
    simp [weighted,ht]
  · simp [weighted,mark,not_le.mpr hl]

lemma mode_integral (j : ℕ) (a b : ℝ) :
    (∫ x in a..b, mode j x) =
      (sin ((odd j:ℝ)*(2*π)*b) - sin ((odd j:ℝ)*(2*π)*a)) / ((odd j:ℝ)*(2*π)) := by
  have hj := odd_real j
  unfold mode angle
  simp_rw [← mul_assoc (odd j:ℝ) (2*π)]
  rw [intervalIntegral.integral_comp_mul_left cos (by positivity), integral_cos,
      smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem weighted_integral (j : ℕ) :
    (∫ x, weighted j x ∂Boyd.Low.segment) = 2*(-1:ℝ)^j / ((odd j:ℝ)*π) := by
  have h1 : (∫ x in (0:ℝ)..1/4, weighted j x) = ∫ x in (0:ℝ)..1/4, mode j x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
    intro x hx
    apply weighted_plus
    apply cos_nonneg_of_mem_Icc
    rcases hx with ⟨hx,hy⟩
    unfold angle
    constructor <;> nlinarith [Real.pi_pos]
  have h2 : (∫ x in (1:ℝ)/4..3/4, weighted j x) =
      -(∫ x in (1:ℝ)/4..3/4, mode j x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 3/4)]
    intro x hx
    apply weighted_minus
    apply cos_nonpos_of_pi_div_two_le_of_le
    all_goals
      rcases hx with ⟨hx,hy⟩
      unfold angle
      nlinarith [Real.pi_pos]
  have h3 : (∫ x in (3:ℝ)/4..1, weighted j x) =
      ∫ x in (3:ℝ)/4..1, mode j x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (3:ℝ)/4 ≤ 1)]
    intro x hx
    apply weighted_plus
    rw [← cos_sub_two_pi]
    apply cos_nonneg_of_mem_Icc
    rcases hx with ⟨hx,hy⟩
    unfold angle
    constructor <;> nlinarith [Real.pi_pos]
  have hq : sin ((odd j:ℝ)*(2*π)*(1/4)) = (-1:ℝ)^j := by
    rw [show (odd j:ℝ)*(2*π)*(1/4) = π/2+j*π by unfold odd; push_cast; ring,
        sin_add_nat_mul_pi,sin_pi_div_two,mul_one]
  have ht : sin ((odd j:ℝ)*(2*π)*(3/4)) = -(-1:ℝ)^j := by
    rw [show (odd j:ℝ)*(2*π)*(3/4) = π/2+((3*j+1:ℕ):ℝ)*π by unfold odd; push_cast; ring,
        sin_add_nat_mul_pi,sin_pi_div_two,mul_one,pow_succ,pow_mul]
    norm_num
  have hf : sin ((odd j:ℝ)*(2*π)*1) = 0 := by
    rw [show (odd j:ℝ)*(2*π)*1 = ((2*odd j:ℕ):ℝ)*π by push_cast; ring,
        sin_nat_mul_pi]
  unfold Boyd.Low.segment
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    ← intervalIntegral.integral_add_adjacent_intervals (weighted_int j 0 (1/4))
      (weighted_int j (1/4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (weighted_int j (1/4) (3/4))
      (weighted_int j (3/4) 1),
    h1,h2,h3,mode_integral,mode_integral,mode_integral,hq,ht,hf,mul_zero,sin_zero]
  ring
end Witness
