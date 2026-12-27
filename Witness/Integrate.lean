import Witness.Fourier

/-! # Termwise integration of the absolute logarithmic gap -/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n : ℕ} {r : ℝ}

lemma radius_bound {N : ℕ} (hN : 2^(n+1) ≤ N) :
    (2:ℝ)^n*(N:ℝ)⁻¹ ≤ 1/2 := by
  have h : (2:ℝ)^(n+1) ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by positivity) h
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)).mpr
  rw [one_mul, ← pow_succ]
  exact h

lemma N_gt_one {N : ℕ} (hN : 2^(n+1) ≤ N) : 1 < N :=
  lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hN

lemma absolute_expansion {N : ℕ} (hN : 2^(n+1) ≤ N) (x : Space n) :
    HasSum (fun j => wterm ((N:ℝ)⁻¹) j x) |gap N x| :=
  absolute_sum (by positivity) (radius_bound hN) x (expansion (N_gt_one hN) x)

lemma zero_wterm_le (hr : 0 ≤ r) (x : Space n) : wterm r 0 x ≤ 2^(n+1)*r := by
  rw [wterm_zero]
  apply mul_le_of_le_one_right (by positivity)
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

lemma wterm_integral (r : ℝ) (j : ℕ) (n : ℕ) :
    (∫ x : Space n, wterm r j x ∂box n) =
      (2:ℝ)^(2*n+1)/π^n * ((-1:ℝ)^(j*n)*r^(2*j+1)/(2*(j:ℝ)+1)^(n+1)) := by
  rw [box_pi]
  unfold wterm
  rw [integral_const_mul, integral_fintype_prod_eq_pow, Fintype.card_fin, weighted_integral]
  unfold odd
  push_cast
  rw [div_pow, mul_pow, mul_pow, ← pow_mul (-1:ℝ), pow_succ (2*(j:ℝ)+1),
      pow_succ (2:ℝ),pow_succ (2:ℝ),pow_mul (2:ℝ) 2 n]
  rw [show ((2:ℝ)^2)^n = ((2:ℝ)^n)^2 by rw [← pow_mul,← pow_mul,Nat.mul_comm 2]]
  field_simp

theorem exact_integral {N : ℕ} (hN : 2^(n+1) ≤ N) :
    (∫ x : Space n, |gap N x| ∂box n) =
      (2:ℝ)^(2*n+1)/π^n *
        ∑' j : ℕ, (-1:ℝ)^(j*n)*((N:ℝ)⁻¹)^(2*j+1)/(2*(j:ℝ)+1)^(n+1) := by
  let r := (N:ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  let _ : IsFiniteMeasure (box n) := by rw [box_pi]; infer_instance
  have hlim : HasSum (fun j => ∫ x : Space n, wterm r j x ∂box n)
      (∫ x : Space n, |gap N x| ∂box n) := by
    refine hasSum_integral_of_dominated_convergence
      (fun j (_ : Space n) => (2^(n+1)*r)*(1/4)^j)
      (fun j => ?_) (fun j => .of_forall fun x => ?_)
      (.of_forall fun x => (summable_geometric_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _)
      (integrable_const _) (.of_forall fun x => absolute_expansion hN x)
    · apply Measurable.aestronglyMeasurable
      unfold wterm
      fun_prop
    · rw [Real.norm_eq_abs]
      exact (wterm_bound hr (radius_bound hN) j x).trans
        (mul_le_mul_of_nonneg_right (zero_wterm_le hr x) (by positivity))
  simp_rw [wterm_integral] at hlim
  rw [← hlim.tsum_eq,tsum_mul_left]
end Witness
