import Witness.Arc

/-!
# The first term controls the sign

The error series is dominated pointwise by a geometric series times the
first summand. This proof uses no integrability near the zero set.
-/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n : ℕ} {r : ℝ}

def term (r : ℝ) (j : ℕ) (x : Space n) : ℝ :=
  2^(n+1) * (r^odd j / odd j) * ∏ i, mode j (x i)

def wterm (r : ℝ) (j : ℕ) (x : Space n) : ℝ :=
  2^(n+1) * (r^odd j / odd j) * ∏ i, weighted j (x i)

def signature (x : Space n) : ℝ := ∏ i, mark (x i)

lemma wterm_eq (r : ℝ) (j : ℕ) (x : Space n) :
    wterm r j x = signature x * term r j x := by
  unfold wterm term signature weighted
  rw [Finset.prod_mul_distrib]
  ring

@[simp] lemma abs_signature (x : Space n) : |signature x| = 1 := by
  simp [signature, Finset.abs_prod]

lemma wterm_zero (r : ℝ) (x : Space n) :
    wterm r 0 x = 2^(n+1) * r * ∏ i, |cos (angle (x i))| := by
  simp [wterm,odd]

lemma zero_wterm_nn (hr : 0 ≤ r) (x : Space n) : 0 ≤ wterm r 0 x := by
  rw [wterm_zero]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

lemma coeff_bound (hr : 0 ≤ r) (h : (2:ℝ)^n*r ≤ 1/2) (j : ℕ) :
    (r^odd j / (odd j:ℝ)) * (odd j:ℝ)^n ≤ r * (1/4)^j := by
  have hlo : 1 ≤ (odd j:ℝ) := by
    exact_mod_cast (show 1 ≤ odd j from odd_pos j)
  have hhi : (odd j:ℝ) ≤ (2:ℝ)^(2*j) := by
    exact_mod_cast (show odd j ≤ 2^(2*j) from Nat.lt_two_pow_self)
  have htwo : ((2:ℝ)^n*r)^2 ≤ (1/4:ℝ) := by
    calc
      _ ≤ ((1:ℝ)/2)^2 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by norm_num
  calc
    _ ≤ r ^ odd j * ((2:ℝ)^(2*j))^n :=
      mul_le_mul (div_le_self (by positivity) hlo)
        (pow_le_pow_left₀ (by positivity) hhi _) (by positivity) (by positivity)
    _ = r * (((2:ℝ)^n*r)^2)^j := by
      rw [← pow_mul ((2:ℝ)^n*r), mul_pow, ← pow_mul (2:ℝ) (2*j), Nat.mul_comm (2*j) n,
          pow_mul (2:ℝ) n, odd, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htwo _) hr

lemma wterm_bound (hr : 0 ≤ r) (h : (2:ℝ)^n*r ≤ 1/2) (j : ℕ) (x : Space n) :
    |wterm r j x| ≤ wterm r 0 x * (1/4)^j := by
  have hj := odd_real j
  rw [wterm, wterm_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤
      (2:ℝ)^(n+1) * (r^odd j / odd j)), Finset.abs_prod]
  calc
    _ ≤ 2^(n+1) * (r^odd j / (odd j:ℝ)) *
        ∏ i, ((odd j:ℝ)*|cos (angle (x i))|) :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun _ _ => weighted_bound _ _)) (by positivity)
    _ = 2^(n+1) * (∏ i, |cos (angle (x i))|) *
        ((r^odd j / (odd j:ℝ)) * (odd j:ℝ)^n) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
      ring
    _ ≤ 2^(n+1) * (∏ i, |cos (angle (x i))|) * (r * (1/4)^j) :=
      mul_le_mul_of_nonneg_left (coeff_bound hr h j)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
    _ = _ := by ring

lemma signature_nonneg (hr : 0 ≤ r) (h : (2:ℝ)^n*r ≤ 1/2)
    (x : Space n) {a : ℝ} (ha : HasSum (fun j => wterm r j x) a) :
    0 ≤ a := by
  have hp := zero_wterm_nn hr x
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (-wterm r 0 x * (1/4))
  have f := (hasSum_nat_add_iff' 1).mpr ha
  simp only [Finset.sum_range_one] at f
  have hle : ∀ j, (-wterm r 0 x * (1/4)) * (1/4)^j ≤ wterm r (j+1) x := by
    intro j
    have hlow := (abs_le.mp (wterm_bound hr h (j+1) x)).1
    rw [pow_succ] at hlow
    linarith
  have ht := hasSum_le hle g f
  norm_num at ht
  linarith

theorem absolute_sum (hr : 0 ≤ r) (h : (2:ℝ)^n*r ≤ 1/2)
    (x : Space n) {a : ℝ} (ha : HasSum (fun j => term r j x) a) :
    HasSum (fun j => wterm r j x) |a| := by
  have hw : HasSum (fun j => wterm r j x) (signature x * a) := by
    simp_rw [wterm_eq]
    exact ha.mul_left _
  have he : signature x * a = |a| := by
    calc
      _ = |signature x * a| := (abs_of_nonneg (signature_nonneg hr h x hw)).symm
      _ = _ := by rw [abs_mul,abs_signature,one_mul]
  rwa [he] at hw

end Witness
