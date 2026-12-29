import CM.Series
import Power.Presentation
import Mathlib.Analysis.PSeries

/-!
# A rational cube integral for every rational Hurwitz argument in (0,1]

The integrand is singular at the corner (1,...,1). We integrate
the nonnegative geometric expansion using the summability of its
explicit integrals. Positivity of the resulting integral proves
absolute integrability, since Lean's Bochner integral is zero outside
the integrable case.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box moment prod_bound)
open MeasureTheory Set
namespace ChowlaMilnor.Hypercube

def H (k q a : ℕ) : ℂ := HurwitzZeta.hurwitzZeta (((a:ℝ)/q:ℝ) : UnitAddCircle) k

def realTerm (k q a m : ℕ) : ℝ := (q:ℝ)^k * (1 / ((q:ℝ) * m + a)^k)
def sumReal (k q a : ℕ) : ℝ := ∑' m, realTerm k q a m

variable {k q a : ℕ} [NeZero q]

lemma terms (hk : 2 ≤ k) (a : ℕ) : Summable (realTerm k q a) := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < k from hk)
  have hi : Function.Injective (fun m : ℕ => q*m + a) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_right_cancel h)
  unfold realTerm
  simpa using (hs.comp_injective hi).mul_left ((q:ℝ)^k)

lemma sum_pos (hk : 2 ≤ k) (a : ℕ) : 0 < sumReal k q a := by
  have hq := NeZero.pos q
  exact (terms hk a).tsum_pos (fun i => by unfold realTerm;positivity) 1
    (by unfold realTerm;positivity)

lemma sum_eq (hk : 2 ≤ k) (ha : a ≤ q) : (sumReal k q a:ℂ) = H k q a := by
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hr : 1 < (k:ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1<k from hk)
  have hu : (a:ℝ)/q ∈ Set.Icc 0 1 :=
    ⟨by positivity,(div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast ha)⟩
  rw [sumReal,Complex.ofReal_tsum]
  apply HasSum.tsum_eq
  refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hu hr).congr_fun fun m => ?_
  rw [Complex.cpow_natCast,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  unfold realTerm
  push_cast
  conv_rhs => rw [← mul_div_cancel_right₀ (m:ℂ) hq,← add_div,div_pow,div_div_eq_mul_div,
    mul_comm (m:ℂ),one_mul]
  rw [← div_eq_mul_one_div]

def term (q a m : ℕ) (x : Fin k → ℝ) : ℝ :=
  (q:ℝ)^k * (∏ i, x i)^(q*m + (a-1))

def kernel (q a : ℕ) (x : Fin k → ℝ) : ℝ :=
  (q:ℝ)^k * (∏ i, x i)^(a-1) / (1-(∏ i, x i)^q)

omit [NeZero q] in
lemma expansion {x : Fin k → ℝ} (hx : x ∈ Box k) :
    ∑' m, term q a m x = kernel q a x := by
  let t := ∏ i, x i
  have ht : 0 ≤ t := Finset.prod_nonneg (fun i _ => hx.1 i)
  have hl : t^q ≤ 1 := pow_le_one₀ ht ((le_abs_self _).trans (prod_bound hx))
  have hg : ∑' m : ℕ, (t^q)^m = (1-t^q)⁻¹ := by
    rcases hl.eq_or_lt with he|he
    · rw [tsum_eq_zero_of_not_summable,he,sub_self,inv_zero]
      rw [summable_geometric_iff_norm_lt_one,he,norm_one]
      exact lt_irrefl _
    · exact tsum_geometric_of_lt_one (pow_nonneg ht _) he
  have he (m : ℕ) : term q a m x = (q:ℝ)^k * t^(a-1) * (t^q)^m := by
    change _ * t^_ = _
    rw [pow_add,pow_mul,mul_assoc,mul_comm ((t^q)^m)]
  simp_rw [he]
  rw [tsum_mul_left,hg,kernel,div_eq_mul_inv]

omit [NeZero q] in
lemma moment_term (ha : 1 ≤ a) (m : ℕ) :
    ∫ x in Box k, term q a m x = realTerm k q a m := by
  unfold term realTerm
  rw [integral_const_mul,moment,div_pow,one_pow]
  congr 3
  rw [← Nat.cast_add_one, Nat.add_assoc (q*m), Nat.sub_add_cancel ha]
  push_cast
  rfl

lemma total (hk : 2 ≤ k) (ha : 1 ≤ a) :
    ∫ x in Box k, kernel q a x = sumReal k q a := by
  have hn (m : ℕ) : ∫ x in Box k, ‖term q a m x‖ = realTerm k q a m := by
    rw [← moment_term ha]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hp : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx.1 i)
    dsimp only [term]
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (by positivity) (pow_nonneg hp _)
  have hs : Summable (fun m => ∫ x in Box k, ‖term q a m x‖) := by
    simp only [hn];exact terms hk a
  have hi (m : ℕ) : IntegrableOn (term q a m) (Box k) :=
    ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc (by unfold term;fun_prop)
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [moment_term ha] at he
  refine Eq.trans ?_ he.symm
  exact setIntegral_congr_fun measurableSet_Icc (fun _ hx => (expansion hx).symm)

end ChowlaMilnor.Hypercube
