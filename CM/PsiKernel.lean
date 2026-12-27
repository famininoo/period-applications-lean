import CM.PsiSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Termwise differentiation of the digamma series
-/

noncomputable section
open Filter Topology Set Finset
namespace ChowlaMilnor.Polygamma

def kernel (k n : ℕ) (x : ℝ) := (((n:ℝ)+x)^k)⁻¹
def series (k : ℕ) (x : ℝ) := ∑' n, kernel k n x

theorem kernel_nonneg (k n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ kernel k n x := by
  unfold kernel
  positivity

theorem kernel_anti (k n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    kernel k n y ≤ kernel k n x := by
  unfold kernel
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem kernel_summable {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    Summable (fun n => kernel k n x) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => kernel_nonneg _ _ hx) ?_
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1<k)))
  intro n
  rw [one_div]
  unfold kernel
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem kernel_deriv (k n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kernel k n) (-(k:ℝ) * kernel (k+1) n x) x := by
  have h := (hasDerivAt_zpow (-(k:ℤ)) ((n:ℝ)+x) (Or.inl (by positivity))).comp x
    ((hasDerivAt_id' x).const_add (n:ℝ))
  simpa only [Function.comp_def,show -(k:ℤ)-1=-(↑(k+1:ℕ):ℤ) by omega,
    zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast,mul_one,kernel] using! h

theorem delta_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (delta n) (-(kernel 2 n x)) x := by
  have h := (kernel_deriv 1 n hx).sub_const ((n:ℝ)+1)⁻¹
  simpa only [kernel,pow_one,Nat.cast_one,neg_one_mul,delta] using! h

theorem series_deriv {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (series k) (-(k:ℝ) * series (k+1) x) x := by
  have h0 : 0 < x/2 := by linarith
  have h1 : x ∈ Ioi (x/2) := by rw [Set.mem_Ioi]; linarith
  unfold series
  rw [← tsum_mul_left]
  apply hasDerivAt_tsum_of_isPreconnected
    (g:=kernel k) (g':=fun n y => -(k:ℝ) * kernel (k+1) n y)
    ((kernel_summable (k:=k+1) (by omega) h0).mul_left (k:ℝ)) isOpen_Ioi isPreconnected_Ioi
    (fun n _ hy => kernel_deriv k n (h0.trans hy)) _ h1 (kernel_summable hk hx) h1
  intro n y hy
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg k),
    abs_of_nonneg (kernel_nonneg _ _ (h0.trans hy))]
  exact mul_le_mul_of_nonneg_left (kernel_anti _ _ h0 (le_of_lt hy)) (Nat.cast_nonneg _)

theorem psi_deriv {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt psi (series 2 x) x := by
  have h2 : 0 < x/2 := by linarith
  have h3 : x ∈ Ioi (x/2) := by rw [Set.mem_Ioi]; linarith
  have hs : HasDerivAt (fun y => ∑' n, delta n y) (∑' n, -kernel 2 n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected
      (g:=delta) (g':=fun n y => -kernel 2 n y)
      (kernel_summable (k:=2) (by decide) h2) isOpen_Ioi isPreconnected_Ioi
      (fun n _ hy => delta_deriv n (h2.trans hy)) _ h3 (digamma_series h0 h1).summable h3
    intro n y hy
    rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (kernel_nonneg _ _ (h2.trans hy))]
    exact kernel_anti _ _ h2 (le_of_lt hy)
  have he : psi =ᶠ[𝓝 x] (fun y => psi 1 - ∑' n, delta n y) := by
    filter_upwards [eventually_gt_nhds h0,eventually_lt_nhds h1] with y hy hy'
    rw [(digamma_series hy hy').tsum_eq,sub_sub_cancel]
  have ht := hs.const_sub (psi 1)
  rw [tsum_neg,neg_neg] at ht
  exact ht.congr_of_eventuallyEq he

theorem iterated_formula (m : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    iteratedDeriv (m+1) psi x = (-1:ℝ)^m * (m+1).factorial * series (m+2) x := by
  induction m generalizing x with
  | zero => simpa [iteratedDeriv_succ] using (psi_deriv h0 h1).deriv
  | succ m ih =>
    have he : iteratedDeriv (m+1) psi =ᶠ[𝓝 x]
        (fun y => (-1:ℝ)^m * (m+1).factorial * series (m+2) y) := by
      filter_upwards [eventually_gt_nhds h0,eventually_lt_nhds h1] with y hy hy'
      exact ih hy hy'
    rw [iteratedDeriv_succ,he.deriv_eq,
      ((series_deriv (k:=m+2) (by omega) h0).const_mul _).deriv,pow_succ,
      Nat.factorial_succ (m+1)]
    push_cast
    ring

end ChowlaMilnor.Polygamma
