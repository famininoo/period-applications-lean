import CM.PsiKernel
import CM.Series

/-!
# Positive-order polygamma values as Hurwitz values

We first pass between real and complex derivatives along the positive
axis. This identifies the real series computation with Mathlib's
logarithmic derivative of the complex gamma function.
-/

noncomputable section
open Filter Topology Set
namespace ChowlaMilnor.Polygamma

variable {x : ℝ}

theorem deriv_real {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : DifferentiableAt ℂ f x) (he : ∀ᶠ y : ℝ in 𝓝 x, f y = (g y:ℂ)) :
    deriv f x = ((deriv g x:ℝ):ℂ) := by
  have hg : DifferentiableAt ℝ g x := by
    apply hf.hasDerivAt.real_of_complex.differentiableAt.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp [hy]
  exact hf.hasDerivAt.comp_ofReal.unique (hg.hasDerivAt.ofReal_comp.congr_of_eventuallyEq he)

theorem gamma_ok {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n:ℂ) := by
  intro e
  rw [e,Complex.neg_re,Complex.natCast_re] at hz
  have : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith

theorem positive_gamma (hx : 0 < x) : ∀ n : ℕ, (x : ℂ) ≠ -(n:ℂ) :=
  gamma_ok (by rwa [Complex.ofReal_re])

theorem analytic_digamma (hx : 0 < x) : AnalyticAt ℂ Complex.digamma (x:ℂ) := by
  have ha : AnalyticAt ℂ Complex.Gamma (x:ℂ) := by
    refine DifferentiableOn.analyticAt (s:={z : ℂ | 0 < z.re}) (fun z hz =>
      (Complex.differentiableAt_Gamma z (gamma_ok hz)).differentiableWithinAt) ?_
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by rwa [Set.mem_ofPred_eq,Complex.ofReal_re])
  rw [Complex.digamma_def,show logDeriv Complex.Gamma =
    fun z => deriv Complex.Gamma z / Complex.Gamma z from rfl]
  exact ha.deriv.div ha (Complex.Gamma_ne_zero (positive_gamma hx))

theorem psi_real (hx : 0 < x) : Complex.digamma (x:ℂ) = (psi x:ℂ) := by
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma (fun _ => ne_of_gt (by linarith))
  have he := deriv_real (g:=Real.Gamma) (Complex.differentiableAt_Gamma _ (positive_gamma hx))
    (Filter.Eventually.of_forall Complex.Gamma_ofReal)
  rw [Complex.digamma_def,logDeriv_apply,he,Complex.Gamma_ofReal,psi,Function.comp_def,
    deriv.log hd (Real.Gamma_pos_of_pos hx).ne',Complex.ofReal_div]

theorem analytic_iterated (hx : 0 < x) (m : ℕ) :
    AnalyticAt ℂ (iteratedDeriv m Complex.digamma) (x:ℂ) := by
  induction m with
  | zero => simpa using analytic_digamma hx
  | succ m ih => rw [iteratedDeriv_succ];exact ih.deriv

theorem iterated_real (m : ℕ) (hx : 0 < x) :
    iteratedDeriv m Complex.digamma x = ((iteratedDeriv m psi x:ℝ):ℂ) := by
  induction m generalizing x with
  | zero => simpa using psi_real hx
  | succ m ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    apply deriv_real (analytic_iterated hx m).differentiableAt
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact ih hy

variable {q : ℕ} [NeZero q]

def coefficient (m : ℕ) : ℂ := (-1:ℂ)^m * (m+1).factorial

theorem at_fraction (m : ℕ) (a : Reduced q) :
    iteratedDeriv (m+1) Complex.digamma ((a.val:ℂ)/q) =
      coefficient m * value (m+2) (toUnit a) := by
  let t : ℝ := a.val / (q:ℝ)
  have ha := a.property.1
  have hq := NeZero.pos q
  have ht : 0<t := by unfold t; positivity
  have ht' : t<1 := (div_lt_one (by exact_mod_cast hq)).mpr (by exact_mod_cast a.property.2.1)
  have he : (t:ℂ) = (a.val:ℂ)/q := by simp [t]
  have hs : (series (m+2) t:ℂ) = value (m+2) (toUnit a) := by
    rw [series,Complex.ofReal_tsum,← (value_hasSum (n:=m+2) (by omega) (toUnit a)).tsum_eq]
    simp only [kernel,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_add,
      Complex.ofReal_natCast,he,val_unit,one_div]
  rw [← he,iterated_real _ ht,iterated_formula m ht ht',coefficient,← hs]
  push_cast
  rfl

end ChowlaMilnor.Polygamma
