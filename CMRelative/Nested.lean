import CMRelative.Blocks
import Power.Presentation

/-!
# Rational integral for multiple zeta values

All exceptional faces of the closed cube are null. In the open cube
we sum the geometric series. The summable integrated norms are just
the positive defining series for the admissible index.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box)
open MeasureTheory
namespace ChowlaMilnor.Multiple

variable {s : List ℕ}

lemma open_box_ae (k : ℕ) : ∀ᵐ x ∂(volume.restrict (Box k)), ∀ i, 0 < x i ∧ x i < 1 := by
  let S := Set.pi Set.univ (fun _ : Fin k => Set.Ioo (0:ℝ) 1)
  have he : S =ᵐ[volume] Box k := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  rw [← Measure.restrict_congr_set he]
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem (μ:=volume) hs] with x hx
  exact fun i => hx i (Set.mem_univ _)

theorem total_nested (hs : Admissible s) : ∫ x in Box s.sum, expression s x = mzv s := by
  have hn (m : Inc s.length) : ∫ x in Box s.sum, ‖piece s m x‖ = mzvTerm s m := by
    rw [← moment_piece]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact Real.norm_of_nonneg (piece_nonnegative m hx)
  have hsum : Summable (fun m => ∫ x in Box s.sum, ‖piece s m x‖) := by
    simp only [hn]
    exact hs.hasSum.summable
  have hi (m : Inc s.length) : IntegrableOn (piece s m) (Box s.sum) :=
    ContinuousOn.integrableOn_compact (μ:=volume) isCompact_Icc (by unfold piece block;fun_prop)
  have he := integral_tsum_of_summable_integral_norm hi hsum
  simp_rw [moment_piece] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [open_box_ae s.sum] with x hx
  exact (piece_sum hs x hx).symm

open MvPolynomial

def nested (s : List ℕ) : Presentation s.sum where
  region := (Polylog.Cube.presentation 0 s.sum).region
  numerator := first (block s X)
  denominator := ∏ j, (1 - suffix (block s X) j)

lemma domain (s : List ℕ) : (nested s).domain = Box s.sum :=
  Polylog.Cube.domain 0 s.sum

lemma integrand (s : List ℕ) : (nested s).integrand = expression s := by
  funext x
  simp only [nested,Presentation.integrand,expression,first,suffix,block,
    map_sub,map_one,map_prod,map_pow,aeval_X,apply_ite (aeval x)]

lemma valid (hs : Admissible s) : (nested s).Valid := by
  constructor
  · intro h
    let x : Fin s.sum → ℝ := fun _ => 1/2
    have hx : ∀ i, 0 < x i ∧ x i < 1 := fun _ => by norm_num [x]
    have hne : (∏ j, (1 - suffix (block s x) j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      exact fun j _ => sub_ne_zero.mpr (suffix_lt _ (block_lt hs x hx) j).2.ne'
    apply hne
    have e := congrArg (aeval x) h
    simpa only [nested,suffix,block,map_sub,map_one,map_prod,aeval_X,
      apply_ite (aeval x),map_zero] using e
  · rw [integrand,domain]
    apply Integrable.of_integral_ne_zero
    rw [total_nested hs]
    exact hs.mzv_pos.ne'

theorem mzv_upper (hs : Admissible s) : IsRealPeriodIn s.sum (mzv s) := by
  refine ⟨nested s,valid hs,?_⟩
  rw [Presentation.value,domain,integrand,total_nested hs]

end ChowlaMilnor.Multiple
