import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

noncomputable section
open Filter Topology Set Finset
namespace ChowlaMilnor.Polygamma

/-!
# The digamma series on the interval (0,1)

Convexity of log Γ bounds the error of the shifted recurrence by 1/N.
-/

def psi := deriv (Real.log ∘ Real.Gamma)

theorem log_derivable {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  exact (Real.differentiableAt_Gamma (fun n => ne_of_gt (by linarith))).log
    (Real.Gamma_pos_of_pos hx).ne'

theorem monotone : MonotoneOn psi (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ h => log_derivable h)

theorem shift {x : ℝ} (hx : 0 < x) : psi (x+1) = psi x + x⁻¹ := by
  have he : (fun z => (Real.log ∘ Real.Gamma) (z+1)) =ᶠ[𝓝 x]
      (fun z => (Real.log ∘ Real.Gamma) z + Real.log z) := by
    filter_upwards [eventually_gt_nhds hx] with z hz
    rw [Function.comp_apply,Real.Gamma_add_one hz.ne',
      Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne',add_comm]
    rfl
  unfold psi
  rw [← deriv_comp_add_const,he.deriv_eq,
    deriv_fun_add (log_derivable hx) (Real.differentiableAt_log hx.ne'),Real.deriv_log]

theorem shift_nat {x : ℝ} (hx : 0 < x) (N : ℕ) :
    psi (x+N) = psi x + ∑ n ∈ range N, ((n:ℝ)+x)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ,← add_assoc,shift (by positivity),ih,sum_range_succ,
      add_assoc,add_comm x (N:ℝ)]

theorem difference_tendsto {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Tendsto (fun N : ℕ => psi (N+1:ℝ) - psi (x+N)) atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with N
    exact sub_nonneg.mpr (monotone (show 0<x+(N:ℝ) by positivity)
      (show 0<(N:ℝ)+1 by positivity) (by linarith))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0:ℝ)<N := by exact_mod_cast hN
    have he := monotone hN' (show 0<x+(N:ℝ) by positivity) (by linarith)
    rw [shift hN']
    linarith

def delta (n : ℕ) (x : ℝ) := ((n:ℝ)+x)⁻¹ - ((n:ℝ)+1)⁻¹

theorem digamma_series {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun n => delta n x) (psi 1 - psi x) := by
  have hpos (n : ℕ) : 0 ≤ delta n x :=
    sub_nonneg.mpr (inv_anti₀ (by positivity : (0:ℝ)<n+x) (add_le_add_right h1.le _))
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have h := (tendsto_const_nhds (x:=psi 1-psi x)).sub (difference_tendsto h0 h1)
  rw [sub_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only [delta]
  rw [add_comm (n:ℝ) 1,shift_nat h0,shift_nat (by norm_num : (0:ℝ)<1),sum_sub_distrib]
  ring

end ChowlaMilnor.Polygamma
