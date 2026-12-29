import CMRelative.Wan
import CMRelative.Compact

/-!
# The volume-degree conjecture of Viu-Sos

The integral of 4/(1+x²) on the unit interval gives π. Tensoring the
height and taking one compact subgraph gives the upper bound in dimension
n+1. The lower bound applies to all finite-volume semialgebraic sets.
Related prior proofs include twinheterodox and Goel, December 2026.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box)
open ChowlaMilnor.Dimension
open MeasureTheory Set Real
namespace ChowlaMilnor.Fibers

theorem graded_pi : Graded 1 (π:ℂ) := by
  let : ArchTateTheory := ArchTateTheory.assembled
  have ht : Graded 1 tatePeriod := by
    apply of_period
    refine ⟨.of Unit,TMatrix.tate 1,?_,(),rfl,_,TMatrix.col_mem_bet _ (),?_⟩
    · rw [TMatrix.tate_one_toSys]
      exact geometric_hTate
    · change (TMatrix.tate 1).P () () = _
      rw [TMatrix.tate_P_apply,zpow_one]
  have ha : IsAlgebraic ℚ (2*Complex.I) :=
    (show IsAlgebraic ℚ (2:ℂ) by simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2)).mul
      (Complex.isIntegral_I ℚ).isAlgebraic
  have hz : 2*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have he : (2*Complex.I)⁻¹ * tatePeriod = (π:ℂ) := by
    rw [tatePeriod,mul_right_comm (2:ℂ),inv_mul_cancel_left₀ hz]
  rw [← he]
  exact ht.scale ha.inv

def height (x : ℝ) : ℝ := 4 * (1 + x^2)⁻¹

lemma height_continuous : Continuous height := by
  apply continuous_const.mul
  exact (continuous_const.add (continuous_id'.pow 2)).inv₀ (fun x => by dsimp;positivity)

lemma height_integral : (∫ x in Icc (0:ℝ) 1, height x) = π := by
  unfold height
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_inv_one_add_sq,
    Real.arctan_one,Real.arctan_zero]
  ring

def roof (n : ℕ) (x : Space n) : ℝ := ∏ i, height (x i)

lemma roof_integral (n : ℕ) : (∫ x in Box n, roof n x) = π^n := by
  unfold Box roof
  rw [volume_pi,← pi_univ_Icc,Measure.restrict_pi_pi]
  change (∫ x : Fin n → ℝ, ∏ i, height (x i)
      ∂(Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) 1)))) = _
  rw [integral_fintype_prod_eq_pow height,height_integral,Fintype.card_fin]

theorem compact_pi (n : ℕ) : CompactVolumeIn (n+1) (π^n) := by
  rw [← roof_integral n]
  apply compact_subgraph
  · exact continuous_finsetProd _ (fun _ _ => height_continuous.comp (continuous_apply _))
  · unfold roof height
    sadef
  · intro x _
    exact Finset.prod_nonneg fun i _ => by unfold height;positivity

/-- Both the compact upper bound and the unrestricted lower bound. -/
theorem viu_sos (n : ℕ) : CompactVolumeIn (n+1) (π^n) ∧ Wan (π^n) (n+1) := by
  have hp : 0 < π^n := pow_pos Real.pi_pos _
  refine ⟨compact_pi n,hp.ne',Nat.succ_pos _,?_,?_⟩
  · rw [abs_of_pos hp]
    exact (compact_pi n).volume
  rintro (_|d) hd hv
  · omega
  rw [abs_of_pos hp] at hv
  have hg : Graded n ((π^n:ℝ):ℂ) := by simpa using graded_power graded_pi n
  exact Nat.succ_le_succ (volume_lower hg hp.ne' hv)

end ChowlaMilnor.Fibers
