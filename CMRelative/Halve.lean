import CMRelative.Slice
import Power.Cube

/-!
# One coordinate of dyadic averaging on a cube

Averaging over the two inverse branches preserves the integral.
Both branches contract the same coordinate by a factor of two.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box)
open MeasureTheory Set
namespace ChowlaMilnor.Average

theorem halves {f : ℝ → ℝ} (hc : Continuous f) :
    ∫ x in Icc (0:ℝ) 1, (f (x/2) + f (x/2+1/2)) / 2 =
      ∫ x in Icc (0:ℝ) 1, f x := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div,intervalIntegral.integral_add,
    intervalIntegral.integral_comp_div f (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_div_add f (by norm_num : (2:ℝ) ≠ 0),zero_div,zero_add,
    show (1:ℝ)/2+1/2 = 1 by norm_num,smul_eq_mul,smul_eq_mul,← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  · ring
  · exact (hc.comp (continuous_id'.div_const _)).intervalIntegrable _ _
  · exact (hc.comp ((continuous_id'.div_const _).add continuous_const)).intervalIntegrable _ _

variable {n : ℕ}

def branch (i : Fin n) (a : ℝ) (x : Space n) : Space n :=
  fun j => if j=i then x j/2+a else x j

def average (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  (f (branch i 0 x) + f (branch i (1/2) x))/2

lemma branch_continuous (i : Fin n) (a : ℝ) : Continuous (branch i a) := by
  apply continuous_pi
  intro j
  by_cases he : j=i
  · simp only [branch,he,ite_true]
    fun_prop
  · simp only [branch,ite_eq_right he]
    exact continuous_apply _

lemma continuous (i : Fin n) {f : Space n → ℝ} (hc : Continuous f) :
    Continuous (average i f) :=
  ((hc.comp (branch_continuous i 0)).add
    (hc.comp (branch_continuous i (1/2)))).div_const _

lemma semialgebraic (i : Fin n) {f : Space n → ℝ} (hf : SA ∅ f) :
    SA ∅ (average i f) := by
  unfold average branch
  sadef

lemma branch_mem (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {x : Space n} (hx : x ∈ Box n) : branch i a x ∈ Box n := by
  have ho (j : Fin n) : 0 ≤ x j := hx.1 j
  have hi (j : Fin n) : x j ≤ 1 := hx.2 j
  constructor
  · intro j
    change 0 ≤ if j=i then x j/2+a else x j
    split <;> linarith [ho j]
  · intro j
    change (if j=i then x j/2+a else x j) ≤ 1
    split <;> linarith [hi j]

def interval : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
instance : IsFiniteMeasure interval := by unfold interval;infer_instance

def cube (n : ℕ) : Measure (Space n) :=
  Measure.pi (fun _ => interval)

instance (n : ℕ) : IsFiniteMeasure (cube n) := by unfold cube;infer_instance

lemma cube_eq (n : ℕ) : cube n = volume.restrict (Box n) := by
  rw [volume_pi,Box,← pi_univ_Icc,Measure.restrict_pi_pi]
  rfl

def fill (i : Fin (n+1)) (y : Space n) (a : ℝ) : Space (n+1) :=
  i.insertNth a y

lemma fill_continuous (i : Fin (n+1)) (y : Space n) : Continuous (fill i y) := by
  apply continuous_pi
  intro j
  cases j using i.succAboveCases with
  | x => simp [fill];exact continuous_id'
  | p j => simp [fill];exact continuous_const

lemma branch_fill (i : Fin (n+1)) (y : Space n) (a b : ℝ) :
    branch i b (fill i y a) = fill i y (a/2+b) := by
  funext j
  cases j using i.succAboveCases <;> simp [branch,fill,Fin.succAbove_ne]

lemma compute {f : Space (n+1) → ℝ} (hc : Continuous f) (i : Fin (n+1)) :
    (∫ x in Box (n+1), f x) =
      ∫ y, ∫ a, f (fill i y a) ∂interval ∂cube n := by
  let e : Space (n+1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have he : MeasurePreserving e (cube (n+1)) (interval.prod (cube n)) :=
    measurePreserving_piFinSuccAbove _ _
  have he' := MeasurePreserving.symm e he
  have hi : Integrable f (cube (n+1)) := by
    rw [cube_eq]
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have h : Integrable (f ∘ e.symm) (interval.prod (cube n)) :=
    (he'.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  rw [← cube_eq,← he'.integral_comp e.symm.measurableEmbedding f]
  exact integral_prod_symm (f ∘ e.symm) h

theorem unchanged {f : Space n → ℝ} (hc : Continuous f) (i : Fin n) :
    (∫ x in Box n, average i f x) = ∫ x in Box n, f x := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [compute (continuous i hc) i,compute hc i]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun y => ?_)
    simp only [average,branch_fill,add_zero]
    exact halves (hc.comp (fill_continuous i y))

end ChowlaMilnor.Average
