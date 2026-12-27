import Dilog.Identities
import Dilog.Relation
import OAI.NumberTheory.Transcendence.Shared.TatePi

/-!
# Membership in the logarithmic field at the exceptional points
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Filter Topology
open scoped ComplexConjugate

namespace Polylog.Dilog

open scoped Real

theorem pi_logarithmic : (Real.pi:ℂ) ∈ logField :=
  (tatePeriod_mem_iff_pi logField).mp (mem_logField two_pi_I_mem_logSpace)

theorem realVal_neg_one : realVal (-1) = -(π^2/12) := by
  let F (t : ℝ) := 2*(realVal t + realVal (-t)) - realVal (t^2)
  have hA : ContinuousOn realVal (Icc (0:ℝ) 1) :=
    realVal_cont.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hB : ContinuousOn (fun t : ℝ => realVal (-t)) (Icc 0 1) := by
    apply realVal_cont.comp (f:=fun t : ℝ => -t) (by fun_prop)
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hC : ContinuousOn (fun t : ℝ => realVal (t^2)) (Icc 0 1) := by
    apply realVal_cont.comp (f:=fun t : ℝ => t^2) (by fun_prop)
    intro t ht
    exact ⟨by change -1 ≤ t^2; nlinarith,pow_le_one₀ ht.1 ht.2⟩
  have hc : ContinuousOn F (Icc 0 1) := ((hA.add hB).const_mul 2).sub hC
  have h := (hc 1 (by simp)).tendsto
  have h' : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := by
    apply h.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t ht
      exact ⟨ht.1.le,ht.2.le⟩))
  have he : F 1 = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq h' tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t ht
    exact duplicate ht.1 ht.2
  simp only [F,one_pow,realVal_one] at he
  linarith

theorem log_mem {x : ℝ} (h : IsAlgebraic ℚ x) (hp : 0 < x) :
    (Real.log x:ℂ) ∈ logField := by
  apply mem_logField
  rw [← Complex.ofReal_exp,Real.exp_log hp]
  exact mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap ℝ ℂ).injective).mpr h)

theorem reflect_mem {x : ℝ} (h : IsAlgebraic ℚ x) (hp : 0<x) (hl : x<1) :
    ((realVal x + realVal (1-x):ℝ):ℂ) ∈ logField := by
  rw [eq_sub_of_add_eq (reflection hp hl)]
  push_cast
  exact logField.sub_mem (logField.div_mem (pow_mem pi_logarithmic _) (by simp))
    (logField.mul_mem (log_mem h hp) (log_mem (isAlgebraic_one.sub h) (by linarith)))

theorem landen_mem {x : ℝ} (h : IsAlgebraic ℚ x) (hp : 0<x) (hl : x<1) :
    ((realVal (-x) + realVal (x/(1+x)):ℝ):ℂ) ∈ logField := by
  rw [eq_neg_of_add_eq_zero_left (landen hp hl)]
  push_cast
  exact logField.neg_mem (logField.div_mem
    (pow_mem (log_mem (isAlgebraic_one.add h) (by linarith)) _) (by simp))

theorem half_mem : (realVal (1/2):ℂ) ∈ logField := by
  have h := reflect_mem (x:=1/2) (by rw [one_div];simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 2).inv)
    (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  have he : (realVal (1/2):ℂ) = ((realVal (1/2)+realVal (1/2):ℝ):ℂ)/2 := by
    push_cast
    ring
  exact he.symm ▸ logField.div_mem h (by simp : (2:ℂ) ∈ logField)

theorem golden_mem {x : ℝ} (h : IsAlgebraic ℚ x) (hp : 0<x) (hl : x<1)
    (hg : x^2+x=1) :
    (realVal x:ℂ) ∈ logField ∧ (realVal (1-x):ℂ) ∈ logField ∧
      (realVal (-x):ℂ) ∈ logField := by
  have h1 := reflect_mem h hp hl
  have h2 := landen_mem h hp hl
  have h3 := duplicate hp hl
  have e1 : x^2 = 1-x := by linarith
  have e2 : x/(1+x) = 1-x := by
    rw [div_eq_iff (by linarith)]
    nlinarith
  rw [e1] at h3
  rw [e2] at h2
  have he : realVal (1-x) =
      2*((realVal x + realVal (1-x)) + (realVal (-x) + realVal (1-x)))/5 := by linarith
  have hu : (realVal (1-x):ℂ) ∈ logField := by
    rw [he,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add]
    exact logField.div_mem (logField.mul_mem (by norm_num) (logField.add_mem h1 h2))
      (by norm_num)
  rw [Complex.ofReal_add] at h1 h2
  exact ⟨by simpa using logField.sub_mem h1 hu,hu,by simpa using logField.sub_mem h2 hu⟩

theorem special_mem {x : ℝ} (h : IsAlgebraic ℚ x) (hp : 0<x) (hl : x<1)
    (hs : Special x) : (realVal x:ℂ) ∈ logField := by
  rcases hs with he|he|he
  · exact he.symm ▸ half_mem
  · exact (golden_mem h hp hl he).1
  · simpa only [sub_sub_cancel] using
      (golden_mem (isAlgebraic_one.sub h) (by linarith) (by linarith) he).2.1

end Polylog.Dilog
