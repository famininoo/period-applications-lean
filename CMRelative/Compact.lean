import CMRelative.Slice
import Power.Cube

/-! # Compact semialgebraic subgraphs on a unit cube -/

noncomputable section
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box)
open MeasureTheory Set
open scoped ENNReal
namespace ChowlaMilnor.Fibers

def CompactVolumeIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ S : Set (Space n), IsCompact S ∧ SA ∅ (fun y => y ∈ S) ∧ volume.real S = x

lemma CompactVolumeIn.volume {n : ℕ} {x : ℝ} (h : CompactVolumeIn n x) : VolumeIn n x := by
  obtain ⟨S,hc,hs,rfl⟩ := h
  exact ⟨S,hs,hc.measure_lt_top.ne,rfl⟩

variable {n : ℕ}

def back (x : Space (n+1)) : Space n := fun i => x i.succ

def solid (f : Space n → ℝ) : Set (Space (n+1)) :=
  {x | back x ∈ Box n ∧ x 0 ∈ Icc 0 (f (back x))}

lemma solid_sa {f : Space n → ℝ} (hf : SA ∅ f) :
    SA ∅ (fun x => x ∈ solid f) := by
  simp only [solid,Set.mem_ofPred_eq,back,Box,mem_Icc,Pi.le_def]
  sadef

lemma solid_compact {f : Space n → ℝ} (hc : Continuous f) :
    IsCompact (solid f) := by
  have hback : Continuous (back (n:=n)) := by unfold back;fun_prop
  have hclosed : IsClosed (solid f) := by
    exact (isClosed_Icc.preimage hback).inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) (hc.comp hback)))
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hc.continuousOn :
    IsCompact (f '' Box n)).bddAbove
  refine (isCompact_Icc (a:=(0:Space (n+1))) (b:=fun _ => max 1 B)).of_isClosed_subset
    hclosed ?_
  intro x hx
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hx.2.1
    | succ j => exact hx.1.1 j
  · intro i
    cases i using Fin.cases with
    | zero => exact hx.2.2.trans ((hB (mem_image_of_mem f hx.1)).trans (le_max_right _ _))
    | succ j => exact (hx.1.2 j).trans (le_max_left _ _)

theorem solid_volume {f : Space n → ℝ} (hc : Continuous f)
    (hp : ∀ x ∈ Box n, 0 ≤ f x) :
    volume (solid f) = ENNReal.ofReal (∫ x in Box n, f x) := by
  let e : Space (n+1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove _ _
  let g := Prod.swap ∘ e
  have hg : MeasurePreserving g volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp he
  let T := {p : Space n × ℝ | p.1 ∈ Box n ∧ p.2 ∈ Icc 0 (f p.1)}
  have hT : MeasurableSet T :=
    measurableSet_region_between_cc (f:=fun _ => 0) measurable_const hc.measurable measurableSet_Icc
  have hS : solid f = g ⁻¹' T := by
    ext x
    have eback : (g x).1 = back x := by
      change (fun i => x ((0:Fin (n+1)).succAbove i)) = back x
      simp only [Fin.succAbove_zero]
      rfl
    simp only [solid,mem_ofPred_eq,T,Set.mem_preimage,eback]
    rfl
  have h0 : IntegrableOn (0 : Space n → ℝ) (Box n) := integrable_zero _ _ _
  have hi : IntegrableOn f (Box n) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hR : MeasurableSet (regionBetween (0 : Space n → ℝ) f (Box n)) :=
    measurableSet_regionBetween measurable_const hc.measurable measurableSet_Icc
  have hv := volume_regionBetween_eq_integral h0 hi measurableSet_Icc hp
  rw [sub_zero] at hv
  rw [hS,hg.measure_preimage hT.nullMeasurableSet,← hv,Measure.prod_apply hT,Measure.prod_apply hR]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | x ∈ Box n ∧ y ∈ Icc 0 (f x)} =
    volume {y : ℝ | x ∈ Box n ∧ y ∈ Ioo 0 (f x)}
  by_cases hx : x ∈ Box n
  · simp only [hx,true_and]
    exact measure_congr Ioo_ae_eq_Icc.symm
  · simp only [hx,false_and]

theorem compact_subgraph {f : Space n → ℝ} (hc : Continuous f) (hf : SA ∅ f)
    (hp : ∀ x ∈ Box n, 0 ≤ f x) : CompactVolumeIn (n+1) (∫ x in Box n, f x) := by
  refine ⟨solid f,solid_compact hc,solid_sa hf,?_⟩
  rw [Measure.real,solid_volume hc hp,ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hp)]

end ChowlaMilnor.Fibers
