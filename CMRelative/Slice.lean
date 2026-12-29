import CMRelative.Vertical
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Relating semialgebraic volumes and integrals, with exact dimensions

One direction slices off one coordinate. For a nonnegative integrand,
the other direction is the volume of its subgraph.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open MeasureTheory Set
open scoped ENNReal
namespace ChowlaMilnor.Fibers

def VolumeIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ S : Set (Space n), SA ∅ (fun y => y ∈ S) ∧ volume S ≠ ∞ ∧ volume.real S = x

def IntegralIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ f : Space n → ℝ, SA ∅ f ∧ Integrable f ∧ (∫ y, f y) = x

variable [SA.QE] {n : ℕ} {x : ℝ}

lemma integral_in (hx : IsRealPeriodIn n x) : IntegralIn n x := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨p.total,p.sa_total,(p.valid_total.mp hp).2,p.integral_total⟩

theorem slice_nonnegative (hx : VolumeIn (n+1) x) :
    ∃ f : Space n → ℝ, SA ∅ f ∧ Integrable f ∧ (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = x := by
  classical
  obtain ⟨S,hs,hf,rfl⟩ := hx
  have hm : MeasurableSet S := hs.qf.measurableSet
  let e : Space (n+1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove _ _
  let T (u : Space n) : Set ℝ := {t | Fin.cons t u ∈ S}
  have ht : SA ∅ (fun z : Space n × ℝ => z.2 ∈ T z.1) := by
    simp only [T,mem_ofPred_eq]
    sadef
  let g (p : ℝ × Space n) : ℝ := (T p.2).indicator 1 p.1
  have hge : g ∘ e = S.indicator 1 := by
    funext u
    have h : Fin.cons (e u).1 (e u).2 = u := by
      change Fin.cons (u 0) (fun i => u ((0:Fin (n+1)).succAbove i)) = u
      simp only [Fin.succAbove_zero]
      exact Fin.cons_self_tail _
    simp only [Function.comp_apply,g,Set.indicator_apply,T,Set.mem_ofPred_eq,h,Pi.one_apply]
  have hg : Integrable g (volume.prod volume) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding,hge,integrable_indicator_iff hm]
    exact integrableOn_const hf
  have htm (u : Space n) : MeasurableSet (T u) := by
    have hm' : MeasurableSet (e.symm ⁻¹' S) := hm.preimage e.symm.measurable
    have h : T u = (fun t => (t,u)) ⁻¹' (e.symm ⁻¹' S) := by
      ext t
      change Fin.cons t u ∈ S ↔ e.symm (t,u) ∈ S
      have eq : Fin.cons t u = e.symm (t,u) := by
        apply e.injective
        rw [e.apply_symm_apply]
        ext i
        · rfl
        · change (Fin.cons t u : Space (n+1)) ((0:Fin (n+1)).succAbove i) = u i
          simp
      rw [eq]
    rw [h]
    exact hm'.preimage (by fun_prop)
  have hi : (fun u => ∫ t, g (t,u)) = (fun u => volume.real (T u)) := by
    funext u
    exact integral_indicator_one (htm u)
  refine ⟨_,sa_volume T ht,?_,fun _ => measureReal_nonneg,?_⟩
  · rw [← hi]
    exact hg.integral_prod_right
  rw [← hi,← integral_prod_symm _ hg,← he.integral_comp e.measurableEmbedding g]
  change (∫ u, (g ∘ e) u) = _
  rw [hge,integral_indicator_one hm]

theorem slice (hx : VolumeIn (n+1) x) : IntegralIn n x := by
  obtain ⟨f,hf,hi,_,he⟩ := slice_nonnegative hx
  exact ⟨f,hf,hi,he⟩

theorem subgraph {f : Space n → ℝ} (hf : SA ∅ f) (hi : Integrable f)
    (hp : ∀ y, 0 ≤ f y) : VolumeIn (n+1) (∫ y, f y) := by
  let e : Space (n+1) ≃ᵐ ℝ × Space n :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove _ _
  let g := Prod.swap ∘ e
  have hg : MeasurePreserving g volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp he
  let T := regionBetween (0 : Space n → ℝ) f Set.univ
  have hs : SA ∅ (fun y => y ∈ g ⁻¹' T) := by
    have h : SA ∅ e := (SA.self.app _).prod_mk (SA.pi fun _ => SA.self.app _)
    simp only [Set.mem_preimage,T,g,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,
      regionBetween,Set.mem_ofPred_eq,Set.mem_univ,true_and,Set.mem_Ioo,Pi.zero_apply]
    sadef
  have hm : MeasurableSet T :=
    (e.trans MeasurableEquiv.prodComm).measurableSet_preimage.mp hs.qf.measurableSet
  have h0 : IntegrableOn (0 : Space n → ℝ) Set.univ := integrable_zero _ _ _
  have hvol : volume (g ⁻¹' T) = ENNReal.ofReal (∫ y, f y) := by
    rw [hg.measure_preimage hm.nullMeasurableSet]
    simpa only [sub_zero,setIntegral_univ] using
      (volume_regionBetween_eq_integral h0 hi.integrableOn MeasurableSet.univ
        (fun y _ => hp y))
  refine ⟨_,hs,by rw [hvol];finiteness,?_⟩
  rw [Measure.real,hvol,ENNReal.toReal_ofReal (integral_nonneg hp)]

end ChowlaMilnor.Fibers
