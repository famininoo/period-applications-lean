import Poly.Descent
import Mathlib.Data.Finset.Option

/-!
# Transport of arbitrary algebraic coefficients, degree by degree

The automorphism in the conclusion acts on coefficients alone. No
conjugate of an analytic period value needs to be computed.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open Finset

noncomputable section
namespace Polylog
variable {ι : Type} [GeometricGeneric]

theorem every_relation {s : Finset ι} {d : ι → ℤ} {x : ι → ℂ}
    (hx : ∀ i∈s, Period (d i) (x i)) (c : ι → qbar)
    (h : ∑ i ∈ s, (c i : ℂ) * x i = 0) (σ : GalC) (r : ℤ) :
    ∑ i ∈ s, (if d i = r then σ (c i:ℂ) * x i else 0) = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image d hne
    have top (τ : GalC) :
        ∑ i ∈ s, (if d i = d a then τ (c i:ℂ) * x i else 0) = 0 := by
      have e := congrArg τ (maximal_relation hx c h hmax τ.symm)
      simp only [map_sum,apply_ite τ,map_mul,map_zero,RingEquiv.apply_symm_apply] at e
      simpa only [mul_comm] using e
    by_cases hda : d a = r
    · exact hda ▸ top σ
    let t := s.filter (fun i => ¬ d i = d a)
    have ht : t ⊂ s := (ssubset_iff_of_subset (filter_subset ..)).mpr
      ⟨a,ha,by simp⟩
    have hz : ∑ i ∈ t, (c i:ℂ) * x i = 0 := by
      have e := Finset.sum_filter_add_sum_filter_not s (fun i => d i=d a)
        (fun i => (c i:ℂ) * x i)
      have htop : (∑ i ∈ s with d i = d a, (c i:ℂ)*x i) = 0 := by
        rw [Finset.sum_filter]
        exact top (RingEquiv.refl ℂ)
      rw [htop, zero_add] at e
      exact e.trans h
    have sub := ih t ht (fun i hi => hx i (ht.1 hi)) hz
    refine Eq.trans ?_ sub
    symm
    exact Finset.sum_filter_of_ne (fun i _ hn he =>
      hn (ite_eq_right (fun hr => hda (he.symm.trans hr))))

theorem coefficient_transport {s : Finset ι} {d : ι → ℤ} {x : ι → ℂ}
    (hx : ∀ i∈s, Period (d i) (x i)) (c : ι → ℂ)
    (hc : ∀ i, IsAlgebraic ℚ (c i))
    (h : IsAlgebraic ℚ (∑ i ∈ s, c i * x i)) (σ : GalC) {r : ℤ} (hr : r ≠ 0) :
    ∑ i ∈ s, (if d i = r then σ (c i) * x i else 0) = 0 := by
  classical
  let d' : Option ι → ℤ := fun i => i.elim 0 d
  let x' : Option ι → ℂ := fun i => i.elim 1 x
  let b : qbar := ⟨∑ i ∈ s, c i * x i,mem_algebraicClosure_iff.mpr h⟩
  let c' : Option ι → qbar := fun i =>
    i.elim (-b) (fun j => ⟨c j,mem_algebraicClosure_iff.mpr (hc j)⟩)
  have hx' : ∀ i∈s.insertNone, Period (d' i) (x' i) := by
    rintro (_|i) hi
    · exact Period.one
    · exact hx i (by simpa using hi)
  have z : ∑ i ∈ s.insertNone, (c' i:ℂ) * x' i = 0 := by
    rw [Finset.sum_insertNone]
    change -(∑ i ∈ s, c i * x i) * (1:ℂ) + ∑ i ∈ s, c i * x i = 0
    rw [mul_one, neg_add_cancel]
  have e := every_relation hx' c' z σ r
  rw [Finset.sum_insertNone,show d' none = 0 from rfl,ite_eq_right (Ne.symm hr),zero_add] at e
  exact e

end Polylog
