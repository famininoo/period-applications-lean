import Strict.Endpoint
import Poly.PrimeDerivOdd

/-!
# Allow arbitrary multiplicatively independent integer parameters
The parameter set may depend on the height. At each height choose directions
on the logarithm space dual to its integer logarithms, and a second direction
detecting the ratio that appears in the difference of weight-one values.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion


variable {ι : Type} {f : ι → Point}

def FreeCoords (f : ι → Point) : Prop :=
  ∀ i, coord (f i) ∉ Submodule.span ℚ
    (insert tatePeriod ((coord ∘ f) '' {j | j ≠ i}))

def MulIndependent (f : ι → Point) : Prop :=
  ∀ (a : ι → ℤ) (s : Finset ι), ∏ i ∈ s, ((f i).val:ℂ) ^ a i = 1 →
    ∀ i ∈ s, a i = 0

lemma free_of_linear (h : LinearIndependent ℚ
    (fun o : Option ι => o.elim tatePeriod (coord ∘ f))) : FreeCoords f := by
  intro i hi
  apply h.notMem_span (some i)
  exact Submodule.span_mono (s := insert tatePeriod ((coord ∘ f) '' {j | j ≠ i}))
    (by
      rintro z (rfl|⟨j,hj,rfl⟩)
      · exact ⟨none,by simp,rfl⟩
      · exact ⟨some j,by simpa using (show j ≠ i from hj),rfl⟩) hi

theorem MulIndependent.free (h : MulIndependent f) : FreeCoords f := by
  apply free_of_linear
  rw [linearIndependent_tatePeriod_iff]
  intro a s e
  apply h a s
  simpa only [Function.comp_apply,coord_exp] using e

lemma primes_free : FreeCoords ofPrime :=
  free_of_linear linearIndependent_tatePeriod_primeLog

lemma single_free (p : Point) : FreeCoords (fun _ : Unit => p) := by
  intro i
  have h : {j : Unit | j ≠ i} = ∅ := by ext; simp
  rw [h,Set.image_empty,show insert tatePeriod (∅:Set ℂ) = {tatePeriod} by ext; simp]
  exact integerLog_not_tate p.property

lemma directions (hlog : Exponential.LogAI.{0}) (hf : FreeCoords f)
    (n : ℕ) (i : ι) :
    ∃ D E : CDer, D tatePeriod = 0 ∧ E tatePeriod = 0 ∧
      (∀ z : ℂ, z ∈ logSpace → ∃ r : ℚ, D z = r) ∧
      (∀ z : ℂ, z ∈ logSpace → ∃ r : ℚ, E z = r) ∧
      D (coord (f i)) = 1 ∧ (∀ j, j ≠ i → D (coord (f j)) = 0) ∧
      E (coord (f i)) = 0 ∧ E (ratio n (f i)) = 1 ∧
      (Odd n → ∀ j, E (coord (f j)) = 0) := by
  obtain ⟨D,hD,h1,hz⟩ := separate_log hlog (coord_mem (f i)) (by
    rintro _ (rfl|⟨j,_,rfl⟩)
    · exact two_pi_I_mem_logSpace
    · exact coord_mem (f j)) (hf i)
  have hd := hz tatePeriod (Or.inl rfl)
  have hd0 (j) (hji : j ≠ i) := hz (coord (f j)) (Or.inr ⟨j,hji,rfl⟩)
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨hx,hm⟩ := ratio_log_even_nat n (f i).val (f i).property he
    obtain ⟨E,hE,h2,hw⟩ := separate_log hlog hx (by
      rintro z (rfl|h)
      · exact two_pi_I_mem_logSpace
      · rw [Set.mem_singleton_iff] at h
        exact h.symm ▸ coord_mem (f i)) hm
    exact ⟨D,E,hd,hw _ (Or.inl rfl),hD,hE,h1,hd0,hw _ (Or.inr rfl),h2,
      fun ho => (Nat.not_odd_iff_even.mpr he ho).elim⟩
  · obtain ⟨hx,hm⟩ := ratio_log_odd_nat n (f i).val (f i).property ho
    let s := insert tatePeriod (Set.range (coord ∘ f))
    have hs : s ⊆ logSpace := by
      rintro _ (rfl|⟨j,rfl⟩)
      · exact two_pi_I_mem_logSpace
      · exact coord_mem _
    have hs' : s ⊆ insert tatePeriod (Set.range Complex.ofReal) := by
      rintro _ (rfl|⟨j,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Real.log (f j).val,rfl⟩
    obtain ⟨E,hE,h2,hw⟩ := separate_log hlog hx hs (fun h => hm (Submodule.span_mono hs' h))
    exact ⟨D,E,hd,hw _ (Or.inl rfl),hD,hE,h1,hd0,hw _ (Or.inr ⟨i,rfl⟩),h2,
      fun _ j => hw _ (Or.inr ⟨j,rfl⟩)⟩

end Strict.Motion
