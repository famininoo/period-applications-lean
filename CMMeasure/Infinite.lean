import CMMeasure.Intersection

/-! # Removing the finiteness condition for the unscaled measure field -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open ChowlaMilnor.Transport
open ChowlaMilnor.Witnesses
open MultivariableMahlerMeasure
namespace ChowlaMilnor.Contraction

theorem measure_field_of_independent {I : Type} (n : I → ℕ) (p : I → Point)
    (hn : ∀ i, 1 ≤ n i) (hp : ∀ i, 2^(n i+1) ≤ (p i).val)
    (hi : AlgebraicIndependent (base 1) (fun i => Strict.Motion.value (n i) (p i)))
    {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin qbar
      (Set.range (fun i => Strict.Motion.value (n i) (p i)))) :
    z ∈ periodRing ↔ IsAlgebraic ℚ z := by
  classical
  let m (i : I) := Strict.Motion.value (n i) (p i)
  obtain ⟨T,ht,hz'⟩ := IntermediateField.exists_finset_of_mem_adjoin hz
  choose f hf using (fun j : T => (show ∃ i, m i = j.val from ht j.property))
  have hf' : Function.Injective f := by
    intro i j e
    exact Subtype.ext ((hf i).symm.trans ((congrArg m e).trans (hf j)))
  have hr : z ∈ IntermediateField.adjoin qbar (Set.range (m ∘ f)) := by
    have hh : IntermediateField.adjoin qbar (T:Set ℂ) ≤
        IntermediateField.adjoin qbar (Set.range (m ∘ f)) := by
      apply IntermediateField.adjoin.mono
      intro a ha
      exact ⟨⟨a,ha⟩,hf _⟩
    exact hh hz'
  have hi' : AlgebraicIndependent (base 1) (fun i => normalized (n i) (p i)) := by
    let c (i : I) : base 1 := ⟨((Real.pi:ℂ)^(n i))⁻¹,(base 1).inv_mem (pow_mem (pi_mem 1) _)⟩
    have hπ (i : I) : (Real.pi:ℂ)^n i ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    refine Relative.remove_factors hi c (fun i => inv_ne_zero (hπ i)) ?_
    intro i
    change Strict.Motion.value (n i) (p i) = (Real.pi:ℂ)^n i * _ * ((Real.pi:ℂ)^n i)⁻¹
    rw [mul_comm ((Real.pi:ℂ)^n i),mul_inv_cancel_right₀ (hπ i)]
  have hc : Covers (withPi (lift (n ∘ f) (m ∘ f))) := by
    refine reaches_over (pi_mem 1) (fun j => n (f j)+1) (fun j => Nat.succ_pos _)
      (hi'.comp f hf') ?_
    exact fun j σ t => normalized_shift σ t (hn (f j)) (p (f j)) (hp (f j))
  have hw := (hi.comp f hf')
  exact (intersection (n:=n ∘ f) (fun j => hn (f j)) (with_pi (pi_mem 1) hw) hc hr).trans
    mem_algebraicClosure_iff

theorem measure_field {I : Type} (n : I → ℕ) (p : I → Point)
    (hn : ∀ i, 1 ≤ n i) (hp : ∀ i, 2^(n i+1) ≤ (p i).val)
    (hi : ∀ a, MulIndependent (fun i : {i // n i = a} => p i.val))
    {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin qbar
      (Set.range (fun i => Strict.Motion.value (n i) (p i)))) :
    z ∈ periodRing ↔ IsAlgebraic ℚ z :=
  measure_field_of_independent n p hn hp (joint_independence n p hn hn hp hi) hz

/-- A concrete infinite family including every prime parameter at every
positive level satisfying the size bound. -/
theorem prime_field {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin qbar (Set.range (@Strict.Motion.family 1))) :
    z ∈ periodRing ↔ IsAlgebraic ℚ z :=
  measure_field_of_independent (fun i : Strict.Motion.Index 1 => i.level)
    (fun i => ofPrime i.prime) (fun i => i.pos) (fun i => i.large)
    (prime_family_independent 1) hz

end ChowlaMilnor.Contraction
