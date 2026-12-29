import Scale.Main
import Scale.Bounds

/-!
# A third automorphism for MathOverflow 405458

A degree-preserving automorphism sends π to 2π. The exact subring is
specified here by the union of the sign-condition volume bounds.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Fibers ChowlaMilnor.Automorphisms
namespace PeriodScaling

/-- Every element of the ring has a volume bound and conversely. -/
theorem bound_carrier (z : ℂ) : z ∈ periodRing ↔ ∃ n : ℕ, Bound n z := by
  rw [period_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,bound_succ.mpr h⟩
  rintro ⟨n,h⟩
  cases n with
  | zero => exact ⟨0,by rw [bound_zero.mp h];exact zero_mem _⟩
  | succ n => exact ⟨n,bound_succ.mp h⟩

theorem bound_automorphism (c : ℂ) (ha : IsAlgebraic ℚ c) (hc : c ≠ 0) :
    ∃ σ : periodRing.toSubring ≃+* periodRing.toSubring,
      (∀ (z : periodRing.toSubring) (n : ℕ), Bound n z.val ↔ Bound n (σ z).val) ∧
      (∀ z : periodRing.toSubring, IsAlgebraic ℚ z.val → (σ z).val = z.val) ∧
      (σ ⟨(Real.pi:ℂ),Strict.Bridge.pi_mem⟩).val = c * Real.pi := by
  let a : qbar := ⟨c,mem_algebraicClosure_iff.mpr ha⟩
  obtain ⟨σ,hs,hf,hπ⟩ := arbitrary_scale a (fun e => hc (congrArg Subtype.val e))
  refine ⟨σ,?_,fun z h => hf z (mem_algebraicClosure_iff.mpr h),hπ⟩
  intro z n
  cases n with
  | zero => rw [bound_zero,bound_zero];simp
  | succ n => exact bound_succ.trans (volume_filtration.symm.trans
      ((hs _ n).trans (volume_filtration.trans bound_succ.symm)))

theorem other :
    ∃ σ : periodRing.toSubring ≃+* periodRing.toSubring,
      (∀ (z : periodRing.toSubring) (n : ℕ), Bound n z.val ↔ Bound n (σ z).val) ∧
      (σ ⟨(Real.pi:ℂ),Strict.Bridge.pi_mem⟩).val = 2 * Real.pi := by
  obtain ⟨σ,hs,_,hπ⟩ := bound_automorphism 2 (by
    simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2)) (by norm_num)
  exact ⟨σ,hs,hπ⟩

theorem not_only_identity_and_conjugation :
    ¬ (∃ P : Subring ℂ,
      (∀ z : ℂ, z ∈ P ↔ ∃ d : ℕ, Bound d z) ∧
      ∀ σ : P ≃+* P,
        (∀ (z : P) (d : ℕ), Bound d (z:ℂ) ↔ Bound d (σ z:ℂ)) →
        (∀ z : P, (σ z:ℂ) = (z:ℂ)) ∨ ∀ z : P, (σ z:ℂ) = star (z:ℂ)) := by
  rintro ⟨P,hp,h⟩
  have e : P = periodRing.toSubring := SetLike.ext (fun z => (hp z).trans (bound_carrier z).symm)
  subst P
  obtain ⟨σ,hs,hπ⟩ := other
  let p : periodRing.toSubring := ⟨(Real.pi:ℂ),Strict.Bridge.pi_mem⟩
  have he : (σ p).val = (Real.pi:ℂ) := by
    rcases h σ hs with hi|hi
    · exact hi p
    · exact (hi p).trans (Complex.conj_ofReal _)
  have hne : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hne (by linear_combination he - hπ)

end PeriodScaling
