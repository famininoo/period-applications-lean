import Scale.Character
import CMAuto.Main

/-!
# Degree-preserving automorphisms of the effective period ring

Given any nonzero algebraic complex number c, we construct a ring
automorphism fixing all algebraic numbers and taking π to cπ. It
preserves the entire complex volume filtration and the exact Wan degree.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Fibers ChowlaMilnor.Automorphisms
namespace PeriodScaling

def piPeriod : periodRing := ⟨(Real.pi:ℂ),Strict.Bridge.pi_mem⟩

theorem arbitrary_scale (c : qbar) (hc : c ≠ 0) :
    ∃ σ : periodRing ≃+* periodRing,
      (∀ (z : periodRing) (n : ℕ), ComplexVolumeIn (n+1) z.val ↔
        ComplexVolumeIn (n+1) (σ z).val) ∧
      (∀ z : periodRing, z.val ∈ qbar → (σ z).val = z.val) ∧
      (σ piPeriod).val = (c:ℂ) * Real.pi := by
  obtain ⟨D,hD,hf⟩ := exists_derivation
  let d : Derivation qbar ℂ ℂ := D.over (fun a => D.eq_zero_qbar a.property)
  let T : Module.End qbar ℂ := d.toLinearMap
  have h : Filtered periodRing semiSpan T := by
    refine ⟨?_,period_iff,hf⟩
    intro x y
    change D (x*y) = D x*y + x*D y
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨χ,h0,h1,hm⟩ := character c hc
  obtain ⟨σ,hs,hs'⟩ := action h χ h0 hm
  refine ⟨σ,?_,?_,?_⟩
  · intro z n
    exact volume_filtration.trans ((hs z n).trans volume_filtration.symm)
  · intro z hz
    have he : T z.val = (0:qbar) • z.val := by rw [zero_smul];exact D.eq_zero_qbar hz
    rw [hs' _ z (eigen he),h0,one_smul]
  · have he : T piPeriod.val = (1:qbar) • piPeriod.val := by rw [one_smul];exact hD
    rw [hs' _ piPeriod (eigen he),h1,Algebra.smul_def]
    rfl

theorem wan_automorphism (c : ℂ) (ha : IsAlgebraic ℚ c) (hc : c ≠ 0) :
    ∃ σ : periodRing ≃+* periodRing,
      (∀ z : periodRing, ∀ n : ℕ, ComplexWan z.val n ↔ ComplexWan (σ z).val n) ∧
      (∀ z : periodRing, IsAlgebraic ℚ z.val → (σ z).val = z.val) ∧
      (σ piPeriod).val = c * Real.pi := by
  let a : qbar := ⟨c,mem_algebraicClosure_iff.mpr ha⟩
  obtain ⟨σ,hs,hf,hπ⟩ := arbitrary_scale a (fun e => hc (congrArg Subtype.val e))
  refine ⟨σ,?_,fun z h => hf z (mem_algebraicClosure_iff.mpr h),hπ⟩
  intro z n
  have hn : (σ z).val ≠ 0 ↔ z.val ≠ 0 := by
    simp
  have e (p : ℕ) (hp : 1 ≤ p) :
      ComplexVolumeIn p z.val ↔ ComplexVolumeIn p (σ z).val := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hp
    exact hs _ _
  unfold ComplexWan
  rw [hn]
  refine and_congr_right fun _ => and_congr_right fun hp => and_congr (e n hp) ?_
  exact forall_congr' fun p => forall_congr' fun h => imp_congr_left (e p h)

end PeriodScaling
