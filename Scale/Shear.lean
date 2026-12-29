import Scale.Kummer
import Scale.Answer

/-!
# Independent translations of all the prime logarithms

One automorphism can translate each positive prime logarithm by its own
algebraic multiple of the Tate period while fixing π and all algebraic
numbers. The prescribed family can have infinite support.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Fibers

namespace PeriodScaling

def logPoint (p : Nat.Primes) : periodRing :=
  ⟨primeLog p,by obtain ⟨_,_,_,h⟩ := logarithm p;exact h⟩

def tauPoint : periodRing :=
  ⟨tatePeriod,periodRing.mul_mem (periodRing.mul_mem (by simp) Strict.Bridge.pi_mem)
    (periodRing.algebraMap_mem (⟨_,Complex.isIntegral_I ℚ⟩:qbar))⟩

def IsFiltered (σ : periodRing ≃+* periodRing) : Prop :=
  (∀ (x : periodRing) n, Bound n x.val ↔ Bound n (σ x).val) ∧
    ∀ x : periodRing, x.val ∈ qbar → σ x = x

lemma fixed_constant {D : Module.End qbar ℂ} (h : ProductRule D)
    {z : ℂ} (hz : z ∈ qbar) : D z = 0 := by
  have h0 := h 1 1
  simp only [mul_one,one_mul] at h0
  have he : D 1 = 0 := by linear_combination -h0
  let a : qbar := ⟨z,hz⟩
  rw [show z = a • (1:ℂ) by rw [Algebra.smul_def,mul_one];rfl,map_smul,he,smul_zero]

theorem double (a : Nat.Primes → qbar) :
    ∃ σ : periodRing ≃+* periodRing, IsFiltered σ ∧
      σ piPeriod = piPeriod + piPeriod ∧
      ∀ p, (σ (logPoint p)).val = primeLog p + (a p:ℂ) * tatePeriod := by
  obtain ⟨T,h,ht,hp⟩ := controls a
  obtain ⟨χ,h0,h1,hm⟩ := character 2 (by norm_num)
  obtain ⟨σ,hs,hχ⟩ := action h χ h0 hm
  have he : ∀ y : periodRing, T y.val = 0 → σ y = y := by
    intro y hy
    apply Subtype.ext
    rw [hχ 0 y (eigen (by rw [hy,zero_smul])),h0,one_smul]
  have hπ : T piPeriod.val = piPeriod.val := by
    let b : qbar := ⟨2*Complex.I,qbar.mul_mem (by simp) (Complex.isIntegral_I ℚ)⟩
    have eb : tatePeriod = b • piPeriod.val := by
      rw [Algebra.smul_def]
      change (2:ℂ) * Real.pi * Complex.I = 2 * Complex.I * Real.pi
      ring
    rw [eb,map_smul] at ht
    exact (smul_right_injective ℂ (show b ≠ 0 from fun e =>
      tatePeriod_ne_zero (by rw [eb,e,zero_smul]))) ht
  refine ⟨σ,⟨?_,fun z hz => he _ (fixed_constant h.leibniz hz)⟩,?_,?_⟩
  · intro x n
    cases n with
    | zero => rw [bound_zero,bound_zero];simp
    | succ n => exact bound_succ.trans ((hs x n).trans bound_succ.symm)
  · apply Subtype.ext
    rw [hχ 1 piPeriod (eigen (by rw [one_smul,hπ])),h1,two_smul];rfl
  intro p
  let u : periodRing := a p • tauPoint
  have hu : u.val = (a p:ℂ) * tatePeriod := rfl
  have ht' : T u.val = u.val := by
    change T (a p • tatePeriod) = a p • tatePeriod
    rw [map_smul,ht]
  have e : σ (logPoint p - u) = logPoint p - u := by
    apply he
    change T (primeLog p - u.val) = 0
    rw [map_sub,hp,ht',hu,mul_comm,sub_self]
  rw [map_sub] at e
  have e' : σ (logPoint p) = logPoint p - u + σ u := (sub_eq_iff_eq_add.mp e)
  rw [e',Subalgebra.coe_add,Subalgebra.coe_sub,
    hχ 1 u (eigen (by rw [one_smul,ht'])),h1,two_smul,hu]
  change primeLog p - _ + _ = _
  ring

theorem translates (a : Nat.Primes → qbar) :
    ∃ σ : periodRing ≃+* periodRing, IsFiltered σ ∧ σ piPeriod = piPeriod ∧
      ∀ p, (σ (logPoint p)).val = primeLog p + (a p:ℂ) * tatePeriod := by
  obtain ⟨s,hs,hsπ,hl⟩ := double (fun _ => 0)
  obtain ⟨t,ht,htπ,htl⟩ := double a
  refine ⟨s.symm.trans t,⟨?_,?_⟩,?_,?_⟩
  · intro x n
    have e := hs.1 (s.symm x) n
    rw [s.apply_symm_apply] at e
    exact e.symm.trans (ht.1 (s.symm x) n)
  · intro x hx
    have h : s.symm x = x := s.symm_apply_eq.mpr (hs.2 x hx).symm
    rw [RingEquiv.trans_apply,h,ht.2 x hx]
  · have h := congrArg (s.symm.trans t) hsπ.symm
    rw [map_add] at h
    have hv : (s.symm.trans t) (s piPeriod) = piPeriod + piPeriod := by
      rw [RingEquiv.trans_apply,s.symm_apply_apply,htπ]
    rw [hv] at h
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    simp only [Subalgebra.coe_add] at hh
    linear_combination hh / 2
  · intro p
    have e : s (logPoint p) = logPoint p := by
      apply Subtype.ext
      rw [hl];simp [logPoint]
    rw [RingEquiv.trans_apply,s.symm_apply_eq.mpr e.symm,htl]

theorem simultaneous :
    ∃ f : (Nat.Primes → qbar) ↪ (periodRing ≃+* periodRing),
      ∀ a, IsFiltered (f a) ∧ f a piPeriod = piPeriod ∧
        ∀ p, (f a (logPoint p)).val = primeLog p + (a p:ℂ) * tatePeriod := by
  choose g hg using translates
  have hi : Function.Injective g := by
    intro a b he
    funext p
    have hh := (hg a).2.2 p
    rw [he,(hg b).2.2,add_right_inj,mul_left_inj' tatePeriod_ne_zero] at hh
    exact Subtype.ext hh.symm
  exact ⟨⟨g,hi⟩,hg⟩

end PeriodScaling
