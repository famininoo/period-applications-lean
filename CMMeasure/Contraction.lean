import CMRelative.Points
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Contraction from a polynomial period ring to normalized coordinates -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Transport
open MvPolynomial Real
namespace ChowlaMilnor.Contraction

variable {I : Type} {m : I → ℂ} {z : ℂ}

/-- The variable π and all the coordinates are jointly independent
whenever the coordinates are independent over a field containing π. -/
lemma with_pi {K : IntermediateField qbar ℂ} (hp : (π:ℂ) ∈ K)
    (hm : AlgebraicIndependent K m) :
    AlgebraicIndependent qbar (withPi m) := by
  classical
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro v
  have ht : Transcendental qbar (π:ℂ) :=
    Transcendental.extendScalars (R:=ℚ) qbar pi_independent
  obtain ⟨A,hA⟩ := FieldDerivation.derivation_of_independent
    (algebraicIndependent_iff_transcendental.mpr ht) (fun _ => v none)
  obtain ⟨B,hB⟩ := FieldDerivation.derivation_of_independent hm
    (fun i => v (some i) - A (m i))
  refine ⟨A + B.restrictScalars qbar,?_⟩
  rintro (_|i)
  · change A π + B π = v none
    have he : A π = v none := hA 0
    rw [he,show B π = 0 from B.map_algebraMap ⟨_,hp⟩,add_zero]
  change A (m i) + B (m i) = v (some i)
  rw [hB,add_sub_cancel]

def lift (n : I → ℕ) (m : I → ℂ) (i : I) : ℂ := (π:ℂ)^(n i) * m i

def twist (n : I → ℕ) : Option I → MvPolynomial (Option I) qbar
  | none => X none
  | some i => X none ^ (n i) * X (some i)

lemma lift_contains (n : I → ℕ) (m : I → ℂ) :
    IntermediateField.adjoin qbar (Set.range m) ≤
      IntermediateField.adjoin qbar (Set.range (withPi (lift n m))) := by
  let K := IntermediateField.adjoin qbar (Set.range (withPi (lift n m)))
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have hp : (π:ℂ) ∈ K := IntermediateField.subset_adjoin qbar _ ⟨none,rfl⟩
  have h : (π:ℂ)^n i * m i ∈ K :=
    IntermediateField.subset_adjoin qbar _ ⟨some i,rfl⟩
  have he := K.div_mem h (pow_mem hp (n i))
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero))] at he

lemma polynomial_of_fraction [Finite I] (h : Covers m)
    (hz : z ∈ IntermediateField.adjoin qbar (Set.range m)) (hp : z ∈ periodRing) :
    ∃ F : MvPolynomial I qbar, z = aeval m F := by
  obtain ⟨P,Q,he⟩ := (IntermediateField.mem_adjoin_range_iff qbar m z).mp hz
  by_cases hq : aeval m Q = 0
  · exact ⟨0,by rw [he,hq,div_zero,map_zero]⟩
  rw [he] at hp
  obtain ⟨R,rfl⟩ := h.divides P Q hq hp
  exact ⟨R,by rw [he,map_mul,mul_div_cancel_left₀ _ hq]⟩

lemma contract {n : I → ℕ} (hn : ∀ i, 0 < n i)
    (hm : AlgebraicIndependent qbar (withPi m))
    (hz : z ∈ IntermediateField.adjoin qbar (Set.range m))
    (F : MvPolynomial (Option I) qbar) (he : z = aeval (withPi (lift n m)) F) :
    z ∈ qbar := by
  classical
  obtain ⟨P,Q,hz'⟩ := (IntermediateField.mem_adjoin_range_iff qbar m z).mp hz
  by_cases hq : aeval m Q = 0
  · rw [hz',hq,div_zero]
    exact qbar.zero_mem
  have hm' := algebraicIndependent_iff_injective_aeval.mp hm
  have ht : (fun i => aeval (withPi m) (twist n i)) = withPi (lift n m) := by
    funext i
    cases i <;> simp [twist,withPi,lift]
  have rel : rename some P = aeval (twist n) F * rename some Q := by
    apply hm'
    rw [aeval_rename,map_mul,aeval_rename,MvPolynomial.comp_aeval_apply,ht,← he]
    exact ((div_eq_iff hq).mp hz'.symm)
  let v : Option I → ℂ := fun i => i.elim 0 m
  have hv : (fun i => aeval v (twist n i)) = fun _ => (0:ℂ) := by
    funext i
    cases i with
    | none => rw [twist,aeval_X];rfl
    | some i => simp [twist,v,zero_pow (hn i).ne']
  have eq := congrArg (aeval v) rel
  rw [aeval_rename,map_mul,aeval_rename,MvPolynomial.comp_aeval_apply,hv] at eq
  have h : z = aeval (fun _ : Option I => (0:ℂ)) F := by
    rw [hz',div_eq_iff hq]
    exact eq
  rw [h]
  have e : aeval (fun _ : Option I => (0:ℂ)) F =
      algebraMap qbar ℂ (aeval (fun _ : Option I => (0:qbar)) F) := by
    let f : qbar →ₐ[qbar] ℂ := Algebra.ofId _ _
    have hf := MvPolynomial.comp_aeval_apply (fun _ : Option I => (0:qbar)) f F
    simp only [map_zero] at hf
    exact hf.symm
  rw [e]
  exact Subtype.property _

theorem intersection [Finite I] {n : I → ℕ} (hn : ∀ i, 0 < n i)
    (hm : AlgebraicIndependent qbar (withPi m)) (h : Covers (withPi (lift n m)))
    (hz : z ∈ IntermediateField.adjoin qbar (Set.range m)) : z ∈ periodRing ↔ z ∈ qbar := by
  refine ⟨fun hp => ?_,fun ha => periodRing.algebraMap_mem ⟨_,ha⟩⟩
  obtain ⟨F,he⟩ := polynomial_of_fraction h (lift_contains n m hz) hp
  exact contract hn hm hz F he

end ChowlaMilnor.Contraction
