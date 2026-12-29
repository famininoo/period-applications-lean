import CMRelative.Transport
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Elimination of denominators via the algebraic zero locus -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Groups
open MvPolynomial
namespace ChowlaMilnor.Transport

variable {I : Type} [Finite I] {x : I → ℂ}

/-- Every algebraic point is a (possibly degenerate) orbit specialization. -/
def Covers (x : I → ℂ) : Prop :=
  ∀ y : I → qbar, ∃ σ : GalC, ∃ t : ℂ, ∀ i, At σ t (x i) (y i)

lemma Covers.radical (h : Covers x) (P Q : MvPolynomial I qbar) (hne : aeval x Q ≠ 0)
    (hr : aeval x P / aeval x Q ∈ periodRing) : ∃ n : ℕ, Q ∣ P^n := by
  have hv : P ∈ vanishingIdeal qbar (zeroLocus qbar (Ideal.span {Q})) := by
    intro y hy
    obtain ⟨σ,t,ht⟩ := h y
    have he (A : MvPolynomial I qbar) :
        aeval (fun i => (y i:ℂ)) A = algebraMap qbar ℂ (aeval y A) := by
      let f : qbar →ₐ[qbar] ℂ := Algebra.ofId _ _
      exact (MvPolynomial.comp_aeval_apply y f A).symm
    have hz := hy Q (Ideal.subset_span (Set.mem_singleton _))
    have hh := (At.polynomial ht Q).denominator (At.polynomial ht P) hne hr
      (by rw [he,hz,map_zero])
    rw [he,map_eq_zero_iff _ (algebraMap qbar ℂ).injective] at hh
    exact hh
  rw [vanishingIdeal_zeroLocus_eq_radical] at hv
  obtain ⟨n,hn⟩ := hv
  exact ⟨n,Ideal.mem_span_singleton.mp hn⟩

theorem Covers.divides (h : Covers x) (P Q : MvPolynomial I qbar) (hne : aeval x Q ≠ 0)
    (hr : aeval x P / aeval x Q ∈ periodRing) : Q ∣ P := by
  have hq : Q ≠ 0 := fun e => hne (by rw [e,map_zero])
  obtain ⟨A,B,D,hab,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q hq
  rw [← hb,map_mul] at hne
  have hd : aeval x D ≠ 0 := left_ne_zero_of_mul hne
  have hb' : aeval x B ≠ 0 := right_ne_zero_of_mul hne
  rw [← ha,← hb,map_mul,map_mul,mul_div_mul_left _ _ hd] at hr
  obtain ⟨n,hn⟩ := h.radical A B hb' hr
  have hu : IsUnit B := hab.pow_left hn (dvd_refl _)
  rw [← hb,← ha]
  exact mul_dvd_mul_left D hu.dvd

omit [Finite I] in
lemma polynomial_period (hx : ∀ i, x i ∈ periodRing) (P : MvPolynomial I qbar) :
    aeval x P ∈ periodRing := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C];exact periodRing.algebraMap_mem _
  | add a b ha hb => rw [map_add];exact add_mem ha hb
  | mul_X a i ha => rw [map_mul,aeval_X];exact mul_mem ha (hx i)

theorem Covers.quotient_iff (h : Covers x) (hx : ∀ i, x i ∈ periodRing)
    (P Q : MvPolynomial I qbar) (hne : aeval x Q ≠ 0) :
    aeval x P / aeval x Q ∈ periodRing ↔ Q ∣ P := by
  refine ⟨h.divides P Q hne,?_⟩
  rintro ⟨R,rfl⟩
  rw [map_mul,mul_div_cancel_left₀ _ hne]
  exact polynomial_period hx R

end ChowlaMilnor.Transport
