import CM.ProductResult

/-!
# Unrelated product blocks at distinct total weights

Each block can have a different number of factors, different moduli,
different orders and its own field of coefficients. No disjointness
between different blocks is assumed.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor.Products

variable {J : Type} [Fintype J] {ι : J → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {k q : ∀ j, ι j → ℕ} [∀ j i, NeZero (q j i)]

abbrev MultiIndex (q : ∀ j, ι j → ℕ) := Σ j, Index (q j)

def totalWeight {I : Type} [Fintype I] (k : I → ℕ) : ℤ := ∑ i, (k i:ℤ)

variable [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hk : ∀ j i, 2 ≤ k j i)
    (hw : Function.Injective (fun j => totalWeight (k j)))
    (K : J → IntermediateField ℚ ℂ) [∀ j, FiniteDimensional ℚ (K j)]
    (hir : ∀ j, Irreducible (Polynomial.cyclotomic (∏ i, q j i) (K j)))
    (hco : ∀ j, Pairwise (fun i u => Nat.Coprime (q j i) (q j u)))

include hp hk hw hir hco

theorem blocks_zero (f : ∀ j, Tuple (q j) → ℂ) (hf : ∀ j a, f j a ∈ K j)
    (h : IsAlgebraic ℚ (∑ j, combined (k j) (f j) 1)) : ∀ j a, f j a = 0 := by
  classical
  let d : MultiIndex q → ℤ := fun p => totalWeight (k p.1)
  let x : MultiIndex q → ℂ := fun p => period (k p.1) p.2.2
  let c : MultiIndex q → ℂ := fun p => coeff (f p.1) p.2
  have hx (p : MultiIndex q) (_ : p ∈ univ) : Polylog.Period (d p) (x p) :=
    period_pure hp (hk _) _
  have hc (p : MultiIndex q) : IsAlgebraic ℚ (c p) :=
    coeff_alg _ (fun a => algebraic_of_mem (hf p.1 a)) _
  have he : IsAlgebraic ℚ (∑ p, c p * x p) := by
    have eq : ∑ j, combined (k j) (f j) 1 = ∑ p, c p * x p := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => forward (hk j) (f j)
    exact eq ▸ h
  intro j
  apply injective (hk j)
  intro t
  obtain ⟨σ,hσ⟩ := simultaneous_action (K j) (hir j) (hco j) t
  have fixed (a : Tuple (q j)) : σ.toRingEquiv (f j a) = f j a := σ.commutes ⟨_,hf j a⟩
  rw [← fourier (hk j) (f j) t σ.toRingEquiv fixed hσ]
  have ht := Polylog.coefficient_transport hx c hc he σ.toRingEquiv
    (show totalWeight (k j) ≠ 0 from weight_ne_zero (hk j))
  rw [Fintype.sum_sigma,Fintype.sum_eq_single j] at ht
  · simpa only [d,c,x,ite_true] using ht
  · intro u hu
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (hw.ne hu)

theorem varying_blocks (f : ∀ j, Tuple (q j) → ℂ) (hf : ∀ j a, f j a ∈ K j)
    (hne : ∃ j a, f j a ≠ 0) :
    Transcendental ℚ (∑ j, ∑ a, f j a * values (k j) a) := by
  intro h
  let g (j : J) (a : Tuple (q j)) := f j a * scale (k j) (q j)
  have ht : IsAlgebraic ℚ (∑ j, combined (k j) (g j) 1) := by
    simpa only [combined,g,value_scale,mul_assoc] using h
  obtain ⟨j,a,ha⟩ := hne
  exact mul_ne_zero ha (scale_ne (q:=q j) (k j))
    (blocks_zero hp hk hw K hir hco g (fun u b => (K u).mul_mem (hf u b) (scale_mem _ _ _))
      ht j a)

end ChowlaMilnor.Products
