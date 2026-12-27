import CM.ProductLinear
import Poly.Products

/-!
# Fourier expansion and Galois descent of a product block
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor.Products

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

abbrev AddTuple (q : ι → ℕ) := ∀ i, ZMod (q i)
abbrev Index (q : ι → ℕ) := Tuple q × AddTuple q

def coeff (f : Tuple q → ℂ) (b : Index q) : ℂ :=
  f b.1 * ∏ i, (q i:ℂ)⁻¹ * stdAddChar ((b.1 i:ZMod (q i)) * b.2 i)

def period (k : ι → ℕ) (t : AddTuple q) : ℂ := ∏ i, expo (k i) (t i)

omit [DecidableEq ι] in
theorem coeff_alg (f : Tuple q → ℂ) (hf : ∀ a, IsAlgebraic ℚ (f a)) (b : Index q) :
    IsAlgebraic ℚ (coeff f b) := by
  apply (hf b.1).mul
  apply mem_algebraicClosure_iff.mp
  exact qbar.prod_mem (fun i _ => qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _))
    (mem_algebraicClosure_iff.mpr (root_algebraic _)))

omit [DecidableEq ι] in
theorem period_pure [FreeLine] (hp : PathConjugates)
    (hk : ∀ i, 2 ≤ k i) (t : AddTuple q) :
    Polylog.Period (∑ i, (k i:ℤ)) (period k t) :=
  Polylog.Period.product univ (fun i => (k i:ℤ)) (fun i => expo (k i) (t i))
    (fun i _ => expo_period hp (hk i) _)

theorem fourier (hk : ∀ i, 2 ≤ k i) (f : Tuple q → ℂ) (t : Tuple q)
    (σ : GalC) (hs : ∀ a, σ (f a) = f a)
    (ht : ∀ i (j : ZMod (q i)), σ (stdAddChar j) = stdAddChar (j * (t i:ZMod (q i)))) :
    ∑ b : Index q, σ (coeff f b) * period k b.2 = combined k f t := by
  rw [combined,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (i : ι) : residue (k i) ((a i:ZMod (q i))*(t i:ZMod (q i))) =
      ∑ j : ZMod (q i), ((q i:ℂ)⁻¹ * stdAddChar ((a i:ZMod (q i))*j*(t i:ZMod (q i)))) *
        expo (k i) j := by
    rw [residue_fourier (hk i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_right_comm (a i:ZMod (q i)) j,← mul_assoc]
  simp only [translated,e,Fintype.prod_sum,Finset.mul_sum,coeff,map_mul,hs,map_prod,
    map_inv₀,map_natCast,ht,period,Finset.prod_mul_distrib,mul_assoc]

theorem forward (hk : ∀ i, 2 ≤ k i) (f : Tuple q → ℂ) :
    combined k f 1 = ∑ b : Index q, coeff f b * period k b.2 := by
  exact (fourier hk f 1 (RingEquiv.refl ℂ) (fun _ => rfl) (by simp)).symm

omit [DecidableEq ι] in
theorem weight_ne_zero [Nonempty ι] (hk : ∀ i, 2 ≤ k i) : (∑ i, (k i:ℤ)) ≠ 0 := by
  apply ne_of_gt
  apply Finset.sum_pos _ univ_nonempty
  intro i _
  have := hk i
  omega

theorem transfer [FreeLine] [GeometricGeneric] [Nonempty ι] (hp : PathConjugates)
    (hk : ∀ i, 2 ≤ k i)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (f : Tuple q → ℂ) (hf : ∀ a, f a ∈ K)
    (h : IsAlgebraic ℚ (combined k f 1)) : ∀ a, f a = 0 := by
  apply injective hk f
  intro t
  obtain ⟨σ,hσ⟩ := simultaneous_action K hir hco t
  have fixed (a : Tuple q) : σ.toRingEquiv (f a) = f a := σ.commutes ⟨_,hf a⟩
  rw [← fourier hk f t σ.toRingEquiv fixed hσ]
  rw [forward hk] at h
  have ht := Polylog.coefficient_transport (s:=univ)
    (d:=fun _ : Index q => ∑ i, (k i:ℤ)) (x:=fun b => period k b.2)
    (fun b _ => period_pure hp hk b.2) (coeff f)
    (coeff_alg f (fun a => algebraic_of_mem (hf a))) h σ.toRingEquiv (weight_ne_zero hk)
  simpa only [ite_true] using ht

end ChowlaMilnor.Products
