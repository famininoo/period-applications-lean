import CM.ProductResult
import CM.PsiComplex

/-!
# Hamahata's conjecture on products of polygamma values

See Y. Hamahata, *Okada's theorem and multiple Dirichlet series*,
Kyushu J. Math. 74 (2020), 429–439, Conjecture 5.2.
We also adjoin 1 to the family.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor.Products

open Polygamma

abbrev Numerator (b : ℕ) := {a : ℕ // 1 ≤ a ∧ a ≤ b ∧ a.Coprime b}

def reduced {b : ℕ} (hb : 1 < b) (a : Numerator b) : Reduced b :=
  ⟨a.val,a.property.1,lt_of_le_of_ne a.property.2.1 (by
    intro he
    have h : Nat.gcd a.val b = 1 := a.property.2.2
    rw [he,Nat.gcd_self] at h
    omega),a.property.2.2⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {q k : ι → ℕ}

omit [Nonempty ι] in
theorem coefficient_nonzero (k : ι → ℕ) : (∏ i, coefficient (k i - 1)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  unfold coefficient
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

omit [Nonempty ι] in
theorem coefficient_mem (k : ι → ℕ) (K : IntermediateField ℚ ℂ) :
    ∏ i, coefficient (k i - 1) ∈ K := by
  apply K.prod_mem
  intro i _
  exact K.mul_mem (pow_mem (K.neg_mem K.one_mem) _) (K.natCast_mem _)

theorem hamahata_reduction [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hk : ∀ i, 0 < k i) (hq : ∀ i, 1 < q i)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    LinearIndependent K (fun o : Option (∀ i, Numerator (q i)) => o.elim (1:ℂ)
      (fun a => ∏ i, iteratedDeriv (k i) Complex.digamma ((↑(a i).val:ℂ)/q i))) := by
  classical
  let : ∀ i, NeZero (q i) := fun i => ⟨(zero_lt_one.trans (hq i)).ne'⟩
  let w := fun i => k i - 1 + 2
  let t : (∀ i, Numerator (q i)) → Tuple q := fun a i => toUnit (reduced (hq i) (a i))
  have hi : Function.Injective t := by
    intro a b he
    funext i
    exact Subtype.ext (congrArg (fun u : Reduced (q i) => u.val) (unit_injective (q i) (congrFun he i)))
  have hw (i : ι) : 2 ≤ w i := by unfold w; omega
  have hh := (scaled_strong hp hw K hir hco (coefficient_mem k K)
    (coefficient_nonzero k)).comp (Option.map t) (Option.map_injective hi)
  convert hh using 1
  funext o
  cases o with
  | none => rfl
  | some a =>
    change (∏ i, iteratedDeriv (k i) Complex.digamma ((↑(a i).val:ℂ)/q i)) =
      (∏ i, coefficient (k i - 1)) * ∏ i, value (w i) (t a i)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have he := at_fraction (k i - 1) (reduced (hq i) (a i))
    rw [Nat.sub_add_cancel (hk i)] at he
    exact he

end ChowlaMilnor.Products
