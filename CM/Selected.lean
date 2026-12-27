import CM.Direct
import CM.Hamahata
import CM.Varying
import PeriodInputs

/-!
# Chowla–Milnor and Hamahata via geometric grading alone
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open HurwitzZeta

noncomputable section
namespace ChowlaMilnor.Selected

local instance : FreeLine := FreeLine.assembled
local instance : GeometricGeneric := PeriodInputs.generic

theorem strong_chowla_milnor (k q : ℕ) (hk : 2≤k) (hq : 2≤q) :
    LinearIndependent ℚ (fun i : Option {a : ℕ // 1≤a ∧ a<q ∧ a.Coprime q} =>
      Option.elim i (1:ℂ)
        (fun a => hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) k)) :=
  rational_direct PeriodInputs.paths k q hk hq

theorem simultaneous_weights
    {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (f : ∀ n, (ZMod (Q n))ˣ → ℚ)
    (hne : ∃ n ∈ S, ∃ a, f n a≠0) :
    Transcendental ℚ (∑ n ∈ S, ∑ a : (ZMod (Q n))ˣ,
      (f n a:ℂ) * hurwitzZeta ((((a:ZMod (Q n)).val:ℝ) / Q n:ℝ) : UnitAddCircle) n) :=
  simultaneous_direct PeriodInputs.paths hs f hne

/-- Every weight may have its own denominator and field of coefficients. -/
theorem varying_number_fields {S : Finset ℕ} {Q : ℕ → ℕ} [∀ n, NeZero (Q n)]
    (hs : ∀ n ∈ S, 2 ≤ n)
    (K : ℕ → IntermediateField ℚ ℂ) [∀ n, FiniteDimensional ℚ (K n)]
    (dis : ∀ n ∈ S, rootsField (Q n) ⊓ K n = ⊥)
    (f : ∀ n, (ZMod (Q n))ˣ → ℂ) (hf : ∀ n ∈ S, ∀ a, f n a ∈ K n)
    (hne : ∃ n ∈ S, ∃ a, f n a ≠ 0) :
    Transcendental ℚ (∑ n ∈ S, ∑ a, f n a * value n a) := by
  exact varying PeriodInputs.paths hs K dis f hf hne

theorem strong_chowla_milnor_number_field {q n : ℕ} [NeZero q] (hn : 2 ≤ n)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (dis : rootsField q ⊓ K = ⊥) :
    LinearIndependent K (fun i : Option {a : ℕ // 1 ≤ a ∧ a < q ∧ a.Coprime q} =>
      Option.elim i (1:ℂ) (fun a =>
        HurwitzZeta.hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) n)) := by
  exact strong_K_reduced PeriodInputs.paths hn K dis

open ChowlaMilnor.Products

theorem strong_hamahata {ι : Type} [Fintype ι] [Nonempty ι] {q k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hq : ∀ i, 1 < q i)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    LinearIndependent K (fun o : Option (∀ i, Numerator (q i)) => o.elim (1:ℂ)
      (fun a => ∏ i, iteratedDeriv (k i) Complex.digamma ((↑(a i).val:ℂ)/q i))) := by
  exact hamahata_reduction PeriodInputs.paths hk hq K hir hco

/-- Hamahata (2020), Conjecture 5.2. -/
theorem hamahata {ι : Type} [Fintype ι] [Nonempty ι] {q k : ι → ℕ}
    (hk : ∀ i, 0 < k i) (hq : ∀ i, 2 < q i)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j))) :
    LinearIndependent K (fun a : ∀ i, Numerator (q i) =>
      ∏ i, iteratedDeriv (k i) Complex.digamma ((↑(a i).val:ℂ)/q i)) := by
  exact (hamahata_reduction PeriodInputs.paths hk
    (fun i => lt_trans (by decide : 1 < 2) (hq i)) K hir hco).comp some (Option.some_injective _)

theorem varying_product_fields {J : Type} [Fintype J] {ι : J → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {k q : ∀ j, ι j → ℕ} [∀ j i, NeZero (q j i)]
    (hk : ∀ j i, 2 ≤ k j i)
    (hw : Function.Injective (fun j => totalWeight (k j)))
    (K : J → IntermediateField ℚ ℂ) [∀ j, FiniteDimensional ℚ (K j)]
    (hir : ∀ j, Irreducible (Polynomial.cyclotomic (∏ i, q j i) (K j)))
    (hco : ∀ j, Pairwise (fun i u => Nat.Coprime (q j i) (q j u)))
    (f : ∀ j, Tuple (q j) → ℂ) (hf : ∀ j a, f j a ∈ K j)
    (hne : ∃ j a, f j a ≠ 0) :
    Transcendental ℚ (∑ j, ∑ a, f j a * values (k j) a) := by
  exact varying_blocks PeriodInputs.paths hk hw K hir hco f hf hne

end ChowlaMilnor.Selected
