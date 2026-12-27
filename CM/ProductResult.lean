import CM.ProductTransport

/-!
# Strong product independence over a number field
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor.Products

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

def values (k : ι → ℕ) (a : Tuple q) : ℂ := ∏ i, value (k i) (a i)

def scale (k q : ι → ℕ) : ℂ := ∏ i, (q i:ℂ)^(k i)

omit [DecidableEq ι] in
theorem scale_ne (k : ι → ℕ) : scale k q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))

omit [DecidableEq ι] [∀ i, NeZero (q i)] in
theorem scale_mem (k q : ι → ℕ) (K : IntermediateField ℚ ℂ) : scale k q ∈ K :=
  K.prod_mem fun _ _ => pow_mem (K.natCast_mem _) _

omit [DecidableEq ι] in
theorem value_scale (k : ι → ℕ) (a : Tuple q) :
    values k a = scale k q * translated k a 1 := by
  rw [values,scale,translated,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change value (k i) (a i) = (q i:ℂ)^(k i) * residue (k i)
    ((a i:ZMod (q i))*((1:(ZMod (q i))ˣ):ZMod (q i)))
  rw [Units.val_one,mul_one,value,residue,toAddCircle_apply]
  have hq : (q i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

variable [FreeLine] [GeometricGeneric] [Nonempty ι] (hp : PathConjugates)
    (hk : ∀ i, 2 ≤ k i)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j)))

include hp hk hir hco

theorem transcendental (f : Tuple q → ℂ) (hf : ∀ a, f a ∈ K)
    (hne : ∃ a, f a ≠ 0) :
    Transcendental ℚ (∑ a, f a * values k a) := by
  intro h
  have ht : IsAlgebraic ℚ (combined k (fun a => f a * scale k q) 1) := by
    simpa only [combined,value_scale,mul_assoc] using h
  obtain ⟨a,ha⟩ := hne
  exact mul_ne_zero ha (scale_ne (q:=q) k)
    (transfer hp hk K hir hco _ (fun u => K.mul_mem (hf u) (scale_mem _ _ _)) ht a)

theorem scaled_strong {d : ℂ} (hd : d ∈ K) (hd' : d ≠ 0) :
    LinearIndependent K (fun o : Option (Tuple q) =>
      o.elim (1:ℂ) (fun a => d * values k a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c eq
  rw [Fintype.sum_option] at eq
  have e : (c none:ℂ) + ∑ a, ((c (some a):ℂ) * d) * values k a = 0 := by
    simpa only [Option.elim_none,Option.elim_some,Algebra.smul_def,
      mul_one,mul_assoc] using! eq
  have hs : ∀ i, c (some i) = 0 := by
    intro i
    by_contra h
    apply transcendental hp hk K hir hco (fun a => (c (some a):ℂ) * d)
      (fun a => K.mul_mem (c (some a)).property hd)
      ⟨i,mul_ne_zero (fun e => h (Subtype.ext e)) hd'⟩
    rw [eq_neg_of_add_eq_zero_right e]
    exact (algebraic_of_mem (c none).property).neg
  rintro (_|i)
  · apply Subtype.ext
    simpa [hs] using e
  · exact hs i

theorem strong_product :
    LinearIndependent K (fun o : Option (Tuple q) => o.elim (1:ℂ) (values k)) := by
  simpa only [one_mul] using scaled_strong hp hk K hir hco K.one_mem one_ne_zero

end ChowlaMilnor.Products
