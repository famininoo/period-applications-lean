import CM.Cyclotomy
import CM.Translate

/-!
# Strong Chowla–Milnor over varying coefficient fields

In a single linear form, each positive integer weight k ≥ 2 can have
its own denominator q and its own coefficient field K. The only
disjointness required is between K and the cyclotomic field of that q.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor
variable [FreeLine] [GeometricGeneric] (hp : PathConjugates)
variable {S : Finset ℕ} {Q : ℕ → ℕ} [∀ n, NeZero (Q n)]

omit [FreeLine] [GeometricGeneric] in
lemma algebraic_of_mem {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {z : ℂ} (hz : z ∈ K) : IsAlgebraic ℚ z :=
  (isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap K ℂ).injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩:K))

include hp in
theorem bundle_descent (hs : ∀ n ∈ S, 2 ≤ n)
    (K : ℕ → IntermediateField ℚ ℂ) [∀ n, FiniteDimensional ℚ (K n)]
    (dis : ∀ n ∈ S, rootsField (Q n) ⊓ K n = ⊥)
    (f : ∀ n, (ZMod (Q n))ˣ → ℂ) (hf : ∀ n ∈ S, ∀ a, f n a ∈ K n)
    (h : IsAlgebraic ℚ (∑ n ∈ S, bundle n (f n) 1)) :
    ∀ n ∈ S, ∀ a, f n a = 0 := by
  have alg : ∀ n ∈ S, ∀ a, IsAlgebraic ℚ (f n a) :=
    fun n hn a => algebraic_of_mem (hf n hn a)
  intro n hn
  apply bundle_injective (hs n hn)
  intro t
  obtain ⟨σ,hσ⟩ := action_of_inf (K n) (dis n hn) t
  exact transfer hp hs f alg h hn σ.toRingEquiv t
    (fun i => σ.commutes ⟨_,hf n hn i⟩) hσ

omit [FreeLine] [GeometricGeneric] in
lemma value_eq_bundle {q : ℕ} [NeZero q] (n : ℕ) (f : (ZMod q)ˣ → ℂ) :
    (∑ a, f a * value n a) = bundle n (fun a => (q:ℂ)^n * f a) 1 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.val_one,mul_one,value,residue,toAddCircle_apply]
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

include hp in
/-- The fields need not be disjoint from each other or from the cyclotomic
fields at the other weights. -/
theorem varying (hs : ∀ n ∈ S, 2 ≤ n)
    (K : ℕ → IntermediateField ℚ ℂ) [∀ n, FiniteDimensional ℚ (K n)]
    (dis : ∀ n ∈ S, rootsField (Q n) ⊓ K n = ⊥)
    (f : ∀ n, (ZMod (Q n))ˣ → ℂ) (hf : ∀ n ∈ S, ∀ a, f n a ∈ K n)
    (hne : ∃ n ∈ S, ∃ a, f n a ≠ 0) :
    Transcendental ℚ (∑ n ∈ S, ∑ a, f n a * value n a) := by
  intro h
  simp_rw [value_eq_bundle] at h
  obtain ⟨n,hn,a,ha⟩ := hne
  have z := bundle_descent hp hs K dis (fun n i => (Q n:ℂ)^n * f n i)
    (fun n hn i => (K n).mul_mem (pow_mem ((K n).natCast_mem _) _) (hf n hn i)) h n hn a
  exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))) ha) z

variable {q n : ℕ} [NeZero q]

include hp in
theorem number_field (hn : 2 ≤ n) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (dis : rootsField q ⊓ K = ⊥) (f : (ZMod q)ˣ → K)
    (hne : ∃ a, f a ≠ 0) :
    Transcendental ℚ (∑ a, (f a:ℂ) * value n a) := by
  obtain ⟨a,ha⟩ := hne
  have h := varying hp (Q:=fun _ => q) (S:={n}) (by simpa using hn) (fun _ => K)
    (fun _ _ => dis) (fun _ i => (f i : ℂ)) (fun _ _ i => (f i).property)
    ⟨n, by simp, a, fun h => ha (Subtype.ext h)⟩
  rwa [Finset.sum_singleton] at h

include hp in
theorem strong_K (hn : 2 ≤ n) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (dis : rootsField q ⊓ K = ⊥) :
    LinearIndependent K (fun i : Option (ZMod q)ˣ =>
      i.elim (1:ℂ) (fun a => value n a)) := by
  rw [Fintype.linearIndependent_iff]
  intro c eq
  rw [Fintype.sum_option] at eq
  have e : (c none:ℂ) + ∑ a, (c (some a):ℂ) * value n a = 0 := by
    simpa only [Option.elim_none, Option.elim_some, Algebra.smul_def, mul_one] using! eq
  have hs : ∀ i, c (some i) = 0 := by
    intro i
    by_contra h
    apply number_field hp hn K dis (fun j => c (some j)) ⟨i,h⟩
    rw [eq_neg_of_add_eq_zero_right e]
    exact (algebraic_of_mem (c none).property).neg
  rintro (_|i)
  · apply Subtype.ext
    simpa [hs] using e
  · exact hs i

include hp in
theorem strong_K_reduced (hn : 2 ≤ n) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (dis : rootsField q ⊓ K = ⊥) :
    LinearIndependent K (fun i : Option {a : ℕ // 1 ≤ a ∧ a < q ∧ a.Coprime q} =>
      Option.elim i (1:ℂ) (fun a =>
        HurwitzZeta.hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) n)) := by
  have h := (strong_K hp hn K dis).comp (Option.map toUnit)
    (Option.map_injective (unit_injective q))
  convert h using 1
  funext a
  cases a with
  | none => rfl
  | some a =>
    change HurwitzZeta.hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) n = value n (toUnit a)
    rw [value,val_unit]

end ChowlaMilnor
