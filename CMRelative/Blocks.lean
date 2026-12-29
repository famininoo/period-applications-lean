import CMRelative.Gaps
import Power.Cube
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# A product cube with one variable per unit of weight

Each entry of the index list receives its own block of coordinates.
The moment of the block monomial is the corresponding multiple-zeta
summand. The gap variables turn its generating function into a product
of geometric series in suffix monomials.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open Polylog.Cube (Box)
open Finset MeasureTheory
namespace ChowlaMilnor.Multiple

abbrev Slots (s : List ℕ) := Σ i : Fin s.length, Fin (s.get i)

def pos (s : List ℕ) : Slots s ≃ Fin s.sum :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma,Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← List.sum_ofFn, List.ofFn_get])

def block {R : Type} [CommMonoid R] (s : List ℕ) (x : Fin s.sum → R) (i : Fin s.length) : R :=
  ∏ l : Fin (s.get i), x (pos s ⟨i,l⟩)

def suffix {R : Type} [CommMonoid R] {r : ℕ} (y : Fin r → R) (j : Fin r) : R :=
  ∏ i : Fin r, if j ≤ i then y i else 1

def piece (s : List ℕ) (m : Inc s.length) (x : Fin s.sum → ℝ) : ℝ :=
  ∏ i, (block s x i)^(m.val i)

def first {R : Type} [CommMonoid R] {r : ℕ} (y : Fin r → R) : R :=
  ∏ i, (y i)^i.val

def expression (s : List ℕ) (x : Fin s.sum → ℝ) : ℝ :=
  first (block s x) / ∏ j, (1 - suffix (block s x) j)

variable {s : List ℕ}

theorem piece_formula (m : Inc s.length) (x : Fin s.sum → ℝ) :
    piece s m x = ∏ j, x j ^ (m.val ((pos s).symm j).1) := by
  rw [← (pos s).prod_comp (fun j => x j ^ (m.val ((pos s).symm j).1)),Fintype.prod_sigma]
  simp only [Equiv.symm_apply_apply, piece, block, Finset.prod_pow]

theorem moment_piece (m : Inc s.length) :
    ∫ x in Box s.sum, piece s m x = mzvTerm s m := by
  have hu (n : ℕ) : (∫ x in Set.Icc (0:ℝ) 1, x^n) = 1 / ((n:ℝ)+1) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  unfold Box
  simp_rw [piece_formula]
  rw [volume_pi,← Set.pi_univ_Icc,Measure.restrict_pi_pi]
  let e := fun j => m.val ((pos s).symm j).1
  change (∫ x : Fin s.sum → ℝ, ∏ j, x j ^ e j
      ∂(Measure.pi (fun _ => volume.restrict (Set.Icc (0:ℝ) 1)))) = _
  rw [integral_fintype_prod_eq_prod (fun j (y : ℝ) => y ^ e j)]
  simp_rw [hu]
  rw [← (pos s).prod_comp (fun j => 1 / ((e j:ℝ)+1)),Fintype.prod_sigma]
  simp only [e,Equiv.symm_apply_apply, Finset.prod_const,card_univ,Fintype.card_fin,
    one_div,inv_pow,mzvTerm]

theorem piece_nonnegative (m : Inc s.length) {x : Fin s.sum → ℝ} (hx : x ∈ Box s.sum) :
    0 ≤ piece s m x := by
  rw [piece_formula]
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hx.1 i) _

lemma split_piece (n : Fin s.length → ℕ) (x : Fin s.sum → ℝ) :
    piece s (gaps s.length n) x = first (block s x) * ∏ j, suffix (block s x) j ^ n j := by
  let y := block s x
  change (∏ i, y i ^ index n i) = first y * ∏ j, suffix y j ^ n j
  simp only [index,pow_add,prod_mul_distrib,← prod_pow_eq_pow_sum]
  unfold first suffix
  congr 1
  rw [Finset.prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp

lemma suffix_lt {r : ℕ} (y : Fin r → ℝ) (hy : ∀ i, 0 < y i ∧ y i < 1) (j : Fin r) :
    0 ≤ suffix y j ∧ suffix y j < 1 := by
  have hp (i : Fin r) (_ : i ∈ univ) : 0 < (if j ≤ i then y i else 1) :=
    by split <;> first | exact (hy i).1 | exact zero_lt_one
  have hl (i : Fin r) (_ : i ∈ univ) : (if j ≤ i then y i else 1) ≤ 1 :=
    by split <;> first | exact (hy i).2.le | exact le_rfl
  refine ⟨(prod_pos hp).le,?_⟩
  have h := prod_lt_prod₀ hp hl ⟨j,mem_univ _,by simpa using (hy j).2⟩
  simpa [suffix] using h

lemma block_lt (hs : Admissible s) (x : Fin s.sum → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (i : Fin s.length) : 0 < block s x i ∧ block s x i < 1 := by
  have h : 0 < s.get i := hs.1 _ (List.get_mem _ _)
  have hp (l : Fin (s.get i)) (_ : l ∈ univ) : 0 < x (pos s ⟨i,l⟩) := (hx _).1
  have hl (l : Fin (s.get i)) (_ : l ∈ univ) : x (pos s ⟨i,l⟩) < 1 := (hx _).2
  have he : (univ : Finset (Fin (s.get i))).Nonempty := ⟨⟨0,h⟩,mem_univ _⟩
  exact ⟨prod_pos hp,by simpa [block] using prod_lt_prod_of_nonempty₀ hp hl he⟩

theorem piece_sum (hs : Admissible s) (x : Fin s.sum → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1) :
    (∑' m : Inc s.length, piece s m x) = expression s x := by
  have h := geometric_product (suffix (block s x)) (suffix_lt _ (block_lt hs x hx))
  rw [← (gaps s.length).tsum_eq]
  simp_rw [split_piece]
  rw [tsum_mul_left,h.tsum_eq,expression,div_eq_mul_inv,Finset.prod_inv_distrib]

end ChowlaMilnor.Multiple
