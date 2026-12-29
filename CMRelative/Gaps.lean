import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Gap variables for strictly increasing tuples and geometric products -/

noncomputable section
open Finset
namespace ChowlaMilnor.Multiple

abbrev Inc (r : ℕ) := {m : Fin r → ℕ // StrictMono m}
variable {r : ℕ}

def index (n : Fin r → ℕ) (i : Fin r) : ℕ :=
  i.val + ∑ j : Fin r, if j ≤ i then n j else 0

lemma index_zero (n : Fin (r+1) → ℕ) : index n 0 = n 0 := by
  rw [index,Fin.val_zero,zero_add,Finset.sum_eq_single 0]
  · rw [ite_eq_left le_rfl]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (le_antisymm h (Fin.zero_le _)))
  · simp

lemma index_succ (n : Fin (r+1) → ℕ) (i : Fin r) :
    index n i.succ = index n i.castSucc + 1 + n i.succ := by
  have hii : i.succ.val = i.castSucc.val + 1 := rfl
  have h (j : Fin (r+1)) :
      (if j ≤ i.succ then n j else 0) =
       (if j ≤ i.castSucc then n j else 0) + if j=i.succ then n j else 0 := by
    split_ifs <;> omega
  rw [index,index]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]
  omega

lemma index_strict (n : Fin r → ℕ) : StrictMono (index n) := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [index_succ]
    omega

def tuple (n : Fin r → ℕ) : Inc r := ⟨index n,index_strict n⟩

theorem tuple_bijective (r : ℕ) : Function.Bijective (@tuple r) := by
  cases r with
  | zero =>
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
    exact fun _ => ⟨fun i => Fin.elim0 i,Subsingleton.elim _ _⟩
  | succ r =>
    constructor
    · intro x y e
      have he : ∀ i, index x i = index y i := fun i => congrFun (congrArg Subtype.val e) i
      funext i
      cases i using Fin.cases with
      | zero => simpa only [index_zero] using he 0
      | succ j =>
        have h := he j.succ
        rw [index_succ,index_succ,he j.castSucc] at h
        exact Nat.add_left_cancel h
    intro m
    let n : Fin (r+1) → ℕ := Fin.cons (m.val 0)
      (fun j : Fin r => m.val j.succ - (m.val j.castSucc + 1))
    refine ⟨n,Subtype.ext ?_⟩
    change index n = m.val
    funext i
    induction i using Fin.induction with
    | zero => rw [index_zero];rfl
    | succ j ih =>
      rw [index_succ,ih]
      have ht := Fin.strictMono_iff_lt_succ.mp m.property j
      simp only [n,Fin.cons_succ]
      omega

def gaps (r : ℕ) : (Fin r → ℕ) ≃ Inc r := Equiv.ofBijective tuple (tuple_bijective r)

lemma scalar_product {I J : Type} {f : I → ℝ} {g : J → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hp : 0 ≤ f) (hq : 0 ≤ g) :
    HasSum (fun x : I × J => f x.1 * g x.2) (a*b) := by
  apply HasSum.mul hf hg
  exact Summable.mul_of_nonneg hf.summable hg.summable hp hq

theorem geometric_product (t : Fin r → ℝ) (h : ∀ i, 0 ≤ t i ∧ t i < 1) :
    HasSum (fun n : Fin r → ℕ => ∏ i, t i ^ n i) (∏ i, (1-t i)⁻¹) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have h0 := hasSum_geometric_of_lt_one (h 0).1 (h 0).2
    have ht := ih (fun i => t i.succ) (fun i => h i.succ)
    let f (n : ℕ) := t 0 ^ n
    let g (n : Fin r → ℕ) := ∏ i, t i.succ ^ n i
    have hf' : 0 ≤ f := fun n => pow_nonneg (h 0).1 n
    have hg' : 0 ≤ g := fun n => prod_nonneg (fun i _ => pow_nonneg (h i.succ).1 _)
    have hs := scalar_product (f:=f) (g:=g) h0 ht hf' hg'
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).hasSum_iff.mp
    refine hs.congr_fun ?_
    rintro ⟨m,n⟩
    simp [Fin.prod_univ_succ, Fin.consEquiv,f,g]

end ChowlaMilnor.Multiple
