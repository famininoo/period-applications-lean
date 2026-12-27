import Poly.Depth
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# The standard matrix as a geometric quotient

Select the empty word with sign +1, and the words 0^(i-1)1 with sign −1.
The explicit rotated frame proves the resulting map respects the rational
Betti structures. Its rows have the required homogeneous degrees.
-/
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open Matrix

noncomputable section
namespace Polylog
namespace Frame
variable {ξ : ℂˣ} {n : ℕ}

def pick (n : ℕ) (i : Fin (n+1)) : Word Bool n :=
  ⟨if i.val=0 then [] else tail (i.val-1), by
    rw [Bound.fin_allows]
    split
    · simp
    · rw [tail_length]; omega⟩

lemma pick_length (i : Fin (n+1)) : (pick n i).val.length = i.val := by
  simp only [pick]
  split
  · simp_all
  · rw [tail_length];omega

lemma pick_injective (n : ℕ) : Function.Injective (pick n) := by
  intro i j e
  exact Fin.ext (by rw [← pick_length i,← pick_length j,e])

lemma pick_zero (n : ℕ) : (pick n 0).val = [] := rfl

lemma pick_succ (i : Fin n) : (pick n i.succ).val = tail i.val := by
  simp [pick]

def sign (i : Fin (n+1)) : ℂ := if i.val=0 then 1 else -1

def proj (n : ℕ) : Matrix (Fin (n+1)) (Word Bool n) ℂ :=
  Matrix.of fun i j => if pick n i = j then sign i else 0

lemma proj_apply (x : Word Bool n → ℂ) (i : Fin (n+1)) :
    (proj n *ᵥ x) i = sign i * x (pick n i) := by
  simp [proj,mulVec,dotProduct]

lemma proj_surjective (n : ℕ) : Function.Surjective (proj n).mulVec := by
  intro v
  let w := Function.extend (pick n) (fun i => sign i * v i) (fun _ => 0)
  refine ⟨w,funext fun i => ?_⟩
  rw [proj_apply]
  unfold w
  rw [(pick_injective n).extend_apply]
  simp [sign]
  split <;> simp

lemma frame_value (hξ : Tangent.Clear (liPole ξ)) (l : Word Bool n) (i : Fin (n+1)) :
    (proj n *ᵥ (matrix hξ n).P.val.col l) i =
      sign i * (tatePeriod^l.val.length * column ξ l.val (pick n i).val) := by
  rw [proj_apply]
  rfl

lemma frame_zero (hξ : Tangent.Clear (liPole ξ)) {l : Word Bool n} (hl : l.val=[]) :
    proj n *ᵥ (matrix hξ n).P.val.col l = (standard ξ n).P.val.col 0 := by
  funext i
  rw [frame_value]
  change _ = (standard ξ n).P i 0
  rw [standard_zero,hl]
  cases i using Fin.cases with
  | zero => rw [pick_zero,column_empty hξ];simp [sign]
  | succ i =>
    rw [pick_succ]
    simp [sign,column,pathLi,tail]

lemma frame_tail (hξ : Tangent.Clear (liPole ξ)) {l : Word Bool n} (j : Fin n) (hl : l.val=tail j.val) :
    proj n *ᵥ (matrix hξ n).P.val.col l = -(standard ξ n).P.val.col j.succ := by
  funext i
  rw [frame_value]
  change _ = -(standard ξ n).P i j.succ
  rw [standard_pos ξ n i j.succ (by simp),hl]
  cases i using Fin.cases with
  | zero => rw [pick_zero,column_empty hξ];simp [sign]
  | succ i =>
    rw [pick_succ,column_nonempty hξ (tail_ne _) _,prod_tail]
    simp only [sign,Fin.val_succ,Nat.succ_ne_zero,ite_false,tail_length,
      Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
    split <;> ring

lemma frame_else (hξ : Tangent.Clear (liPole ξ)) {l : Word Bool n} (hl : l.val≠[])
    (ho : ∀ j, l.val ≠ tail j) :
    proj n *ᵥ (matrix hξ n).P.val.col l = 0 := by
  funext i
  rw [frame_value]
  cases i using Fin.cases with
  | zero => rw [pick_zero,column_empty hξ];simp [hl]
  | succ i =>
    rw [pick_succ,column_nonempty hξ hl _,prod_other ξ l.val ho]
    simp

lemma frame_hom (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) :
    (matrix hξ n).DHom (standard ξ n) (proj n) := by
  refine TMatrix.DHom.of_col ?_ (fun j => ?_)
  · intro i j h
    rw [proj, Matrix.of_apply,ite_eq_right]
    rintro rfl
    change (i.val:ℤ) - ((pick n i).val.length:ℤ) ≠ 0 at h
    simp [pick_length] at h
  · by_cases hj : j.val=[]
    · rw [frame_zero hξ hj]
      exact TMatrix.col_mem_bet _ _
    by_cases ht : ∃ k, j.val=tail k
    · obtain ⟨k,hk⟩ := ht
      have hkn : k<n := by
        have h' := j.isLe
        rw [Bound.fin_allows,hk,tail_length] at h'
        exact h'
      rw [frame_tail hξ ⟨k,hkn⟩ hk]
      exact neg_mem (TMatrix.col_mem_bet _ _)
    · rw [frame_else hξ hj (not_exists.mp ht)]
      exact zero_mem _

lemma path_hom_clear [FreeLine] (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) :
    (liMatrix ξ n).DHom (standard ξ n) (proj n) where
  deg := (frame_hom hξ n).deg
  mem := by rw [← bet_eq hξ];exact (frame_hom hξ n).mem

lemma path_hom [FreeLine] (hξ : ‖(ξ:ℂ)‖≤1) (n : ℕ) :
    (liMatrix ξ n).DHom (standard ξ n) (proj n) :=
  path_hom_clear (Tangent.liPole_clear ξ hξ) n

end Frame

/-- The ordinary depth-one polylogarithm matrix, at every algebraic
endpoint in the punctured closed unit disk, is geometric. -/
theorem standard_geometric [FreeLine] (hp : PathConjugates)
    {ξ : ℂˣ} (hq : (ξ:ℂ) ∈ qbar) (hξ : ‖(ξ:ℂ)‖ ≤ 1) (n : ℕ) :
    HGeometric (standard ξ n).toSys :=
  (archRule qbar).closed.epi (li_geometric hp hq n) (Frame.path_hom hξ n).isHom
    (TMatrix.msurj_toBet.mpr (Frame.proj_surjective n))

end Polylog
