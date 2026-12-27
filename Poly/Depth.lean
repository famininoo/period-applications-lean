import Poly.Frame

/-!
# Extracting depth one from the rotated word frame
The vanishing of pure-zero coefficients adapts the corresponding lemma in
OpenAI's LiStep.lean (0364b3e06d1c, Apache-2.0) to any clear endpoint.
-/
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open OAI.NumberTheory.Transcendence.Curves.Series
open OAI.NumberTheory.Transcendence.MixedTate

noncomputable section
namespace Polylog.Frame
variable {ξ : ℂˣ}

def tail (d : ℕ) : List Bool := List.replicate d false ++ [true]

@[simp] lemma tail_length (d) : (tail d).length=d+1 := by simp [tail]
@[simp] lemma tail_ne (d) : tail d ≠ [] := by simp [tail]
lemma tail_zero : tail 0 = [true] := rfl
lemma tail_succ (d) : tail (d+1)=false :: tail d := by
  rw [tail, List.replicate_succ, List.cons_append, tail]

theorem last_letter (a b : Words ℂ Bool) (d : ℕ) :
    (a * ((X true : Words ℂ Bool) * b)) (tail d) =
      a (List.replicate d false) * aug b := by
  rw [Series.mul_apply _ _ (by trivial), sum_splits]
  rw [Finset.sum_eq_single_of_mem d (by simp)]
  · have h1 : (tail d).take d = List.replicate d false := by
      simp [tail]
    have h2 : (tail d).drop d = [true] := by
      simp [tail]
    rw [h1,h2,X_mul_apply_cons _ _ _ (by trivial),ite_eq_left rfl,aug_apply]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · have hd : (tail d).drop k = false :: tail (d-k-1) := by
        rw [tail,List.drop_append_of_le_length (by simp;omega),List.drop_replicate]
        rw [show d-k=d-k-1+1 by omega,List.replicate_succ,List.cons_append,tail,Nat.add_sub_cancel]
      rw [hd,X_mul_apply_cons _ _ _ (by trivial),ite_eq_right (by decide),mul_zero]
    · rw [List.drop_eq_nil_of_le (by rw [tail_length];omega),← aug_apply,map_mul]
      simp

theorem true_start (ξ : ℂˣ) (l : List Bool) (d : ℕ) :
    ((true::l).map (generator ξ)).prod (tail d) =
      if l=[] then Complex.log (ξ:ℂ)^d / (d.factorial:ℂ) else 0 := by
  rw [List.map_cons,List.prod_cons,generator,mul_assoc,mul_assoc,last_letter,
    log_coefficient,map_mul,(crossing ξ).aug,aug_prod,one_mul]
  split <;> simp

theorem prod_tail (ξ : ℂˣ) (j d : ℕ) :
    ((tail j).map (generator ξ)).prod (tail d) =
      if j ≤ d then Complex.log (ξ:ℂ)^(d-j) / ((d-j).factorial:ℂ) else 0 := by
  induction j generalizing d with
  | zero =>
    rw [tail_zero,true_start]
    simp
  | succ j ih =>
    rw [tail_succ j,List.map_cons,List.prod_cons,generator]
    cases d with
    | zero =>
      rw [tail_zero,X_mul_apply_cons _ _ _ (by trivial)]
      simp
    | succ d =>
      rw [tail_succ,X_mul_apply_cons _ _ _ (by trivial),ite_eq_left rfl,ih]
      simp

theorem prod_other (ξ : ℂˣ) (l : List Bool) (h : ∀ j, l ≠ tail j) (d : ℕ) :
    (l.map (generator ξ)).prod (tail d) = 0 := by
  induction l generalizing d with
  | nil => simp [Series.one_apply]
  | cons b l ih =>
    cases b with
    | true =>
      have ne : l ≠ [] := fun e => h 0 (by rw [e,tail_zero])
      rw [true_start,ite_eq_right ne]
    | false =>
      have ht : ∀ j, l ≠ tail j :=
        fun j e => h (j+1) (by rw [e,tail_succ])
      rw [List.map_cons,List.prod_cons,generator]
      cases d with
      | zero => rw [tail_zero,X_mul_apply_cons _ _ _ (by trivial),ite_eq_right (by decide)]
      | succ d => rw [tail_succ,X_mul_apply_cons _ _ _ (by trivial),ite_eq_left rfl,ih ht]

private lemma pure_zero (hξ : Tangent.Clear (liPole ξ)) (k : ℕ) :
    straight (liPole ξ) (List.replicate k false) = if k=0 then 1 else 0 := by
  split
  · subst k
    exact (traverse_straight hξ).aug
  · rename_i hk
    have h := (shuffle_straight hξ).factorial_mul_replicate false k
    rw [straight_letter hξ _ (.inl rfl), zero_pow hk, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)

lemma column_nonempty (hξ : Tangent.Clear (liPole ξ)) {l : List Bool} (hl : l≠[]) (d : ℕ) :
    column ξ l (tail d) = (l.map (generator ξ)).prod (tail d) := by
  rw [column,Series.mul_apply _ _ (by trivial),sum_splits]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have he : straight (liPole ξ) [] = 1 := (traverse_straight hξ).aug
    simp [he]
  · intro k _ hk
    by_cases hkd : k ≤ d
    · rw [tail,List.take_append_of_le_length (by simpa),List.take_replicate,
        pure_zero hξ,min_eq_left hkd, ite_eq_right hk,zero_mul]
    · rw [List.drop_eq_nil_of_le (by rw [tail_length];omega),← aug_apply,aug_prod,
        ite_eq_right hl,mul_zero]

lemma column_empty (hξ : Tangent.Clear (liPole ξ)) (l : List Bool) :
    column ξ l [] = if l=[] then 1 else 0 := by
  rw [← aug_apply,column,map_mul,(traverse_straight hξ).aug,one_mul,aug_prod]

end Polylog.Frame
