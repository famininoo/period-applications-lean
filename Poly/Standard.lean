import OAI.NumberTheory.Transcendence.Curves.Integrals.LiStep

/-!
# The standard polylogarithm comparison matrix

Index zero is the unit quotient. Row i>0 starts with Li_i(z).
The regularized entry at z=1, i=1 is the upstream tangential path value.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate

noncomputable section
namespace Polylog

def entry (ξ : ℂˣ) (i j : ℕ) : ℂ :=
  if j=0 then
    if i=0 then 1 else pathLi (i-1) ξ
  else if j ≤ i then
    tatePeriod^j * Complex.log (ξ:ℂ) ^ (i-j) / (Nat.factorial (i-j):ℂ)
  else 0

def standard (ξ : ℂˣ) (n : ℕ) : TMatrix (Fin (n+1)) :=
  .ofMatrix (fun i => (i.val:ℤ))
    (Matrix.of fun i j => entry ξ i.val j.val) (by
      intro i j h
      change (i.val:ℤ) ≤ (j.val:ℤ) at h
      rw [Matrix.of_apply,entry]
      by_cases hij : i=j
      · subst j
        rw [ite_eq_left rfl]
        by_cases hi : i.val=0
        · simp [hi]
        · simp [hi]
      · have hj : j.val ≠ 0 := by omega
        have hn : ¬ j.val ≤ i.val := by omega
        rw [ite_eq_right hj,ite_eq_right hn,ite_eq_right hij])

@[simp]
theorem standard_deg (ξ : ℂˣ) (n : ℕ) (i : Fin (n+1)) :
    (standard ξ n).deg i = (i.val:ℤ) := rfl

theorem standard_P (ξ : ℂˣ) (n : ℕ) (i j : Fin (n+1)) :
    (standard ξ n).P i j = entry ξ i.val j.val := rfl

theorem standard_zero (ξ : ℂˣ) (n : ℕ) (i : Fin (n+1)) :
    (standard ξ n).P i 0 = if i.val=0 then 1 else pathLi (i.val-1) ξ := rfl

theorem standard_pos (ξ : ℂˣ) (n : ℕ) (i j : Fin (n+1)) (hj : j.val≠0) :
    (standard ξ n).P i j =
      if j.val ≤ i.val then
        tatePeriod^j.val * Complex.log (ξ:ℂ) ^ (i.val-j.val) / (Nat.factorial (i.val-j.val):ℂ)
      else 0 := by
  rw [standard_P,entry,ite_eq_right hj]

end Polylog
