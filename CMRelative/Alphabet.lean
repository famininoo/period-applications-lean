import CMRelative.Matroid
import CMRelative.Character

/-!
# Independent coordinates over the full field of low-dimensional periods

Each weight uses all noncritical characters at an arbitrarily chosen level.
No primitivity assumption is needed. Different weights can reuse a level.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Strict.Motion (base pi_mem)
namespace ChowlaMilnor.Relative

variable {d : ℕ}

/-- Simultaneous relative algebraic independence of noncritical L-values. -/
theorem noncritical_values {J : Type} {k q : J → ℕ} [∀ j, NeZero (q j)]
    (hk : ∀ j, 2 ≤ k j) (hd : ∀ j, d < k j) (hi : Function.Injective k) :
    AlgebraicIndependent (base d) (fun p : Σ j, Noncritical (q j) (k j) =>
      L (k p.1) p.2.val) := by
  let I := fun j => Noncritical (q j) (k j)
  let f := fun j (χ : I j) => row (base d) (k j) χ.val
  have h := (rows_iff (I:=I) (q:=q) hk hd hi f).mpr
    (fun j => independent_rows (base d) (k j))
  have he : (fun p : Σ j, I j => form (k p.1) (f p.1 p.2)) =
      (fun p : Σ j, I j => L (k p.1) p.2.val) := by
    funext p
    exact form_row (base d) (hk p.1) p.2.val
  rw [he] at h
  exact h

abbrev Weight (d : ℕ) := {k : ℕ // 2 ≤ k ∧ d < k}

abbrev Index (d N : ℕ) := Σ k : Weight d, Noncritical N k.val

def coordinate {d N : ℕ} [NeZero N] (i : Index d N) : ℂ := L i.1.val i.2.val

theorem coordinates (d N : ℕ) [NeZero N] :
    AlgebraicIndependent (base d) (@coordinate d N _) :=
  noncritical_values (k:=fun k : Weight d => k.val) (q:=fun _ => N)
    (fun k => k.property.1) (fun k => k.property.2) Subtype.val_injective

end ChowlaMilnor.Relative
