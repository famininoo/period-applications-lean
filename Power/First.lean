import Power.Associator
import Power.Boundary

/-!
# Degree-one derivations and their iterated action on polylogarithms
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
namespace Polylog.Power

structure First (f : Direction) (A : CDer) : Prop where
  tau : A tatePeriod = 0
  matrix : ∀ n, matrixField qbar (liMatrix 1 n).P ≤ A.constField
  log : ∀ {x}, Closed x → A (leftLog x) = (f.val (leftLog x):ℂ)
  lower : ∀ {x}, Closed x → ∀ j : ℕ,
    A (pathLi (j+1) x) = (f.val (leftLog x):ℂ) * pathLi j x
  initial : ∀ {x}, Disk x → A (pathLi 0 x) = (f.val (rightLog x):ℂ)

theorem choose_first [FreeLine] [GeometricGeneric]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0}) (f : Direction) :
    ∃ A : CDer, First f A := by
  obtain ⟨D,hd,hd'⟩ := direction_derivative hlog f
  obtain ⟨A,ha⟩ := choose_part 1 D
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  refine ⟨A,ha.tau (h1.geometric hp 1),first_associator hp ha hd,?_,?_,?_⟩
  · intro x hx
    exact (ha.logarithm hd (hx.geometric hp)).trans (hd' _ hx.log_mem)
  · intro x hx j
    rw [ha.lower hd (hx.geometric hp),hd' (Complex.log (x:ℂ)) hx.log_mem]
    rfl
  · intro x hx
    rw [ha.high hd (Or.inl rfl) (hx.closed.geometric hp 1),radial_log hx.2.1 hx.2.2]
    exact hd' _ hx.log_mem

variable {A B C : CDer} {f g h : Direction}

theorem First.nest_log (ha : First f A) (hb : First g B) (hc : First h C)
    {x : ℂˣ} (hx : Closed x) (m : ℕ) : nest A B C m (leftLog x) = 0 := by
  apply nest_constants
  · rw [ha.log hx]; exact SubfieldClass.ratCast_mem qbar _
  · rw [hb.log hx]; exact SubfieldClass.ratCast_mem qbar _
  · rw [hc.log hx]; exact SubfieldClass.ratCast_mem qbar _

theorem First.nest_value (ha : First f A) (hb : First g B) (hc : First h C)
    {x : ℂˣ} (hx : Closed x) (m : ℕ) :
    nest A B C m (pathLi (m+1) x) =
      (h.val (leftLog x):ℂ)^m * ((f.val (leftLog x):ℂ)*B (pathLi 0 x) -
        (g.val (leftLog x):ℂ)*A (pathLi 0 x)) :=
  nest_top (L:=fun j => pathLi j x) (A:=A) (B:=B) (C:=C) (SubfieldClass.ratCast_mem qbar _) (SubfieldClass.ratCast_mem qbar _) (SubfieldClass.ratCast_mem qbar _)
    (ha.lower hx) (hb.lower hx) (hc.lower hx) m

theorem First.nest_symbol (ha : First f A) (hb : First g B) (hc : First h C)
    {x : ℂˣ} (hx : Disk x) (m : ℕ) :
    nest A B C m (pathLi (m+1) x) =
      (h.val (leftLog x):ℂ)^m * (symbol x (f,g):ℂ) := by
  rw [ha.nest_value hb hc hx.closed, ha.initial hx, hb.initial hx]
  simp only [symbol,Rat.cast_sub,Rat.cast_mul]

end Polylog.Power
