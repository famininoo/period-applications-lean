import Power.Rank

/-!
# A single exterior-square test for the whole tower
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

variable {ι : Type} {x : ι → ℂˣ}

private def slice (n : ℕ) (h : Direction) :
    (Test → ℚ) →ₗ[ℚ] (Direction × Direction → ℚ) where
  toFun v := fun u => v (n,h,u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slice_graded (n m : ℕ) (h : Direction) (a : ℂˣ) :
    slice n h (graded m a) =
      if m=n then h.val (leftLog a)^m • symbol a else 0 := by
  funext u
  by_cases he : m=n <;> simp [slice,graded,tensor,he]

theorem tower_symbols (hi : LinearIndependent ℚ (fun i => symbol (x i))) :
    LinearIndependent ℚ (fun p : ι × ℕ => graded p.2 (x p.1)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p hp
  obtain ⟨h,hn⟩ := exists_direction hi p.1
  obtain ⟨L,hL⟩ := Fields.exists_linearMap hi (fun i => if i=p.1 then (1:ℚ) else 0)
  let f := L.comp (slice p.2 h)
  have he := congrArg f hc
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem p hp] at he
  · rw [map_smul,LinearMap.comp_apply,slice_graded,ite_eq_left rfl,
      map_smul,hL,ite_eq_left rfl,smul_eq_mul,smul_eq_mul,mul_one] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hn)
  · intro q _ hq
    rw [map_smul,LinearMap.comp_apply,slice_graded]
    split
    · rename_i h₂
      have h₁ : q.1 ≠ p.1 := fun e => hq (Prod.ext e h₂)
      rw [map_smul,hL,ite_eq_right h₁,smul_zero,smul_zero]
    · rw [map_zero,smul_zero]

theorem wedge_of_weight_two (hi : LinearIndependent ℚ (fun i => graded 0 (x i))) :
    LinearIndependent ℚ (fun i => symbol (x i)) := by
  rw [linearIndependent_iff']
  intro s c hc
  apply linearIndependent_iff'.mp hi s c
  funext t
  by_cases h : 0=t.1
  · simpa [Finset.sum_apply,graded,tensor,← h] using congrFun hc t.2.2
  · simp [Finset.sum_apply,graded,h]

/-- The logarithmic wedges of an arbitrary family are independent over
the rationals if and only if all its polylogarithm values, with weights
two and above as a separate index, are jointly algebraically independent
over the base field. -/
theorem wedge_criterion [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization) (hx : ∀ i, Point (x i)) :
    AlgebraicIndependent baseField (fun p : ι × ℕ => series (p.2+2) (x p.1:ℂ)) ↔
    LinearIndependent ℚ (fun i => symbol (x i)) := by
  constructor
  · intro h
    have h₀ : AlgebraicIndependent baseField (fun i => series (0+2) (x i:ℂ)) :=
      h.comp (fun i => (i,0)) (fun _ _ e => congrArg Prod.fst e)
    exact wedge_of_weight_two (graded_of_independent (n:=fun _ => 0) hx h₀)
  · intro hi
    exact (rank_criterion hp hlog hr (n:=fun p : ι × ℕ => p.2)
      (x:=fun p => x p.1) (fun p => hx p.1)).mpr (tower_symbols hi)

end Polylog.Power
