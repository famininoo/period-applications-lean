import Poly.Values
import Power.Boundary

/-!
# A uniform path proof of the strong polylogarithm conjecture

At weight one the independence assumption excludes both zero and
the logarithmic pole. The same radial path supplies this first weight.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate

noncomputable section
namespace Polylog

theorem direct_value [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    {ι : Type} {k : ℕ} (hk : 1 ≤ k) (z : ι → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (z i)) (hn : ∀ i, ‖z i‖ ≤ 1)
    (hi : LinearIndependent ℚ (fun i => value k (z i))) :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ι => i.elim 1 (fun a => value k (z a))) := by
  refine adjoin_one (r:=(k:ℤ)) (by omega) (fun i => ?_) hi
  by_cases he : k=1
  · subst k
    have h0 : z i ≠ 0 := fun h => hi.ne_zero i (by simp [value,h])
    have h1 : z i ≠ 1 := fun h => hi.ne_zero i (by simp [value,h])
    let x := Units.mk0 _ h0
    have hx : ‖(x:ℂ)‖ ≤ 1 := hn i
    have hg := standard_geometric hp (ξ:=x) (mem_algebraicClosure_iff.mpr (ha i)) hx 1
    refine ⟨.of (Fin 2),standard x 1,hg,1,?_,_,TMatrix.col_mem_bet _ 0,?_⟩
    · simp
    · change (standard x 1).P.val 1 0 = value 1 (z i)
      rw [standard_zero,value,ite_eq_left rfl]
      exact Power.radial_log hx h1
  · rw [value,ite_eq_right he]
    exact series_period hp (by omega) (hn i) (ha i)

end Polylog
