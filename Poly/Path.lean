import Poly.Standard
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li

/-!
# The arbitrary endpoint case of the polylogarithm path matrix

The proof of the straight-path assertion adapts OpenAI's
Curves/Integrals/LiStep.lean at commit 0364b3e06d1c, Apache-2.0.
The starting tangent is kept, so it suffices that the path's interior
misses the two poles.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open OAI.NumberTheory.Transcendence.Curves.Series
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix

noncomputable section
namespace Polylog
variable {ξ : ℂˣ}

theorem li_geometric [FreeLine] (hp : PathConjugates) (hq : (ξ:ℂ) ∈ qbar) (n : ℕ) :
    HGeometric (liMatrix ξ n).toSys := by
  have h := OrdinaryPairs.liMatrix (K:=qbar) (@hp 1)
    (TMatrix.correspondence_matches HConjugateBase.closed 1)
    (ξ:=ξ) (η:=ξ) rfl hq n
  exact h.fst

theorem li_straight [FreeLine] (hξ : ‖(ξ:ℂ)‖ ≤ 1) (n : ℕ) :
    (fun w => straight (liPole ξ) w.val) ∈ (liMatrix ξ n).bet := by
  have h := (pathMatrix_mem_bet ..).mpr
    ((traverse_straight (liPole_clear ξ hξ)).mem n)
  convert h using 1
  funext w
  rw [coeff_eq, trunc_apply _ _ w.isLe]

theorem series_path (hξ : ‖(ξ:ℂ)‖ ≤ 1) {k : ℕ} (hk : 2≤k) :
    HasSum (fun m : ℕ => (ξ:ℂ)^m / (m:ℂ)^k) (pathLi (k-1) ξ) := by
  have h := hasSum_pathLi hξ (k-1) (by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using h

theorem li_row [FreeLine] (hξ : ‖(ξ:ℂ)‖ ≤ 1) (d : ℕ) :
    ∃ i : Word Bool (d+1), (liMatrix ξ (d+1)).deg i = (d:ℤ)+1 ∧
     ∃ r : Word Bool (d+1) → ℚ,
       ((liMatrix ξ (d+1)).P.val *ᵥ fun j => (r j:ℂ)) i = pathLi d ξ := by
  let w : Word Bool (d+1) := ⟨List.replicate d false ++ [true],by simp⟩
  obtain ⟨r,hr⟩ := (TMatrix.mem_bet_iff_mulVec ..).mp (neg_mem (li_straight hξ (d+1)))
  refine ⟨w,?_,r,?_⟩
  · simp [liMatrix,pathMatrix_deg,w]
  · exact congrFun hr w

end Polylog
