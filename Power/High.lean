import Power.Wedge
import Strict.Ground

/-!
# Two projections, by total weight and by one Hodge index

On every geometric Tate matrix they agree in the prescribed degree.
The first projection removes short systems. The second removes all
periods with fewer integration variables, preserving the first vanishing.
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

open OAI.NumberTheory.Transcendence.KZ
open Matrix

variable {H F G : CDer} {m : ℕ}

theorem projection_agrees
    (h : WeightVelocity HGeometric (-2*(m+2:ℤ)) H F) (g : Part (m+2) F G)
    {ι : Type} [DecidableEq ι] [Fintype ι] (p : TMatrix ι) (hp : HGeometric p.toSys) :
    p.toSys.velocityR G = p.toSys.velocityR F := by
  ext i j
  rw [g.entry hp]
  split
  · rfl
  · rw [TMatrix.velocity_part (h hp),ite_eq_right (by omega)]

theorem projection_short {d : ℕ} (g : Part d F G)
    (hs : shortField HGeometric ≤ F.constField) :
    shortField HGeometric ≤ G.constField := by
  rw [shortField,Pred.periodField_le_iff] at hs ⊢
  intro ι _ _ X hx
  have hz := (X.velocity_zero_iff F).mpr (hs hx)
  apply (X.velocity_zero_iff G).mp
  ext i j
  rw [(g hx.1).eig i j,hz]
  simp only [wtAct,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
  exact map_zero _

theorem projection_value
    (h : WeightVelocity HGeometric (-2*(m+2:ℤ)) H F) (g : Part (m+2) F G)
    {x : ℂˣ} (n : ℕ) (hp : HGeometric (standard x (n+1)).toSys) :
    G (pathLi n x) = F (pathLi n x) := by
  have he := projection_agrees h g _ hp
  let p := standard x (n+1)
  have hm : matrixField qbar p.P ≤ (G-F).constField := by
    rw [← TMatrix.toSys_P,← RSys.velocityR_zero_iff,map_sub,he,sub_self]
  have hz := matrixField_le_iff.mp hm (Fin.last (n+1)) 0
  rw [CDer.mem_constField,Derivation.sub_apply,sub_eq_zero] at hz
  simpa only [p,standard_zero,Fin.val_last,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel] using hz

theorem low_coordinate [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison]
    [CellCapture] (hp : PathConjugates) (hlog : Exponential.LogAI.{0})
    (hr : Hoffman.Realization) (m : ℕ) (u : Axes) :
    ∃ G, Coordinate m u G ∧ Strict.Motion.base (m+1) ≤ G.constField := by
  obtain ⟨H,F,h,hmat,hF⟩ := pure_coordinate hp hlog hr m u
  obtain ⟨G,g⟩ := choose_part (m+2) F
  have hτ : G tatePeriod = 0 := g.tau (standard_geometric hp (ξ:=1) qbar.one_mem (by simp) _)
  refine ⟨G,⟨projection_short g hF.short,Paths.mzvField_le hr _ (fun j => ?_),?_⟩,
    g.base_le (by omega) hτ⟩
  · rw [← TMatrix.toSys_P,← RSys.velocityR_zero_iff,
      projection_agrees h g _ (Paths.liMatrix_match hp 1 j).fst,
      RSys.velocityR_zero_iff,TMatrix.toSys_P]
    exact hmat j
  · intro x hx n
    rw [← hF.formula hx n,series_eq_path hx.closed.2 (by omega)]
    exact projection_value h g _ (hx.closed.geometric hp _)

end Polylog.Power
