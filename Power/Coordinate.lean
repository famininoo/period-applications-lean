import Power.Projection
import Poly.Values

/-!
# A coordinate derivation for each logarithmic symbol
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

/-- All nonzero algebraic points in the closed disk. The second case
allows treatment of the point 1 by torsion, bypassing the pole at weight one. -/
def Point (x : ℂˣ) : Prop := Disk x ∨ IsOfFinOrder x

theorem closed_of_torsion {x : ℂˣ} (hx : IsOfFinOrder x) : Closed x := by
  have h := Units.isOfFinOrder_val.mpr hx
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  exact ⟨mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow hn (by rw [he];exact isAlgebraic_one)),h.norm_eq_one.le⟩

theorem Point.closed {x : ℂˣ} (hx : Point x) : Closed x :=
  hx.elim Disk.closed closed_of_torsion

theorem point_iff_closed {x : ℂˣ} : Point x ↔ Closed x := by
  refine ⟨Point.closed,fun hx => ?_⟩
  by_cases he : (x:ℂ) = 1
  · exact Or.inr (show IsOfFinOrder x by rw [show x=1 from Units.ext he]; exact .one)
  · exact Or.inl ⟨hx.1,hx.2,he⟩

theorem torsion_left (f : Direction) {x : ℂˣ} (hx : IsOfFinOrder x) :
    f.val (leftLog x) = 0 := by
  obtain ⟨r,hr⟩ := log_rat_of_fin_order x hx
  rw [leftLog,hr,map_smul,f.property,smul_zero]

theorem torsion_symbol {x : ℂˣ} (hx : IsOfFinOrder x) : symbol x = 0 := by
  funext u
  simp [symbol,torsion_left _ hx]

abbrev Axes := Direction × Direction × Direction

/-- The symbol in weight m+2, evaluated against three rational directions.
The first direction is repeated m times. -/
def tensor (m : ℕ) (x : ℂˣ) (u : Axes) : ℚ :=
  u.1.val (leftLog x)^m * symbol x u.2

theorem nest_tensor {f g h : Direction} {A B C : CDer}
    (ha : First f A) (hb : First g B) (hc : First h C)
    {x : ℂˣ} (hx : Point x) (m : ℕ) :
    nest A B C m (pathLi (m+1) x) = (tensor m x (h,f,g):ℂ) := by
  rcases hx with hx|hx
  · rw [ha.nest_symbol hb hc hx]
    simp only [tensor,Rat.cast_mul,Rat.cast_pow]
  · rw [ha.nest_value hb hc (closed_of_torsion hx)]
    simp [tensor,torsion_symbol hx,torsion_left _ hx]

structure Coordinate (m : ℕ) (u : Axes) (F : CDer) : Prop where
  short : shortField HGeometric ≤ F.constField
  mzv : mzvField ≤ F.constField
  formula : ∀ {x}, Point x → ∀ n, F (series (n+2) (x:ℂ)) =
    if n = m then (tensor m x u:ℂ) else 0

theorem pure_coordinate [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization) (m : ℕ) (u : Axes) :
    ∃ H F, WeightVelocity HGeometric (-2*(m+2:ℤ)) H F ∧
      (∀ n, matrixField qbar (liMatrix 1 n).P ≤ F.constField) ∧
      Coordinate m u F := by
  obtain ⟨A,ha⟩ := choose_first hp hlog u.2.1
  obtain ⟨B,hb⟩ := choose_first hp hlog u.2.2
  obtain ⟨C,hc⟩ := choose_first hp hlog u.1
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*(m+2:ℤ)) (nest A B C m)
  have hm (j : ℕ) : matrixField qbar (liMatrix 1 j).P ≤ F.constField :=
    preserve_zero _ (Paths.liMatrix_match hp 1 j).fst hF
      (nest_kills _ m (ha.matrix j) (hb.matrix j) (hc.matrix j))
  refine ⟨_,F,hF,hm,hF.short_le (by omega),Paths.mzvField_le hr _ hm,?_⟩
  · intro x hx n
    rw [series_eq_path hx.closed.2 (by omega),show n+2-1=n+1 by omega,
      project_path (nest_zero ha.tau hb.tau hc.tau m) (ha.nest_log hb hc hx.closed m)
        hF (n+1) (hx.closed.geometric hp _)]
    by_cases hn : n=m
    · subst n
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact nest_tensor ha hb hc hx m
    · rw [ite_eq_right (by omega : n+1≠m+1),ite_eq_right hn]

theorem choose_coordinate [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization) (m : ℕ) (u : Axes) :
    ∃ F, Coordinate m u F := by
  obtain ⟨_,F,_,_,h⟩ := pure_coordinate hp hlog hr m u
  exact ⟨F,h⟩

end Polylog.Power
