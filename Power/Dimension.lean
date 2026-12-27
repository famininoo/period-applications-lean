import Power.High

/-!
# Joint algebraic independence above any dimension cutoff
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

/-- In addition to the common base, adjoin all periods expressible with
at most r integration variables and all polylogarithms of weight ≤ r
at any of the allowed algebraic arguments. -/
def ground (r : ℕ) : IntermediateField qbar ℂ :=
  baseField ⊔ Strict.Motion.base r ⊔ IntermediateField.adjoin qbar
    {z | ∃ (m : ℕ) (x : ℂˣ), m+2 ≤ r ∧ Point x ∧ z = series (m+2) (x:ℂ)}

theorem base_le_ground (r : ℕ) : baseField ≤ ground r := le_sup_left.trans le_sup_left

theorem dim_le_ground (r : ℕ) : Strict.Motion.base r ≤ ground r :=
  le_sup_right.trans le_sup_left

theorem lower_mem {x : ℂˣ} {r n : ℕ} (hx : Point x) (hn : n+2 ≤ r) :
    series (n+2) (x:ℂ) ∈ ground r :=
  (le_sup_right : IntermediateField.adjoin qbar _ ≤ ground r)
    (IntermediateField.subset_adjoin _ _ ⟨n,x,hn,hx,rfl⟩)

theorem Coordinate.ground_le {t : Test} {G : CDer} (hg : Coordinate t.1 t.2 G)
    (hl : Strict.Motion.base (t.1+1) ≤ G.constField) {r : ℕ} (hr : r < t.1+2) :
    ground r ≤ G.constField := by
  refine sup_le (sup_le (hg.kills (t:=t)) ((base_mono (by omega : r≤t.1+1)).trans hl))
    (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨n,x,hn,hx,rfl⟩
  apply CDer.mem_constField.mpr
  rw [hg.formula hx,ite_eq_right (by omega)]

variable {ι : Type} {n : ι → ℕ} {x : ι → ℂˣ} {r : ℕ}

theorem restrict_field {K L : IntermediateField qbar ℂ} (h : K ≤ L)
    {z : ι → ℂ} (hi : AlgebraicIndependent L z) : AlgebraicIndependent K z := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hi.restrictScalars (algebraMap K L).injective

theorem graded_of_relative (hx : ∀ i, Point (x i))
    (ha : AlgebraicIndependent (ground r) (fun i => series (n i + 2) (x i:ℂ))) :
    LinearIndependent ℚ (fun i => graded (n i) (x i)) := by
  exact graded_of_independent (n:=n) hx (restrict_field (base_le_ground r) ha)

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization)

include hp hlog hr in
theorem relative_test (r : ℕ) (t : Test) :
    ∃ G : CDer, ground r ≤ G.constField ∧ ∀ {x : ℂˣ}, Point x →
      ∀ n, r < n+2 → G (series (n+2) (x:ℂ)) = (graded n x t:ℂ) := by
  by_cases he : r < t.1+2
  · obtain ⟨G,hg,hl⟩ := low_coordinate hp hlog hr t.1 t.2
    exact ⟨G,hg.ground_le (t:=t) hl he,fun hx n _ => hg.read (t:=t) hx n⟩
  refine ⟨0,fun _ _ => rfl,?_⟩
  intro x _ n hn
  rw [graded,ite_eq_right (by omega : n ≠ t.1),Rat.cast_zero]
  rfl

include hp hlog hr in
theorem relative_criterion (hx : ∀ i, Point (x i)) (hn : ∀ i, r < n i+2) :
    AlgebraicIndependent (ground r) (fun i => series (n i + 2) (x i:ℂ)) ↔
    LinearIndependent ℚ (fun i => graded (n i) (x i)) := by
  refine ⟨graded_of_relative hx,fun hi => ?_⟩
  choose d hd hv using relative_test hp hlog hr r
  apply CDer.algebraicIndependent_of_linearIndependent (dd:=d) hd
  convert independent_cast _ hi using 1
  funext i t
  exact hv t (hx i) (n i) (hn i)

include hp hlog hr in
theorem relative_tower (hx : ∀ i, Point (x i))
    (hi : LinearIndependent ℚ (fun i => symbol (x i))) (r : ℕ) :
    AlgebraicIndependent (ground r) (fun p : ι × {n : ℕ // r < n+2} =>
      series (p.2.val+2) (x p.1:ℂ)) := by
  apply (relative_criterion hp hlog hr (n:=fun p : ι × {n : ℕ // r < n+2} => p.2.val)
    (x:=fun p => x p.1) (fun p => hx p.1) (fun p => p.2.property)).mpr
  exact (tower_symbols hi).comp (fun p : ι × {n : ℕ // r < n+2} => (p.1,p.2.val))
    (fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2))

end Polylog.Power
