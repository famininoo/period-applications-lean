import DiskTower.Classification
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-!
# The precise exceptional weights and the complementary coefficient field

All lower-dimensional real integrals and every polylogarithm in a weight
outside the tested set may be adjoined. The higher-dimensional integrals
in the definition of the base concern single real rational presentations.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower

/-- Include the values of all the weights outside the test. -/
def complementField (s : Set ℕ) : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | ∃ n : ℕ, n ∉ s ∧ 2 ≤ n ∧
    ∃ y : ℂˣ, Closed y ∧ z = series n (y:ℂ)}

def ambient (r : ℕ) (s : Set ℕ) : IntermediateField qbar ℂ :=
  basic r ⊔ complementField s

theorem complement_le {G : CDer} {s : Set ℕ} {i : ℕ} (hi : i ∈ s) (hn : 2 ≤ i)
    (h : ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, j ≠ i-1 → G (pathLi j y) = 0) :
    complementField s ≤ G.constField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨n,hns,hk,y,hy,rfl⟩
  apply CDer.mem_constField.mpr
  rw [series_eq_path hy.2 hk]
  exact h hy _ (by intro e;exact hns ((show i = n by omega) ▸ hi))

theorem includes_logs (r : ℕ) (s : Set ℕ) : logField ≤ ambient r s :=
  le_sup_right.trans le_sup_left

theorem includes_dimension (r : ℕ) (s : Set ℕ) : Strict.Motion.base r ≤ ambient r s :=
  le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))

local instance : FreeLine := FreeLine.assembled
local instance : GeometricGeneric := PeriodInputs.generic
local instance : FrameMixed := FrameMixed.assembled
local instance : Geo.LogComparison := Geo.LogComparison.assembled
local instance : CellCapture := PeriodInputs.capture
local instance : HComparisonTheorem := HComparisonTheorem.assembled

/-- All and only the indicated weights are jointly algebraically independent.
The index set may be infinite, nonconsecutive, or empty. -/
theorem joint_iff {z : ℂ} (ha : IsAlgebraic ℚ z) (hz : ‖z‖ ≤ 1)
    {s : Set ℕ} {r : ℕ} (hs : ∀ n ∈ s, 2 ≤ n ∧ r < n) :
    AlgebraicIndependent (ambient r s) (fun n : s => series n.val z) ↔
    ∀ n ∈ s, ¬Exceptional z n := by
  constructor
  · intro h n hn e
    exact h.transcendental ⟨n,hn⟩
      (Dilog.Compact.algebraic_of_member (includes_logs r s (e.mem (hs n hn).1)))
  intro h
  apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
  intro i
  obtain ⟨hi,hr⟩ := hs i.val i.property
  have hn : z ≠ 0 := fun e => h i.val i.property (Or.inl e)
  let x := Units.mk0 z hn
  have hx : Closed x := ⟨mem_algebraicClosure_iff.mpr ha,hz⟩
  have hg := active_all PeriodInputs.paths Exponential.LogAI.assembled hx hi (h _ i.property)
  obtain ⟨G,hb,hne,hv⟩ := active_coordinate PeriodInputs.paths hx hg
  have ee : i.val - 2 + 1 = i.val - 1 := by omega
  rw [ee] at hb hne hv
  refine ⟨G,sup_le ((basic_mono (by omega : r ≤ i.val-1)).trans hb)
    (complement_le i.property hi hv),?_,?_⟩
  · change G (series i.val (x:ℂ)) ≠ 0
    rwa [series_eq_path hx.2 hi]
  intro j hj _
  have hm := (hs j.val j.property).1
  change G (series j.val (x:ℂ)) = 0
  rw [series_eq_path hx.2 hm]
  exact hv hx _ (fun h0 => hj (Subtype.ext (by omega)))

theorem log_criterion {z : ℂ} (ha : IsAlgebraic ℚ z) (hz : ‖z‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (series n z ∈ logField ↔ Exceptional z n) ∧
    (IsAlgebraic logField (series n z) ↔ Exceptional z n) ∧
    (IsAlgebraic (ambient (n-1) {n}) (series n z) ↔ Exceptional z n) := by
  have ht (h : ¬ Exceptional z n) : Transcendental (ambient (n-1) {n}) (series n z) := by
    have hj := (joint_iff ha hz (r:=n-1) (s:={n}) (by rintro _ rfl;exact ⟨hn,by omega⟩)).mpr
      (by rintro _ rfl;exact h)
    exact hj.transcendental ⟨n,rfl⟩
  have hm (h : IsAlgebraic logField (series n z)) : Exceptional z n :=
    Classical.byContradiction fun he => restrict_trans (includes_logs _ _) (ht he) h
  exact ⟨⟨fun e => hm (Dilog.Compact.algebraic_of_member e),Exceptional.mem hn⟩,
    ⟨hm,fun e => Dilog.Compact.algebraic_of_member (e.mem hn)⟩,
    ⟨fun e => Classical.byContradiction fun he => ht he e,
      fun e => Dilog.Compact.algebraic_of_member (includes_logs _ _ (e.mem hn))⟩⟩

/-- Joint independence for every multiplicatively independent family.
The lower weight is three except at the four non-torsion exceptional
points of the dilogarithm, where the conclusion starts at four. -/
theorem family {ι : Type} {x : ι → ℂˣ} (hx : ∀ i, Closed (x i))
    (hi : Multiplicative x) (r : ℕ) :
    AlgebraicIndependent (extended r)
      (fun u : {u : ι × ℕ // 3 ≤ u.2 ∧ r < u.2 ∧
        (u.2 = 3 → (x u.1:ℂ) ∉ Dilog.exceptional)} => series u.val.2 (x u.val.1:ℂ)) := by
  classical
  let d := fun i => if (x i:ℂ) ∈ Dilog.exceptional then 1 else 0
  have ha (i) : Active (x i) (d i) := by
    unfold d
    split
    · apply active_three PeriodInputs.paths Exponential.LogAI.assembled (hx i)
      intro h
      obtain ⟨f,hf,_⟩ := log_selector hi i
      exact one_ne_zero (hf.symm.trans (torsion_left f h))
    · exact active_two PeriodInputs.paths Exponential.LogAI.assembled (hx i) (by assumption)
  have hh := independent PeriodInputs.paths Exponential.LogAI.assembled hx hi ha r
  refine hh.comp (fun u : {u : ι × ℕ // 3 ≤ u.2 ∧ r < u.2 ∧
    (u.2 = 3 → (x u.1:ℂ) ∉ Dilog.exceptional)} => ⟨u.val,?_,u.property.2.1⟩)
      (fun _ _ e => Subtype.ext (congrArg (fun t => (t.val : ι × ℕ)) e))
  have h := u.property
  unfold d
  split
  · rename_i he
    have hn := mt h.2.2 (not_not.mpr he)
    omega
  · omega

end Tower
end Polylog.Power
