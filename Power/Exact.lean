import Power.Tower
import Power.Restrictions
import Power.Presentation

/-!
# Exact minimum dimension of a rational integral presentation

Throughout, "dimension" counts the real integration variables in a
Kontsevich–Zagier presentation with real algebraic coefficients. We use
rational integrands and semialgebraic domains.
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

theorem Positive.single {x : ℂˣ} (hx : Positive x) : Multiplicative (fun _ : Unit => x) := by
  intro c s h i hi
  rw [Finset.prod_eq_single_of_mem i hi
    (fun j _ hn => (hn (Subsingleton.elim _ _)).elim)] at h
  obtain ⟨_,t,h0,h1,ht⟩ := hx
  rw [ht,← Complex.ofReal_zpow] at h
  apply (zpow_right_strictAnti₀ h0 h1).injective
  change t ^ c i = t ^ (0:ℤ)
  rw [zpow_zero]
  exact_mod_cast h

theorem transcendental_excludes {r : ℕ} {z : ℝ}
    (h : Transcendental (Strict.Motion.base r) (z:ℂ)) : ¬ IsRealPeriodIn r z := by
  intro hz
  have hm : (z:ℂ) ∈ Strict.Motion.base r :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨r,le_rfl,z,hz,rfl⟩)
  exact h (isAlgebraic_algebraMap (⟨_,hm⟩ : Strict.Motion.base r))

theorem positive_real_point {t : ℝ} (ha : IsAlgebraic ℚ t) (h0 : 0 < t) (h1 : t < 1) :
    ∃ x : ℂˣ, (x:ℂ) = (t:ℂ) ∧ Positive x := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have ht : IsAlgebraic ℚ (t:ℂ) :=
    (isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap ℝ ℂ).injective).mpr ha
  exact ⟨Units.mk0 _ hn,rfl,mem_algebraicClosure_iff.mpr ht,t,h0,h1,rfl⟩

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog in
theorem above_lower_periods {x : ℂˣ} (hx : Positive x)
    {n r : ℕ} (hn : 3 ≤ n) (hr : r < n) :
    Transcendental (Strict.Motion.base r) (series n (x:ℂ)) := by
  by_cases he : n=3
  · subst n
    have hs : Strict.Motion.base 2 ≤ cutoff 2 := le_sup_right.trans le_sup_left
    exact restrict_trans ((base_mono (by omega : r≤2)).trans hs) (positive_trilog hp hx)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤n)
  subst n
  have hi := positive_tower hp hlog (fun _ : Unit => hx) hx.single r
  exact restrict_trans (cubicField_dim r) (hi.transcendental ((),⟨m,hr⟩))

include hp hlog in
theorem exact_dimension {t : ℝ} (ha : IsAlgebraic ℚ t) (h0 : 0 < t) (h1 : t < 1)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : ℝ, (z:ℂ) = series n t ∧ IsRealPeriodIn n z ∧
      ∀ r < n, Transcendental (Strict.Motion.base r) (z:ℂ) ∧ ¬IsRealPeriodIn r z := by
  obtain ⟨x,ex,hx⟩ := positive_real_point ha h0 h1
  obtain ⟨z,ez,hz⟩ := Cube.series_presented ha (by rwa [abs_of_pos h0]) n
  refine ⟨z,ez,hz,fun r hr => ?_⟩
  have ht : Transcendental (Strict.Motion.base r) (z:ℂ) := by
    rw [ez,← ex]
    exact above_lower_periods hp hlog hx hn hr
  exact ⟨ht,transcendental_excludes ht⟩

end Polylog.Power
