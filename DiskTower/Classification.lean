import DiskTower.Cyclotomic
import DiskTower.Real
import DiskTower.Endpoints

/-!
# Exact exceptional set for each weight

The seven dilogarithm points are needed only at weight two. In higher
weights the only degeneracies occur at zero and, for even weight, at the
two real roots of unity.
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
open Polylog.Dilog

def Exceptional (z : ℂ) (n : ℕ) : Prop :=
  z = 0 ∨ (n = 2 ∧ z ∈ exceptional) ∨ (Even n ∧ (z = 1 ∨ z = -1))

theorem Exceptional.mem {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (h : Exceptional z n) :
    series n z ∈ logField := by
  rcases h with rfl|⟨rfl,he⟩|⟨h,hz⟩
  · rw [series_zero];exact logField.zero_mem
  · exact all_seven he
  · exact even_endpoints hz hn h

lemma real_exceptional {z : ℂ} (he : z ∈ exceptional) : z.im = 0 := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | he <;>
    simp_all [div_eq_mul_inv]

lemma signs {z : ℂ} (hn : ‖z‖ = 1) (hz : z.im = 0) : z = 1 ∨ z = -1 := by
  have hr : z = (z.re:ℂ) := Complex.ext rfl (by simp [hz])
  have hab : |z.re| = 1 := by rw [← Real.norm_eq_abs,← Complex.norm_real,← hr,hn]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hab with h|h
  · exact Or.inl (hr.trans (by rw [h,Complex.ofReal_one]))
  · exact Or.inr (hr.trans (by rw [h,Complex.ofReal_neg,Complex.ofReal_one]))

lemma inside_real {x : ℂˣ} (hx : Closed x) (ho : ¬ IsOfFinOrder x) (hr : (x:ℂ).im = 0) :
    ∃ t : ℝ, (x:ℂ) = t ∧ |t| < 1 := by
  have he : (x:ℂ) = ((x:ℂ).re:ℂ) := Complex.ext rfl (by simp [hr])
  refine ⟨_,he,?_⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real,← he]
  refine hx.2.lt_of_ne fun hn => ho (Units.isOfFinOrder_val.mp ?_)
  rcases signs hn hr with h|h
  · rw [h]; exact .one
  · rw [h];exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩

variable [FreeLine] [GeometricGeneric] [HComparisonTheorem] [FrameMixed] [Geo.LogComparison]
    [CellCapture] (hp : PathConjugates) (hlog : Exponential.LogAI.{0})
    {x : ℂˣ}

omit [FrameMixed] [Geo.LogComparison] [CellCapture] in
include hp hlog in
theorem active_two (hx : Closed x) (he : (x:ℂ) ∉ exceptional) : Active x 0 := by
  apply active_of_trans hx
  exact restrict_trans Compact.logs_le (Compact.outside_seven hp hlog
    (mem_algebraicClosure_iff.mp hx.1) hx.2 he)

include hp hlog in
theorem active_three (hx : Closed x) (ho : ¬ IsOfFinOrder x) : Active x 1 := by
  by_cases he : (x:ℂ) ∈ exceptional
  · obtain ⟨t,et,ht⟩ := inside_real hx ho (real_exceptional he)
    exact active_real hp hx et ht
  exact active_higher hp hlog hx ho (active_two hp hlog hx he) (by decide)

include hp hlog in
theorem active_all (hx : Closed x) {n : ℕ} (hn : 2 ≤ n) (he : ¬Exceptional (x:ℂ) n) :
    Active x (n-2) := by
  by_cases h : n = 2
  · subst n
    exact active_two hp hlog hx (fun hs => he (.inr (.inl ⟨rfl,hs⟩)))
  by_cases ho : IsOfFinOrder x
  · have e : n-2+2 = n := by omega
    rcases Nat.even_or_odd n with hpar|hpar
    · have him : (x:ℂ).im ≠ 0 := fun h0 => he
        (.inr (.inr ⟨hpar,signs (Units.isOfFinOrder_val.mpr ho).norm_eq_one h0⟩))
      exact root_even hp ho him (by rwa [e]) (by obtain ⟨u,hu⟩ := hpar;omega)
    · exact root_odd hp ho (by rwa [e])
  exact active_higher hp hlog hx ho (active_three hp hlog hx ho) (by omega)

end Tower
end Polylog.Power
