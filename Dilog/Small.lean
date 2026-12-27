import Dilog.Exceptions
import Dilog.Compact
import Power.Problem

/-!
# Complete logarithmic classification in the closed unit disk

At each algebraic point the dilogarithm is either in the logarithmic
field or transcendental over the full short-period field.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Filter Topology
open scoped ComplexConjugate

namespace Polylog.Dilog

open Polylog.Power
namespace Compact

theorem algebraic_of_member {K : IntermediateField qbar ℂ} {z : ℂ} (h : z ∈ K) :
    IsAlgebraic K z := isAlgebraic_algebraMap (⟨z,h⟩ : K)

variable [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog

theorem negative_exclusion {x : ℝ} (ha : IsAlgebraic ℚ x) (h0 : 0<x) (h1 : x<1)
    (hne : x ≠ golden) :
    Transcendental field (series 2 ((-x:ℝ):ℂ)) := by
  let y := x/(1+x)
  have hy : IsAlgebraic ℚ y := by
    rw [show y = x*(1+x)⁻¹ from div_eq_mul_inv _ _]
    exact ha.mul (isAlgebraic_one.add ha).inv
  have hy0 : 0<y := by unfold y;positivity
  have hy1 : y<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hy' : ¬Special y := fun h => hne (reduced_special h0 h1 h)
  have ht := positive hp hlog hy hy0 hy1 hy'
  rw [← realVal_complex] at ht ⊢
  have hm : ((realVal (-x) + realVal y:ℝ):ℂ) ∈ field :=
    logs_le (landen_mem ha h0 h1)
  rw [Complex.ofReal_add] at hm
  intro h
  exact ht (by simpa using (algebraic_of_member hm).sub h)

theorem real_exclusion {x : ℝ} (ha : IsAlgebraic ℚ x) (hl : |x|≤1)
    (hne : (x:ℂ) ∉ exceptional) :
    Transcendental field (series 2 (x:ℂ)) := by
  have hin : (-1:ℝ)<x ∧ x<1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hl
    exact ⟨h1.lt_of_ne (by intro he;apply hne;rw [← he];simp [exceptional]),
      h2.lt_of_ne (by intro he;apply hne;rw [he];simp [exceptional])⟩
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have he : -x ≠ golden := fun e => hne (by rw [show x = -golden by linarith];simp [exceptional])
    simpa only [neg_neg] using negative_exclusion hp hlog ha.neg
      (neg_pos.mpr hx) (by linarith [hin.1]) he
  · exact (hne (by rw [hx];simp [exceptional])).elim
  · exact positive hp hlog ha hx hin.2 (fun h => hne (special_is_listed hx hin.2 h))

theorem outside_seven {z : ℂ} (ha : IsAlgebraic ℚ z) (hl : ‖z‖≤1) (hne : z ∉ exceptional) :
    Transcendental field (series 2 z) := by
  by_cases hi : z.im=0
  · have he : z = (z.re:ℂ) := Complex.ext rfl (hi.trans (Complex.ofReal_im _).symm)
    have hq : IsAlgebraic ℚ z.re :=
      (isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap ℝ ℂ).injective).mp
        (show IsAlgebraic ℚ (z.re:ℂ) from he ▸ ha)
    rw [he] at hne ⊢
    exact real_exclusion hp hlog hq ((Complex.abs_re_le_norm _).trans hl) hne
  · have hn : z ≠ 0 := by intro h; exact hi (h ▸ Complex.zero_im)
    let x := Units.mk0 z hn
    rw [show z = (x:ℂ) from rfl] at hi ⊢
    exact nonreal hp (x:=x) ⟨mem_algebraicClosure_iff.mpr ha,hl⟩ (1 : Auto) hi

theorem classification {z : ℂ} (ha : IsAlgebraic ℚ z) (hl : ‖z‖≤1) :
    (series 2 z ∈ logField ↔ z ∈ exceptional) ∧
    (IsAlgebraic logField (series 2 z) ↔ z ∈ exceptional) ∧
    (IsAlgebraic field (series 2 z) ↔ z ∈ exceptional) := by
  have hle : logField ≤ field := logs_le
  have h1 : IsAlgebraic logField (series 2 z) → z ∈ exceptional := by
    intro h
    by_contra hn
    exact restrict_trans hle (outside_seven hp hlog ha hl hn) h
  refine ⟨⟨fun h => h1 (algebraic_of_member h),all_seven⟩,
    ⟨h1,fun h => algebraic_of_member (all_seven h)⟩,⟨?_,fun h =>
      algebraic_of_member (hle (all_seven h))⟩⟩
  intro h
  by_contra hn
  exact outside_seven hp hlog ha hl hn h

theorem negative_half : NegativeHalf.Statement := by
  have ha : IsAlgebraic ℚ (1/2:ℝ) := by
    rw [one_div]
    simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) 2).inv
  have he : (1/2:ℝ) ≠ golden := by
    intro h
    have hh := golden_eq
    rw [← h] at hh
    norm_num at hh
  have h := restrict_trans logs_le (negative_exclusion hp hlog ha (by norm_num) (by norm_num) he)
  rw [← realVal_complex,← neg_div] at h
  exact h

end Compact
end Polylog.Dilog
