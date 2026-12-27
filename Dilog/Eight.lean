import Dilog.Small
import Dilog.Extension

/-!
# The eight real logarithmic arguments on the principal real branch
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

def realExceptional : Set ℝ :=
  {0,1,-1,(1:ℝ)/2,golden,1-golden,-golden,-(1+golden)}

theorem nonnegative_branch {x : ℝ} (hx : 0 ≤ x) : realBranch x = realVal x :=
  ite_eq_right (not_lt.mpr hx)

theorem branch_sum_mem {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : 0<x) :
    ((realBranch (-x)+realVal (x/(1+x)):ℝ):ℂ) ∈ logField := by
  rw [eq_neg_of_add_eq_zero_left (branch_landen hx)]
  push_cast
  exact logField.neg_mem (logField.div_mem
    (pow_mem (log_mem (isAlgebraic_one.add ha) (by linarith)) _) (by simp))

theorem negative_mem {x : ℝ} (ha : IsAlgebraic ℚ x) (hx : 0<x)
    (h : (realVal (x/(1+x)):ℂ) ∈ logField) : (realBranch (-x):ℂ) ∈ logField := by
  have hs := branch_sum_mem ha hx
  rw [Complex.ofReal_add] at hs
  simpa using logField.sub_mem hs h

theorem all_eight {x : ℝ} (hx : x ∈ realExceptional) : (realBranch x:ℂ) ∈ logField := by
  have hg := golden_mem golden_alg golden_pos golden_lt golden_eq
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hlast
  · simp [realBranch]
  · rw [nonnegative_branch zero_le_one,realVal_one]
    push_cast
    exact logField.div_mem (pow_mem pi_logarithmic _) (by simp)
  · apply negative_mem isAlgebraic_one zero_lt_one
    rw [one_add_one_eq_two]
    exact half_mem
  · rw [nonnegative_branch (by norm_num)]
    exact half_mem
  · rw [nonnegative_branch golden_pos.le]
    exact hg.1
  · rw [nonnegative_branch (sub_nonneg.mpr golden_lt.le)]
    exact hg.2.1
  · apply negative_mem golden_alg golden_pos
    have he : golden/(1+golden) = 1-golden := by
      rw [div_eq_iff (by linarith [golden_pos])]
      nlinarith [golden_eq]
    rw [he]
    exact hg.2.1
  · rw [Set.mem_singleton_iff] at hlast
    subst x
    apply negative_mem (isAlgebraic_one.add golden_alg) (by linarith [golden_pos])
    have he : (1+golden)/(1+(1+golden)) = golden := by
      rw [div_eq_iff (by linarith [golden_pos])]
      nlinarith [golden_eq]
    rw [he]
    exact hg.1

theorem pos_listed {x : ℝ} (hx : 0<x) (hl : x<1) (hs : Special x) :
    x ∈ realExceptional := by
  rcases hs with h|h|h
  · rw [h];simp [realExceptional]
  · rw [unique_golden hx h];simp [realExceptional]
  · have he : 1-x = golden := unique_golden (by linarith) h
    rw [show x = 1-golden by linarith]
    simp [realExceptional]

theorem neg_listed {x : ℝ} (hx : 0<x) (hs : Special (x/(1+x))) :
    -x ∈ realExceptional := by
  rcases hs with h|h|h
  · rw [show x=1 by field_simp at h;linarith]
    simp [realExceptional]
  · field_simp at h
    have he : 1<x := by
      by_contra! hle
      nlinarith
    have h₁ : x-1=golden := unique_golden (by linarith) (by nlinarith)
    rw [show x=1+golden by linarith]
    simp [realExceptional]
  · rw [show 1-x/(1+x)=(1+x)⁻¹ by field_simp;ring] at h
    field_simp at h
    rw [unique_golden hx (by nlinarith)]
    simp [realExceptional]

namespace Compact
variable [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog

theorem outside_eight {x : ℝ} (ha : IsAlgebraic ℚ x) (hl : x≤1) (hn : x ∉ realExceptional) :
    Transcendental field (realBranch x:ℂ) := by
  rcases lt_trichotomy x 0 with h|h|h
  · let u := -x
    have hu : 0<u := neg_pos.mpr h
    let y := u/(1+u)
    have hy0 : 0<y := by unfold y;positivity
    have hy1 : y<1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hy : IsAlgebraic ℚ y := by
      rw [show y = u*(1+u)⁻¹ from div_eq_mul_inv _ _]
      exact ha.neg.mul (isAlgebraic_one.add ha.neg).inv
    have he : ¬ Special y := fun h' => hn (by simpa only [u,neg_neg] using neg_listed hu h')
    have ht := positive hp hlog hy hy0 hy1 he
    rw [← realVal_complex] at ht
    have hs : ((realBranch (-u) + realVal y:ℝ):ℂ) ∈ field := logs_le (branch_sum_mem ha.neg hu)
    rw [show -u=x from neg_neg x, Complex.ofReal_add] at hs
    intro hh
    exact ht (by simpa using (algebraic_of_member hs).sub hh)
  · exact (hn (by simp [realExceptional,h])).elim
  · have h₁ := hl.lt_of_ne (by intro e;exact hn (by simp [e,realExceptional]))
    rw [nonnegative_branch h.le,realVal_complex]
    exact positive hp hlog ha h h₁ (fun h' => hn (pos_listed h h₁ h'))

theorem eight {x : ℝ} (ha : IsAlgebraic ℚ x) (hl : x ≤ 1) :
    ((realBranch x:ℂ) ∈ logField ↔ x ∈ realExceptional) ∧
    (IsAlgebraic logField (realBranch x:ℂ) ↔ x ∈ realExceptional) ∧
    (IsAlgebraic field (realBranch x:ℂ) ↔ x ∈ realExceptional) := by
  have h1 : IsAlgebraic logField (realBranch x:ℂ) → x ∈ realExceptional := by
    intro h
    by_contra hn
    exact restrict_trans logs_le (outside_eight hp hlog ha hl hn) h
  refine ⟨⟨fun h => h1 (algebraic_of_member h),all_eight⟩,
    ⟨h1,fun h => algebraic_of_member (all_eight h)⟩,⟨?_,fun h =>
      algebraic_of_member (logs_le (all_eight h))⟩⟩
  intro h
  by_contra hn
  exact outside_eight hp hlog ha hl hn h

end Compact
end Polylog.Dilog
