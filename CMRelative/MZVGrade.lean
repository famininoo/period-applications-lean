import CMRelative.Weight
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths

/-! # The lower bound on rational integral dimension for multiple zeta values -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Groups
open ChowlaMilnor.Dimension
namespace ChowlaMilnor.Multiple

theorem graded_word (w : List Bool) : Graded w.length (associator w) := by
  let : FreeLine := FreeLine.assembled
  apply of_period
  refine ⟨.of _,liMatrix 1 w.length,(Paths.liMatrix_match PeriodInputs.paths 1 _).fst,
     ⟨w,le_rfl⟩,?_,_,liMatrix_straight .one w.length,rfl⟩
  simp [liMatrix,pathMatrix_deg]

theorem graded_mzv {s : List ℕ} (hs : Admissible s) : Graded s.sum (mzv s) := by
  have hg := graded_word (code s)
  rw [code_length hs.1,Realization.assemblyStep associator associator_kz s hs] at hg
  have ha : IsAlgebraic ℚ ((-1:ℂ)^s.length) := isAlgebraic_one.neg.pow _
  have hh := hg.scale ha
  rwa [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at hh

theorem mzv_lower {s : List ℕ} (hs : Admissible s) {d : ℕ}
    (h : (mzv s:ℂ) ∈ integralSpan d) : s.sum ≤ d :=
  (graded_mzv hs).lower (Complex.ofReal_ne_zero.mpr hs.mzv_pos.ne') h

end ChowlaMilnor.Multiple
