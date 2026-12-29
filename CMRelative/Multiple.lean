import CMRelative.Nested
import CMRelative.MZVGrade
import CMRelative.Spectrum

/-!
# The integration dimension of multiple zeta values equals their weight

We include the empty tuple, which has weight zero and value one.
A sharp lower bound allows algebraic linear combinations of lower-
dimensional integrals. The upper bound uses one integral over a cube.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open ChowlaMilnor.Dimension
namespace ChowlaMilnor.Multiple

theorem exact_mzv {s : List ℕ} (hs : Admissible s) :
    IsRealPeriodIn s.sum (mzv s) ∧
      ∀ d < s.sum, (mzv s:ℂ) ∉ integralSpan d ∧ ¬IsRealPeriodIn d (mzv s) :=
  ⟨mzv_upper hs,sharp (graded_mzv hs) hs.mzv_pos.ne'⟩

theorem exact_power_mzv {s : List ℕ} (hs : Admissible s) (j : ℕ) :
    IsRealPeriodIn (j*s.sum) (mzv s ^ j) ∧
      ∀ d < j*s.sum, ((mzv s ^ j:ℝ):ℂ) ∉ integralSpan d ∧ ¬IsRealPeriodIn d (mzv s ^ j) := by
  refine ⟨Polylog.Power.power_presentation (mzv_upper hs) j, ?_⟩
  intro d hd
  have hn : ((mzv s ^ j:ℝ):ℂ) ∉ integralSpan d := by
    rw [Complex.ofReal_pow]
    intro h
    have hu := (graded_mzv hs).bound (Complex.ofReal_ne_zero.mpr hs.mzv_pos.ne')
      (d:=d) (Polynomial.X^j) (by rw [map_pow,Polynomial.aeval_X];exact h)
    rw [Polynomial.natDegree_X_pow] at hu
    exact hd.not_ge hu
  exact ⟨hn,fun h => hn (Submodule.subset_span ⟨_,⟨_,le_rfl,h⟩,rfl⟩)⟩

theorem homogeneous_space {n : ℕ} {z : ℂ} (hz : z ∈ mzvSpace qbar n) :
    Graded n z ∧ z ∈ integralSpan n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl,rfl⟩ := hx
    exact ⟨graded_mzv hs,Submodule.subset_span ⟨_,⟨_,le_rfl,mzv_upper hs⟩,rfl⟩⟩
  | zero => exact ⟨graded_zero _,zero_mem _⟩
  | add _ _ _ _ h h' => exact ⟨h.1.add h'.1,add_mem h.2 h'.2⟩
  | smul c _ _ h =>
    exact ⟨h.1.scale (mem_algebraicClosure_iff.mp c.property), (integralSpan n).smul_mem _ h.2⟩

theorem exact_mzv_space {n : ℕ} {z : ℂ} (hz : z ∈ mzvSpace qbar n) (hne : z ≠ 0) (d : ℕ) :
    z ∈ integralSpan d ↔ n ≤ d := by
  obtain ⟨hg,h⟩ := homogeneous_space hz
  refine ⟨hg.lower hne,fun hd => ?_⟩
  apply Submodule.span_mono _ h
  rintro _ ⟨x,⟨k,hk,hp⟩,rfl⟩
  exact ⟨x,⟨k,hk.trans hd,hp⟩,rfl⟩

end ChowlaMilnor.Multiple
