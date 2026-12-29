import CMRelative.Slice
import CMRelative.Spectrum

/-!
# The first Hodge bound for semialgebraic integrands

Adapted from OpenAI, openai/math 0364b3e06d1c, Apache 2.0,
MumfordTate.KZ.SimplexPeriod and MumfordTate.KZ.DegreeProof.
Rectilinearization takes arbitrary absolutely integrable semialgebraic
functions. Applying it directly retains the original dimension.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Rect
open ChowlaMilnor.Dimension
open MeasureTheory AlgebraicGeometry
namespace ChowlaMilnor.Fibers

local instance : FrameMixed := FrameMixed.assembled
local instance : Geo.LogComparison := Geo.LogComparison.assembled
local instance : HComparisonTheorem := HComparisonTheorem.assembled
local instance : SimplexPeriod := PeriodInputs.simplex
local instance : Cell.HBFinite := Cell.HBFinite.assembled
local instance : Cell.Frames.PeriodBC := Cell.Frames.PeriodBC.assembled
local instance : Cell.Frames.Existence := Cell.Frames.Existence.assembled
local instance : SA.QE := SA.QE.assembled

local instance : Degree.Closed HGeometric := ⟨(archRule qbar).closed⟩

local instance : Degree.Comparison HGeometric where
  at_sys hx :=
    let h := HGeometric.hComparison hx
    ⟨h.generic, h.group_eq, h.mhs⟩

variable {d n : ℕ} {x : ℝ} {z : ℂ}

lemma capture_sa (s : ℚ →+* ℂ) (hx : IntegralIn d x)
    (M : Submodule ℚ ℂ)
    (h : ∀ (X : Cell (SchFT ℚ)), Suitable d X →
      ∀ n (r : X.Frames s 0 (Fin n)) a b, r.period⁻¹ a b ∈ M) :
    (x:ℂ) ∈ M := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  obtain ⟨k,l,_,hl,eq⟩ := cube_expression hf hi
  rw [eq,Complex.ofReal_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Leaf.integral_eq_sum_simplex (hl i),Complex.ofReal_sum]
  apply Submodule.sum_mem
  intro e _
  have he := ((hl i).permute e).good
  let q := ((l i).permute e).p
  obtain ⟨n,⟨r⟩⟩ := q.diagram.cell.exists_frames s 0
  rw [← he.periodPair s,r.periodPair_eq]
  have hq := h q.diagram.cell q.suitable n r
  have hs (x) : s x = (x:ℂ) := by simp
  simp_rw [hs, ← Rat.smul_def]
  exact M.sum_mem (fun b _ => M.smul_mem _ (M.sum_mem (fun a _ => M.smul_mem _ (hq a b))))

lemma integral_cost (hx : IntegralIn d x) : (x:ℂ) ∈ cost HGeometric d := by
  refine capture_sa (algebraMap ℚ ℂ) hx ((cost HGeometric d).restrictScalars ℚ)
    (fun X hX n r => entry_mem_cost ((archRule qbar).geometric_rat r) ?_ ?_)
  · change r.hsys.F _ _ = _
    rw [r.hsys_F, Cell.Frames.F, X.F_eq_top _ _ le_rfl, Submodule.comap_top]
  · change r.hsys.F _ _ = _
    rw [r.hsys_F, Cell.Frames.F, X.F_eq_bot_of_lt, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr r.bijective_B.injective]
    exact fun i => by have := hX.ge i; omega

/-- Algebraic linear combinations of semialgebraic integrals in at most d variables. -/
def semiSpan (d : ℕ) : Submodule qbar ℂ :=
  Submodule.span qbar (Complex.ofReal '' {x | ∃ n ≤ d, IntegralIn n x})

lemma semiSpan_le (d : ℕ) : semiSpan d ≤ cost HGeometric d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨n,hn,hx⟩,rfl⟩
  exact cost_mono hn (integral_cost hx)

theorem profile_bound {F : Polynomial ℂ} (h : Profile F)
    (hm : F.eval 1 ∈ semiSpan d) : F.natDegree ≤ d := by
  obtain ⟨I,A,hA,p,hp,he⟩ := h
  rw [← hp] at hm
  obtain ⟨q,hq,hg⟩ := bound_of_cost hA (semiSpan_le d hm)
    1 (one_mem _) 1 (one_mem _) (.refl ℂ)
  have eq : q = F := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro u hu
    let t := Units.mk0 u (show u ≠ 0 from hu)
    change q.eval (t:ℂ) = F.eval (t:ℂ)
    simp only [one_mul,mul_one] at hg
    rw [hg t,he]
  rwa [eq] at hq

theorem semi_lower (hz : Graded n z) (hne : z ≠ 0) (hm : z ∈ semiSpan d) : n ≤ d := by
  have h := profile_bound hz.profile (d:=d) (by simpa using hm)
  simpa only [Polynomial.natDegree_C_mul hne,Polynomial.natDegree_X_pow] using h

theorem volume_lower (hx : Graded n x) (hne : x ≠ 0) (hd : VolumeIn (d+1) x) :
    n ≤ d :=
  semi_lower hx (Complex.ofReal_ne_zero.mpr hne)
    (Submodule.subset_span ⟨x,⟨d,le_rfl,slice hd⟩,rfl⟩)

end ChowlaMilnor.Fibers
