import CMRelative.Small
import Strict.Bridge
import OAI.NumberTheory.Transcendence.MumfordTate.A.HodgeAssembly

/-!
# Wan's second question as a consequence of the period-unit theorem

A nonzero product in the effective period ring with one transcendental
factor cannot have volume degree at most one. The key ring theorem
comes from OpenAI's proof of the units result.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.KZ
namespace ChowlaMilnor.Fibers

private theorem units : UnitsResult := by
  let : ArchTateTheory := ArchTateTheory.assembled
  let : Geo.LogComparison := Geo.LogComparison.assembled
  let : HComparisonTheorem := HComparisonTheorem.assembled
  let : CellCapture := PeriodInputs.capture
  let : RatGenMHS := assemblyStepRatGenMHS
  exact UnitsResult.assemblyStep PiCost.assemblyStep Strict.Bridge.pi_mem

/-- A nonzero element of degree one is algebraic. Zero is allowed
in each of the two real projections. -/
def AtMostOne (z : ℂ) : Prop := VolumeIn 1 |z.re| ∧ VolumeIn 1 |z.im|

theorem at_most_one_iff (z : ℂ) : AtMostOne z ↔ IsAlgebraic ℚ z := by
  let : Geo.SA.QE := Geo.SA.QE.assembled
  rw [AtMostOne,degree_one_iff,degree_one_iff]
  constructor
  · rintro ⟨hr,hi⟩
    have hI : IsAlgebraic ℚ Complex.I := (Complex.isIntegral_I ℚ).isAlgebraic
    rw [← Complex.re_add_im z]
    exact (hr.algebraMap (A:=ℂ)).add ((hi.algebraMap (A:=ℂ)).mul hI)
  intro hz
  have h := Geo.SA.const_complex_empty_iff.mpr hz
  exact ⟨Geo.SA.const_real_empty_iff.mp h.re,Geo.SA.const_real_empty_iff.mp h.im⟩

theorem product_transcendental {x y : ℂ} (hx : x ∈ periodRing) (hy : y ∈ periodRing)
    (ht : Transcendental ℚ x) (hne : y ≠ 0) : Transcendental ℚ (x*y) := by
  intro ha
  let a : periodRing := ⟨x,hx⟩
  let b : periodRing := ⟨y,hy⟩
  have hab : IsUnit (a*b) := (units.1 _).mpr
    ⟨mem_algebraicClosure_iff.mpr ha,fun he =>
      mul_ne_zero ht.ne_zero hne (congrArg (fun z : periodRing => (z:ℂ)) he)⟩
  have hu : IsUnit a := isUnit_of_mul_isUnit_left hab
  exact ht (mem_algebraicClosure_iff.mp ((units.1 a).mp hu).1)

/-- Wan, Degrees of periods, Problem 2. This formulation excludes
degree zero and degree one for the complex product. -/
theorem wan_problem_two {x y : ℂ} (hx : x ∈ periodRing) (hy : y ∈ periodRing)
    (ht : Transcendental ℚ x) (hu : Transcendental ℚ y) :
    ¬AtMostOne (x*y) :=
  fun h => product_transcendental hx hy ht hu.ne_zero ((at_most_one_iff _).mp h)

end ChowlaMilnor.Fibers
