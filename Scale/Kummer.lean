import Scale.Prime
import Scale.Main
import DiskTower.Real

/-!
# Choosing all prime-logarithm derivatives at once
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open Polylog Polylog.Power
open ChowlaMilnor.Fibers
namespace PeriodScaling

local instance : FreeLine := FreeLine.assembled
local instance : GeometricGeneric := PeriodInputs.generic

theorem logarithm (p : Nat.Primes) :
    ∃ x : ℂˣ, Closed x ∧ pathLi 0 x = primeLog p ∧ primeLog p ∈ periodRing := by
  let u := (p.val:ℝ)
  have hu : 1 < u := by unfold u;exact_mod_cast p.property.one_lt
  have h0 : 0 < u := zero_lt_one.trans hu
  let t := 1 - u⁻¹
  have ht : 0 < t := sub_pos.mpr (inv_lt_one_of_one_lt₀ hu)
  have ht' : |t| < 1 := by rw [abs_of_pos ht]; exact sub_lt_self _ (inv_pos.mpr h0)
  have ha : IsAlgebraic ℚ t :=
    isAlgebraic_one.sub (isAlgebraic_natCast (R:=ℚ) (A:=ℝ) p.val).inv
  let x := Units.mk0 (t:ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')
  have he : (x:ℂ) = t := rfl
  have hn : ‖(x:ℂ)‖ < 1 := by simpa [he,Complex.norm_real] using ht'
  have hq : (x:ℂ) ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap ℝ ℂ).injective).mpr ha)
  have ex : pathLi 0 x = primeLog p := by
    rw [Strict.Orbit.path_first hn,he,← Complex.ofReal_one,← Complex.ofReal_sub]
    rw [show 1-t=u⁻¹ from sub_sub_cancel _ _,← Complex.ofReal_log (inv_pos.mpr h0).le,
      Real.log_inv,Complex.ofReal_neg,neg_neg]
    rfl
  refine ⟨x,⟨hq,hn.le⟩,ex,?_⟩
  rw [← ex,Tower.path_real he ht']
  exact Algebra.subset_adjoin ⟨_,⟨_,Cube.presented ha ht' 1⟩,rfl⟩

theorem velocity (a : Nat.Primes → qbar) :
    ∃ D : CDer, D tatePeriod = tatePeriod ∧ (∀ p, D (primeLog p) = tatePeriod * a p) ∧
      ChowlaMilnor.Automorphisms.RationalVelocity D := by
  obtain ⟨f,hf,hr,hv⟩ := reading a
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight f
  have h (p : Nat.Primes) : D tatePeriod = tatePeriod ∧ D (primeLog p) = tatePeriod * a p := by
    obtain ⟨x,hx,he,_⟩ := logarithm p
    have e := read x D f hf (hD (hx.geometric PeriodInputs.paths 1))
    rwa [he,hv] at e
  refine ⟨D,(h ⟨2,Nat.prime_two⟩).1,fun p => (h p).2,?_⟩
  intro I _ _ X hx i j
  rw [hD hx,Matrix.map_apply]
  exact hr _

theorem controls (a : Nat.Primes → qbar) :
    ∃ T : Module.End qbar ℂ, Filtered periodRing semiSpan T ∧
      T tatePeriod = tatePeriod ∧ ∀ p, T (primeLog p) = tatePeriod * a p := by
  obtain ⟨D,hd,hl,hf⟩ := velocity a
  let T : Module.End qbar ℂ := (D.over (fun c : qbar => D.eq_zero_qbar c.property)).toLinearMap
  refine ⟨T,⟨?_,ChowlaMilnor.Automorphisms.period_iff,?_⟩,hd,hl⟩
  · intro x y
    change D (x*y) = D x*y + x*D y
    rw [D.leibniz,smul_eq_mul,smul_eq_mul];ring
  · exact fun n _ hx => ChowlaMilnor.Automorphisms.stable hf n hx

end PeriodScaling
