import Power.Cubic
import Power.RationalMotion

/-!
# Positivity supplies a weight-three direction at every real algebraic x in (0,1)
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

open scoped ComplexConjugate

def Positive (x : ℂˣ) : Prop :=
  (x:ℂ) ∈ qbar ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (x:ℂ) = t

variable {x : ℂˣ}

theorem Positive.norm_lt (hx : Positive x) : ‖(x:ℂ)‖ < 1 := by
  obtain ⟨_,t,h0,h1,ht⟩ := hx
  rw [ht,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
  exact h1

theorem Positive.point (hx : Positive x) : Point x := point_iff_closed.mpr ⟨hx.1,hx.norm_lt.le⟩

theorem Positive.log_negative (hx : Positive x) : ∃ l : ℝ, l < 0 ∧ leftLog x = l := by
  obtain ⟨_,t,h0,h1,ht⟩ := hx
  exact ⟨Real.log t,Real.log_neg h0 h1,by rw [leftLog,ht,Complex.ofReal_log h0.le]⟩

theorem Positive.path_positive (hx : Positive x) (j : ℕ) :
    ∃ a : ℝ, 0 < a ∧ pathLi j x = a := by
  have hs := Strict.Orbit.open_series hx.norm_lt j
  obtain ⟨_,t,h0,h1,ht⟩ := hx
  let f (m : ℕ) : ℝ := t^m / (m:ℝ)^(j+1)
  have he : HasSum (fun m => (f m:ℂ)) (pathLi j x) := by
    apply hs.congr_fun
    intro m
    simp only [ht,f,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  have hr : HasSum f (pathLi j x).re := by simpa only [Complex.reCLM_apply,Complex.ofReal_re] using Complex.reCLM.hasSum he
  refine ⟨∑' m, f m,hr.summable.tsum_pos (fun m => by unfold f; positivity)
    1 (by simp [f,h0]),he.unique (Complex.hasSum_ofReal.mpr hr.summable.hasSum)⟩

theorem Positive.velocity_ne_zero (hx : Positive x) (D : CDer)
    (hd : (standard x 3).toSys.velocity D = ((standard x 3).toSys.wtInf id).map conj) :
    (standard x 3).toSys.velocityR D 3 0 ≠ 0 := by
  obtain ⟨l,hl,el⟩ := hx.log_negative
  obtain ⟨a,ha,ea⟩ := hx.path_positive 0
  obtain ⟨b,hb,eb⟩ := hx.path_positive 1
  obtain ⟨c,hc,ec⟩ := hx.path_positive 2
  have hreal (j : ℕ) : conj (pathLi j x) = pathLi j x := by
    obtain ⟨r,_,e⟩ := hx.path_positive j
    rw [e,Complex.conj_ofReal]
  have hv : 0 < 12*c - 12*l*b + 4*l^2*a := by
    have hn : 12*l*b < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hl) hb
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_trans hn (by positivity))) (by positivity)
  rw [Cubic.formula x D hd (by rw [el,Complex.conj_ofReal]) hreal,el,ea,eb,ec]
  exact_mod_cast hv.ne'

theorem Positive.cubic_motion [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hx : Positive x) :
    ∃ D : CDer, RationalVelocity D ∧ (standard x 3).toSys.velocityR D 3 0 ≠ 0 := by
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  have hg := hx.point.closed.geometric hp 3
  exact rational_entry hg D 3 0 (hx.velocity_ne_zero D (hD hg))

end Polylog.Power
