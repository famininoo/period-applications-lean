import Dilog.Axis
import Dilog.Relation
import Power.Restrictions

/-!
# A second-shift variation annihilates every logarithm of an algebraic number

No additional assembly of the one-motive or multiple-zeta theorems is used.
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

def field : IntermediateField qbar ℂ := shortField HGeometric ⊔ logField

theorem logs_le : logField ≤ field := le_sup_right

theorem short_le : shortField HGeometric ≤ field := le_sup_left

theorem weight_kills_logs [FreeLine] (hp : PathConjugates)
    {D E : CDer} (h : WeightVelocity HGeometric (-2*2) D E) :
    logField ≤ E.constField := by
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  have ht := shift_tau h (h1.geometric hp 2) (by decide)
  have aux {z : ℂ} (hz : Complex.exp z ∈ qbar) (hl : ‖Complex.exp z‖ ≤ 1) : E z = 0 := by
    let x := Units.mk0 _ (Complex.exp_ne_zero z)
    have hx : Closed x := ⟨hz,hl⟩
    have he : Complex.exp (z - leftLog x) = 1 := by
      rw [Complex.exp_sub,leftLog,Complex.exp_log x.ne_zero]
      exact div_self (Complex.exp_ne_zero z)
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
    have hk' : z-leftLog x = k • tatePeriod := by
      rw [zsmul_eq_mul]
      exact hk
    have hh := congrArg E hk'
    rw [map_sub,shift_log h (hx.geometric hp _),sub_zero,map_zsmul,ht,smul_zero] at hh
    exact hh
  apply logField_le.mpr
  intro z hz
  apply CDer.mem_constField.mpr
  by_cases hl : ‖Complex.exp z‖ ≤ 1
  · exact aux hz hl
  have he := aux (z:=-z) (by rw [Complex.exp_neg];exact qbar.inv_mem hz)
    (by rw [Complex.exp_neg,norm_inv]; exact inv_le_one_of_one_le₀ (lt_of_not_ge hl).le)
  simpa only [map_neg,neg_eq_zero] using he

theorem detected [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    {x : ℂˣ} (hx : Closed x) (hn : ∃ D, v x D 2 0 ≠ 0) :
    Transcendental field (series 2 (x:ℂ)) := by
  obtain ⟨D,hD⟩ := hn
  obtain ⟨E,hE⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*2) D
  have hk : field ≤ E.constField := sup_le (hE.short_le (by norm_num)) (weight_kills_logs hp hE)
  have he : E (pathLi 1 x) ≠ 0 := by
    rw [shift_top hE (hx.geometric hp 2)]
    exact hD
  have h : AlgebraicIndependent field (fun _ : Unit => pathLi 1 x) := by
    apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
    exact fun i => ⟨E,hk,he,fun j hji => (hji (Subsingleton.elim _ _)).elim⟩
  rw [series_eq_path hx.2 (by decide)]
  exact h.transcendental ()

theorem nonreal [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) {x : ℂˣ} (hx : Closed x) (σ : Auto)
    (hy : (σ (x:ℂ)).im ≠ 0) : Transcendental field (series 2 (x:ℂ)) := by
  have hn : σ (x:ℂ) ≠ 0 := (map_ne_zero σ).mpr x.ne_zero
  let y := Units.mk0 _ hn
  have hm := standard_pair hp (x:=x) (y:=y) (σ:=σ.toRingEquiv) rfl hx.1
    (liPole_clear x hx.2) (clear hy) 2
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  have hv := Three.formula y D (hD hm.snd)
  obtain ⟨F,_,hvF⟩ := velocity_bridge_tate σ.toRingEquiv (k:=2) (by decide) D
  have ht := hvF (show (standard x 2).deg = (standard y 2).deg from rfl) hm
  apply detected hp hx
  refine ⟨F,?_⟩
  rw [v,ht,shiftPart_apply,ite_eq_left (by simp)]
  intro he
  rw [he,Complex.zero_im] at hv
  exact mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (regulator (x:=y) hy) hv.symm

theorem positive [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})
    {t : ℝ} (ha : IsAlgebraic ℚ t) (h0 : 0<t) (h1 : t<1) (hn : ¬Special t) :
    Transcendental field (series 2 (t:ℂ)) := by
  let x := Units.mk0 (t:ℂ) (by exact_mod_cast h0.ne')
  have he : (x:ℂ) = t := rfl
  have hx : Disk x := by
    refine ⟨mem_algebraicClosure_iff.mpr ?_,?_,?_⟩
    · exact (isAlgebraic_algebraMap_iff (R:=ℚ) (algebraMap ℝ ℂ).injective).mpr ha
    · rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
      exact h1.le
    · rw [he]; exact_mod_cast h1.ne
  rw [← he]
  by_cases hs : symbol x=0
  · obtain ⟨a,b,ha',hb',hab⟩ := relation_of_symbol h0 h1 he hs
    have hf : ¬RealOrbit (t:ℂ) := fun h => hn (special_of_real_relation h0 h1 h ha' hb' hab)
    unfold RealOrbit at hf
    push Not at hf
    obtain ⟨σ,hσ⟩ := hf
    rw [← he] at hσ
    exact nonreal hp hx.closed σ hσ
  exact detected hp hx.closed (symbol_motion hp hlog hx hs)

end Compact
end Polylog.Dilog
