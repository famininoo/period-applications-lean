import Dilog.Matrix
import Dilog.Reflection
import Poly.Values
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A nonreal conjugate excludes algebraic expressions in short periods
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

open Matrix

theorem moving [FreeLine] [GeometricGeneric] [HComparisonTheorem] (hp : PathConjugates)
    {x y : ℂˣ} (hx : ‖(x:ℂ)‖ ≤ 1) (ha : (x:ℂ) ∈ qbar)
    {σ : GalC} (he : σ x = y) (hy : (y:ℂ).im ≠ 0) :
    ∃ F : CDer, shortField HGeometric ≤ F.constField ∧ F (pathLi 1 x) ≠ 0 := by
  have hm := standard_pair hp he ha (liPole_clear x hx) (clear hy) 2
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  have hv := Three.formula y D (hD hm.snd)
  obtain ⟨F,hF,hvF⟩ := velocity_bridge_tate σ (k:=2) (by decide) D
  have ht := hvF (show (standard x 2).deg = (standard y 2).deg from rfl) hm
  have hr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 0)
    ((standard x 2).toSys.velocityR_mul_P F)
  simp only [TMatrix.toSys_P,Matrix.mul_apply,Matrix.map_apply] at hr
  rw [Finset.sum_eq_single 0] at hr
  · rw [ht,shiftPart_apply,ite_eq_left (by simp),
      standard_zero,standard_zero] at hr
    norm_num at hr
    refine ⟨F,hF,fun h => ?_⟩
    rw [hr,h,Complex.zero_im] at hv
    exact mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (regulator hy) hv.symm
  · intro a _ hne
    have hn : a.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [ht,shiftPart_apply,ite_eq_right (by simp [standard_deg];omega),zero_mul]
  · simp

theorem nonreal_conjugate [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) {x : ℂ} (hx : ‖x‖ ≤ 1) (ha : x ∈ qbar)
    (σ : GalC) (hy : (σ x).im ≠ 0) :
    Transcendental (shortField HGeometric) (series 2 x) := by
  have hn : σ x ≠ 0 := by intro h; exact hy (h ▸ Complex.zero_im)
  let u := Units.mk0 x ((map_ne_zero σ).mp hn)
  let v := Units.mk0 _ hn
  obtain ⟨F,hF,hz⟩ := moving hp (x:=u) (y:=v) hx ha (σ:=σ) rfl hy
  have h : AlgebraicIndependent (shortField HGeometric) (fun _ : Unit => pathLi 1 u) := by
    apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
    exact fun i => ⟨F,hF,hz,fun j hji => (hji (Subsingleton.elim _ _)).elim⟩
  rw [show x = (u:ℂ) from rfl,series_eq_path hx (by decide)]
  exact h.transcendental ()

end Polylog.Dilog
