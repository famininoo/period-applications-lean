import Dilog.Matrix
import Power.Base
import Power.Boundary
import Mathlib.RingTheory.Derivation.Lie

/-!
# Two logarithmic directions suffice for the dilogarithm

The proof uses only the three-row matrix. In particular it does not
require the hypotheses about multiple zeta values or one-motives.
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

open Polylog.Power Matrix

abbrev v (x : ℂˣ) (D : CDer) : Matrix (Fin 3) (Fin 3) ℂ :=
  (standard x 2).toSys.velocityR D

theorem matrix_deriv (x : ℂˣ) (D : CDer) :
    v x D * Three.block tatePeriod (leftLog x) (pathLi 0 x) (pathLi 1 x) =
      (Three.block tatePeriod (leftLog x) (pathLi 0 x) (pathLi 1 x)).map D := by
  unfold leftLog
  rw [← Three.standard_block]
  exact (standard x 2).toSys.velocityR_mul_P D

theorem read_tau (x : ℂˣ) (D : CDer) :
    D tatePeriod = v x D 1 1 * tatePeriod +
      v x D 1 2 * (tatePeriod * leftLog x) := by
  have h := congrArg (fun M : Three.M => M 1 1) (matrix_deriv x D)
  simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block] using h.symm

theorem read_values (x : ℂˣ) (D : CDer) (ht : D tatePeriod = 0) :
    v x D 1 0 = D (pathLi 0 x) ∧ v x D 2 1 = D (leftLog x) ∧
      D (pathLi 1 x) = v x D 2 0 + D (leftLog x) * pathLi 0 x := by
  have h12 : v x D 1 2 = 0 := by
    have h := congrArg (fun M : Three.M => M 1 2) (matrix_deriv x D)
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block] using h
  have h11 : v x D 1 1 = 0 := by
    simpa [h12,ht] using (read_tau x D).symm
  have h22 : v x D 2 2 = 0 := by
    have h := congrArg (fun M : Three.M => M 2 2) (matrix_deriv x D)
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block,ht] using h
  have h21 : v x D 2 1 = D (leftLog x) := by
    have h := congrArg (fun M : Three.M => M 2 1) (matrix_deriv x D)
    apply mul_left_cancel₀ tatePeriod_ne_zero
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block,ht,h22,mul_comm] using h
  refine ⟨?_,h21,?_⟩
  · have h := congrArg (fun M : Three.M => M 1 0) (matrix_deriv x D)
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block,h11,h12] using h
  · have h := congrArg (fun M : Three.M => M 2 0) (matrix_deriv x D)
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Three.block,h21,h22] using h.symm

variable {D E : CDer} {x : ℂˣ} {d : ℤ}

theorem shift (h : WeightVelocity HGeometric (-2*d) D E)
    (hg : HGeometric (standard x 2).toSys) (i j : Fin 3) :
    v x E i j = if (i.val:ℤ) - j.val = d then v x D i j else 0 := by
  rw [v,TMatrix.velocity_part_even (h hg),shiftPart_apply]
  rfl

theorem shift_tau (h : WeightVelocity HGeometric (-2*d) D E)
    (hg : HGeometric (standard x 2).toSys) (hd : 0 < d) : E tatePeriod = 0 := by
  rw [read_tau x E,shift h hg,shift h hg]
  norm_num
  split_ifs <;> first | omega | simp

theorem shift_log (h : WeightVelocity HGeometric (-2*2) D E)
    (hg : HGeometric (standard x 2).toSys) : E (leftLog x) = 0 := by
  rw [← (read_values x E (shift_tau h hg (by decide))).2.1,shift h hg]
  norm_num

theorem shift_top (h : WeightVelocity HGeometric (-2*2) D E)
    (hg : HGeometric (standard x 2).toSys) : E (pathLi 1 x) = v x D 2 0 := by
  rw [(read_values x E (shift_tau h hg (by decide))).2.2,shift h hg,shift_log h hg]
  norm_num

theorem first_direction [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hx : Disk x) (f : Direction) :
    ∃ E : CDer, E tatePeriod = 0 ∧
      E (leftLog x) = (f.val (leftLog x):ℂ) ∧
      E (pathLi 0 x) = (f.val (rightLog x):ℂ) ∧
      E (pathLi 1 x) = (f.val (leftLog x):ℂ) * pathLi 0 x := by
  obtain ⟨D,ht,hD⟩ := direction_derivative hlog f
  obtain ⟨E,hE⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*1) D
  have hg := hx.closed.geometric hp 2
  have hτ := shift_tau (d:=1) hE hg (by decide)
  have hl : E (leftLog x) = (f.val (leftLog x):ℂ) := by
    rw [← (read_values x E hτ).2.1,shift (d:=1) hE hg,ite_eq_left (by decide),
      (read_values x D ht).2.1,hD _ hx.closed.log_mem]
  refine ⟨E,hτ,hl,?_,?_⟩
  · rw [← (read_values x E hτ).1,shift (d:=1) hE hg,ite_eq_left (by decide),
      (read_values x D ht).1,radial_log hx.2.1 hx.2.2]
    exact hD _ hx.log_mem
  · rw [(read_values x E hτ).2.2,shift (d:=1) hE hg,ite_eq_right (by decide),zero_add,hl]

theorem symbol_motion [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hx : Disk x) (hn : symbol x ≠ 0) :
    ∃ D : CDer, v x D 2 0 ≠ 0 := by
  obtain ⟨⟨f,g⟩,hfg⟩ := Function.ne_iff.mp hn
  obtain ⟨A,ha,al,ar,ab⟩ := first_direction hp hlog hx f
  obtain ⟨B,hb,bl,br,bb⟩ := first_direction hp hlog hx g
  have ht : ⁅B,A⁆ tatePeriod = 0 := by
    rw [Derivation.commutator_apply,ha,hb,map_zero,map_zero,sub_zero]
  have hl : ⁅B,A⁆ (leftLog x) = 0 := by
    rw [Derivation.commutator_apply,al,bl,B.eq_zero_qbar (SubfieldClass.ratCast_mem qbar _),
      A.eq_zero_qbar (SubfieldClass.ratCast_mem qbar _),sub_zero]
  have he : ⁅B,A⁆ (pathLi 1 x) = (symbol x (f,g):ℂ) := by
    rw [Derivation.commutator_apply,ab,bb,B.leibniz,A.leibniz,
      B.eq_zero_qbar (SubfieldClass.ratCast_mem qbar _),
      A.eq_zero_qbar (SubfieldClass.ratCast_mem qbar _),smul_zero,add_zero,
      add_zero,smul_eq_mul,smul_eq_mul,ar,br]
    simp only [symbol,Rat.cast_sub,Rat.cast_mul]
  rw [(read_values x _ ht).2.2,hl,zero_mul,add_zero] at he
  refine ⟨⁅B,A⁆,?_⟩
  rw [he]
  exact Rat.cast_ne_zero.mpr hfg

end Polylog.Dilog
