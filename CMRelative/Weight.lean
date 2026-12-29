import Power.IntegralDegree
import Poly.Rows

/-!
# A dimension obstruction for sums and products of homogeneous periods

The witnesses are inverse comparison torsors equipped with a regular
function transforming as t^k times its original value on the identity
Hodge cocharacter. This permits arbitrary algebraic coefficients, even
when the resulting value is not a single rational Betti coordinate.
-/

noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open Strict.Orbit Matrix
namespace ChowlaMilnor.Dimension

def Graded (k : ℕ) (z : ℂ) : Prop :=
  ∃ I : FI, ∃ X : HSys I, HGeometric X ∧
  ∃ p : Poly I, Degree.read X 1 p = z ∧
    ∀ t : ℂˣ, Degree.read X (nu X (.refl ℂ) t) p = (t:ℂ)^k * z

variable {k l d : ℕ} {z w : ℂ}

theorem Graded.add (hz : Graded k z) (hw : Graded k w) : Graded k (z+w) := by
  obtain ⟨I,A,hA,p,hp,he⟩ := hz
  obtain ⟨J,B,hB,q,hq,hf⟩ := hw
  refine ⟨.of (I ⊕ J),A.sum B,(archRule qbar).closed.sum hA hB,left p + right q,?_,?_⟩
  · rw [map_add,read_left_one,read_right_one,hp,hq]
  · intro t
    rw [map_add,nu_sum,read_left,read_right,he,hf,mul_add]

theorem Graded.mul (hz : Graded k z) (hw : Graded l w) : Graded (k+l) (z*w) := by
  obtain ⟨I,A,hA,p,hp,he⟩ := hz
  obtain ⟨J,B,hB,q,hq,hf⟩ := hw
  refine ⟨.of (I ⊕ J),A.sum B,(archRule qbar).closed.sum hA hB,left p * right q,?_,?_⟩
  · rw [map_mul,read_left_one,read_right_one,hp,hq]
  · intro t
    rw [map_mul,nu_sum,read_left,read_right,he,hf,pow_add]
    ring

theorem graded_zero (k : ℕ) : Graded k 0 := by
  refine ⟨.of Unit,(TMatrix.tate 0).toSys,?_,0,by rw [map_zero],?_⟩
  · rw [TMatrix.tate_zero_toSys]
    exact .unit
  · intro t
    rw [map_zero,mul_zero]

theorem graded_constant (h : IsAlgebraic ℚ z) : Graded 0 z := by
  let b : qbar := ⟨z,mem_algebraicClosure_iff.mpr h⟩
  refine ⟨.of Unit,(TMatrix.tate 0).toSys,?_,algebraMap qbar _ b,?_,?_⟩
  · rw [TMatrix.tate_zero_toSys]
    exact .unit
  · rw [AlgHom.commutes]
    rfl
  · intro t
    rw [AlgHom.commutes,pow_zero,one_mul]
    rfl

theorem Graded.scale (hz : Graded k z) (h : IsAlgebraic ℚ w) : Graded k (w*z) := by
  simpa using (graded_constant h).mul hz

theorem graded_sum {I : Type} (s : Finset I) (z : I → ℂ)
    (hz : ∀ i ∈ s, Graded k (z i)) : Graded k (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using graded_zero k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hz i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

theorem graded_prod {I : Type} (s : Finset I) (n : I → ℕ) (z : I → ℂ)
    (hz : ∀ i ∈ s, Graded (n i) (z i)) :
    Graded (∑ i ∈ s, n i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using graded_constant (isAlgebraic_one (R:=ℚ) (A:=ℂ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (hz i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hz j (Finset.mem_insert_of_mem hj))

theorem of_period (hz : Polylog.Period k z) : Graded k z := by
  obtain ⟨I,p,hp,h⟩ := hz
  obtain ⟨i,v,hd,he⟩ := h.witness
  let f : Poly I := ∑ j, get i j * algebraMap qbar _ (v j:qbar)
  have read (g : GL I ℂ) :
      Degree.read p.toSys g f = Polylog.readCoord i v (p.P * g⁻¹) := by
    simp only [f,map_sum,map_mul,read_get,AlgHom.commutes,TMatrix.toSys_P,
      map_ratCast,Polylog.readCoord]
  refine ⟨I,p.toSys,hp,f,?_,?_⟩
  · rw [read,inv_one,mul_one,he]
  · intro t
    rw [read,Polylog.Power.ordinary_orbit,← he,Polylog.readCoord,Polylog.readCoord,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Units.val_mul,gradeUnit_val,diagonal_mul,hd,zpow_natCast,Units.val_pow_eq_pow_val,
      mul_assoc]

theorem Graded.bound (hz : Graded k z) (hne : z ≠ 0) (F : Polynomial qbar)
    (hm : Polynomial.aeval z F ∈ integralSpan d) : F.natDegree * k ≤ d := by
  obtain ⟨I,X,hX,p,hp,he⟩ := hz
  let f := Polynomial.aeval p F
  have h : Degree.read X 1 f ∈ integralSpan d := by
    unfold f
    rw [← Polynomial.aeval_algHom_apply,hp]
    exact hm
  obtain ⟨q,hq,hg⟩ := Degree.Result.bound PeriodInputs.bound hX f d h
    1 (one_mem _) 1 (one_mem _) (.refl ℂ)
  have eq : q = (F.map (algebraMap qbar ℂ)).comp (Polynomial.X^k * Polynomial.C z) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro u hu
    let t := Units.mk0 u (show u ≠ 0 from hu)
    change q.eval (t:ℂ) = _
    simp only [one_mul,mul_one] at hg
    rw [hg t,Polynomial.eval_comp,Polynomial.eval_map_algebraMap]
    unfold f
    rw [← Polynomial.aeval_algHom_apply,he,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    rfl
  rwa [eq,Polynomial.natDegree_comp,Polynomial.natDegree_map,Polynomial.natDegree_mul_C hne,
       Polynomial.natDegree_X_pow] at hq

theorem Graded.lower (hz : Graded k z) (hne : z ≠ 0) (hm : z ∈ integralSpan d) : k ≤ d := by
  have e := hz.bound hne (d:=d) Polynomial.X (by rw [Polynomial.aeval_X]; exact hm)
  simpa using e

end ChowlaMilnor.Dimension
