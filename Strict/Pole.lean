import Strict.Orbit
import Poly.Quotient
/-! # A criterion for a difference of polylogarithms divided by 2πi -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Orbit

variable {d : ℕ} (ξ η : ℂˣ)

private lemma direct_sum {I : Type} [DecidableEq I] [Fintype I] (X Y : HSys I) (t : ℂˣ) :
    (X.sum Y).P * (nu (X.sum Y) cc t)⁻¹ =
      glSum (X.P * (nu X cc t)⁻¹,Y.P * (nu Y cc t)⁻¹) := by
  simp only [nu,RSys.sum_P,RSys.sum_T,twist_glSum,← map_inv,← map_mul]
  rfl

private lemma den_val (i : Fin (d+1)) (hi : i.val = 1) :
    (standard ξ d).P.val i i = tatePeriod := by
  rw [standard_pos _ _ _ _ (by omega)]
  simp [hi]

private lemma inv_val (i : Fin (d+1)) (hi : i.val = 1) :
    ((standard ξ d).P⁻¹).val i i = tatePeriod⁻¹ := by
  rw [(standard ξ d).triangular_inv i i le_rfl, ite_eq_left rfl, standard_deg, hi]
  simp

def delta (ξ η : ℂˣ) (d : ℕ) := pathLi (d-1) ξ - pathLi (d-1) η

/-- An unnormalized highest column difference that survives at zero
provides an obstruction to membership in the effective KZ ring. -/
theorem outside_of_jump (hd : 1 ≤ d) (deg : DegreeBound) (rd : RingDescription)
    (hξ : HGeometric (standard ξ d).toSys) (hη : HGeometric (standard η d).toSys)
    (jump : (bridge ξ d).val (Fin.last d) 0 ≠ (bridge η d).val (Fin.last d) 0) :
    delta ξ η d / tatePeriod ∉ periodRing := by
  let i : Fin (d+1) := ⟨1,by omega⟩
  let a := Fin.last d
  let X := (standard ξ d).toSys
  let Y := (standard η d).toSys
  let Z := X.sum Y
  have hZ : HGeometric Z := (archRule qbar).closed.sum hξ hη
  let den : Poly (Fin (d+1) ⊕ Fin (d+1)) := get (.inl i) (.inl i)
  let dif : Poly (Fin (d+1) ⊕ Fin (d+1)) :=
    get (.inl a) (.inl 0) - get (.inr a) (.inr 0)
  let x := dif * getInv (.inl i) (.inl i)
  have dv : Degree.read Z 1 den = tatePeriod := by
    unfold den
    rw [read_get, inv_one, mul_one]
    change (X.sum Y).P.val _ _ = _
    rw [RSys.sum_P,glSum_val,Matrix.fromBlocks_apply₁₁]
    exact den_val ξ _ rfl
  have uv : Degree.read Z 1 dif = delta ξ η d := by
    unfold dif
    rw [map_sub,read_get,read_get,inv_one,mul_one]
    change (X.sum Y).P.val _ _ - (X.sum Y).P.val _ _ = _
    rw [RSys.sum_P,glSum_val,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂]
    change (standard ξ d).P.val a 0 - (standard η d).P.val a 0 = _
    simp only [standard_zero, a, Fin.val_last, show d ≠ 0 by omega, ite_false, delta]
  have xv : Degree.read Z 1 x = delta ξ η d / tatePeriod := by
    unfold x
    rw [map_mul,uv,read_inv,div_eq_mul_inv]
    have iv : (Z.P⁻¹).val (Sum.inl i) (Sum.inl i) = tatePeriod⁻¹ := by
      unfold Z
      rw [RSys.sum_P,← map_inv,glSum_val,Matrix.fromBlocks_apply₁₁]
      exact inv_val ξ _ rfl
    rw [iv]
  rw [← xv]
  refine pole deg rd hZ x den dif ?_ (entryPoly ξ d i i)
    (entryPoly ξ d a 0 - entryPoly η d a 0) ?_ ?_ (eval_diag_zero ξ _ rfl) ?_
  · rw [map_mul,xv,dv,uv,div_mul_cancel₀ _ tatePeriod_ne_zero]
  · intro t
    unfold along den Z
    rw [read_get,direct_sum,glSum_val,Matrix.fromBlocks_apply₁₁,eval_entry]
    rfl
  · intro t
    unfold along dif Z
    rw [map_sub,read_get,read_get,direct_sum,glSum_val,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂,Polynomial.eval_sub,eval_entry,eval_entry]
    rfl
  · unfold a
    rw [Polynomial.eval_sub,eval_top,eval_top]
    exact sub_ne_zero.mpr jump

end Strict.Orbit
