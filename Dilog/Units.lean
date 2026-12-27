import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The units in an unequal-power complement identity
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open Polynomial
namespace Polylog.Dilog

abbrev Auto := ℂ ≃ₐ[ℚ] ℂ

def RealOrbit (z : ℂ) : Prop := ∀ σ : Auto, (σ z).im = 0

def IntegerUnit (z : ℂ) : Prop := IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹

theorem IntegerUnit.mul {x y : ℂ} (hx : IntegerUnit x) (hy : IntegerUnit y) :
    IntegerUnit (x*y) :=
  ⟨hx.1.mul hy.1,by rw [mul_inv];exact hx.2.mul hy.2⟩

theorem fixed_integer {x : ℂ} (hx : IsIntegral ℤ x) (h : ∀ σ : Auto, σ x = x) :
    ∃ n : ℤ, (n:ℂ) = x := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨r,hr⟩ := (Fields.fixed_iff ℚ x).mp h
  change algebraMap ℚ ℂ r = x at hr
  rw [← hr,isIntegral_algebraMap_iff] at hx
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  refine ⟨n,?_⟩
  rw [← hr,← hn]
  simp

theorem fixed_unit {x : ℂ} (hx : IntegerUnit x) (hne : x ≠ 0)
    (h : ∀ σ : Auto, σ x = x) : x = 1 ∨ x = -1 := by
  obtain ⟨m,hm⟩ := fixed_integer hx.1 h
  obtain ⟨n,hn⟩ := fixed_integer hx.2 (fun σ => by rw [map_inv₀,h])
  have hmn : m*n = 1 := by
    have : (m:ℂ)*(n:ℂ) = 1 := by rw [hm,hn,mul_inv_cancel₀ hne]
    exact_mod_cast this
  rw [← hm]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with he|he <;> simp [he]

theorem complement_units {x : ℂ} {a b : ℕ} (hb : 0 < b) (hab : b < a)
    (h : x^a = (1-x)^b) : IntegerUnit x ∧ IntegerUnit (1-x) := by
  have ha : 0 < a := hb.trans hab
  have hi : IsIntegral ℤ x := by
    refine ⟨X^a + -((1-X)^b), monic_X_pow_add ?_,?_⟩
    · rw [degree_neg]
      have hl : natDegree ((1-(X:ℤ[X]))^b) ≤ b := by
        rw [natDegree_pow]
        exact (Nat.mul_le_mul_left _ (show (1-(X:ℤ[X])).natDegree ≤ 1 from
          (natDegree_sub_le _ _).trans (by simp))).trans (by simp)
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hl.trans_lt hab)
    · rw [← aeval_def,map_add,map_neg,map_pow,map_pow,map_sub,map_one,aeval_X,h,add_neg_cancel]
  have hj : IsIntegral ℤ (1-x) := isIntegral_one.sub hi
  have hne : x ≠ 0 := by
    intro e
    rw [e,zero_pow ha.ne',sub_zero,one_pow] at h
    exact zero_ne_one h
  have hi' : IsIntegral ℤ x⁻¹ := by
    have eq : x⁻¹ = x^(a-1) + ∑ i ∈ Finset.range b, (1-x)^i := by
      apply mul_left_cancel₀ hne
      have ht := mul_neg_geom_sum (1-x) b
      rw [sub_sub_cancel] at ht
      rw [mul_inv_cancel₀ hne,mul_add,← pow_succ',Nat.sub_add_cancel ha,h,ht,add_sub_cancel]
    rw [eq]
    exact (hi.pow _).add (IsIntegral.sum _ (fun i _ => hj.pow i))
  refine ⟨⟨hi,hi'⟩,hj,IsIntegral.of_pow hb ?_⟩
  rw [inv_pow,← h,← inv_pow]
  exact hi'.pow _

end Polylog.Dilog
