import CMRelative.Translation
import OAI.NumberTheory.Transcendence.Shared.TatePi
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! # The relative algebraic matroid of Hurwitz linear forms

For one denominator and weight, each linear form is represented by
its coefficient vector minus its signed reflection. We work over a field
containing the algebraic numbers and π.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Finset
namespace ChowlaMilnor.Relative

variable {K : IntermediateField qbar ℂ} {k q : ℕ} [NeZero q]

def antisym (k : ℕ) (f : (ZMod q)ˣ → K) (a : (ZMod q)ˣ) : K :=
  f a - (-1:K)^k * f (-a)

def form (k : ℕ) (f : (ZMod q)ˣ → K) : ℂ :=
  ∑ a, (f a:ℂ) * value k a

omit [NeZero q] in
lemma coe_antisym (k : ℕ) (f : (ZMod q)ˣ → K) (a : (ZMod q)ˣ) :
    (antisym k f a:ℂ) = (f a:ℂ) - (-1:ℂ)^k * (f (-a):ℂ) := by
  change algebraMap K ℂ (f a - (-1:K)^k * f (-a)) = _
  rw [map_sub,map_mul,map_pow,map_neg,map_one]
  rfl

lemma lifted (k : ℕ) (a : (ZMod q)ˣ) :
    value k a = (q:ℂ)^k * residue k (a:ZMod q) := by
  rw [value,residue,toAddCircle_apply,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))),one_mul]

lemma symmetric (hπ : (Real.pi:ℂ) ∈ K) (hk : 2 ≤ k) (a : (ZMod q)ˣ) :
    value k a + (-1:ℂ)^k * value k (-a) ∈ K := by
  have e := reflected_residue hk (a:ZMod q) 1
  rw [mul_one] at e
  rw [lifted,lifted,Units.val_neg,mul_left_comm ((-1:ℂ)^k),← mul_add,e]
  have ht : tate ∈ K := (tatePeriod_mem_iff_pi K).mpr hπ
  exact K.mul_mem (pow_mem (K.natCast_mem _) _)
    (K.mul_mem (pow_mem ht _) (K.algebraMap_mem ⟨_,algebraic_eval _ _ (root_algebraic _)⟩))

lemma deriv_symmetric (hπ : (Real.pi:ℂ) ∈ K) (hk : 2 ≤ k)
    (D : Derivation K ℂ ℂ) (a : (ZMod q)ˣ) :
    (-1:ℂ)^k * D (value k (-a)) = -D (value k a) := by
  have e := D.map_algebraMap (⟨_,symmetric hπ hk a⟩:K)
  change D (value k a + (-1:ℂ)^k * value k (-a)) = 0 at e
  rw [map_add,D.leibniz] at e
  have hz : D ((-1:ℂ)^k) = 0 := by
    simp
  rw [hz,smul_zero,add_zero,smul_eq_mul] at e
  exact eq_neg_of_add_eq_zero_right e

lemma deriv_form (hπ : (Real.pi:ℂ) ∈ K) (hk : 2 ≤ k)
    (D : Derivation K ℂ ℂ) (f : (ZMod q)ˣ → K) :
    ∑ a, (antisym k f a:ℂ) * D (value k a) = 2 * D (form k f) := by
  have e (a : (ZMod q)ˣ) :
      (antisym k f a:ℂ) * D (value k a) =
       (f a:ℂ) * D (value k a) + (f (-a):ℂ) * D (value k (-a)) := by
    have hn := deriv_symmetric hπ hk D (-a)
    rw [neg_neg] at hn
    rw [coe_antisym,sub_mul,mul_comm ((-1:ℂ)^k),mul_assoc,hn,mul_neg,sub_neg_eq_add]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have hs := Equiv.sum_comp (Equiv.neg (ZMod q)ˣ) (fun a => (f a:ℂ) * D (value k a))
  simp only [Equiv.neg_apply] at hs
  rw [hs,two_mul,form,map_sum]
  have hz (a : (ZMod q)ˣ) : D ((f a:ℂ) * value k a) = (f a:ℂ) * D (value k a) := by
    rw [D.leibniz,show D (f a:ℂ) = 0 from D.map_algebraMap _,smul_zero,add_zero,smul_eq_mul]
  simp only [hz]

variable {ι : Type} {f : ι → (ZMod q)ˣ → K}

/-- Necessity uses the classical reflection formula. -/
theorem necessary (hπ : (Real.pi:ℂ) ∈ K) (hk : 2 ≤ k)
    (ha : AlgebraicIndependent K (fun i => form k (f i))) :
    LinearIndependent K (fun i => antisym k (f i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  obtain ⟨D,hD⟩ := FieldDerivation.algebraicIndependent_iff_deriv.mp ha
    (fun i => if i=j then 1 else 0)
  have hs : (∑ i ∈ s, (c i:ℂ) * (2 * D (form k (f i)))) = 0 := by
    simp_rw [← deriv_form hπ hk,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have he := congrFun hc a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    simp only [← mul_assoc,← Finset.sum_mul]
    rw [show (∑ i ∈ s, (c i:ℂ) * (antisym k (f i) a:ℂ)) = 0 by
      exact_mod_cast he,zero_mul]
  rw [Finset.sum_eq_single_of_mem j hj] at hs
  · simpa [hD] using hs
  · intro i _ hi
    rw [hD,ite_eq_right hi,mul_zero,mul_zero]

end ChowlaMilnor.Relative
