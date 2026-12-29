import CM.ProductLinear
import CM.Velocity
import OAI.NumberTheory.Transcendence.Shared.CDer

/-!
# Inverting the skew part of a cyclic family of special values

At each weight we require translations only at a single modulus.
The field of constants can depend on the weight.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Finset
namespace ChowlaMilnor.Relative

/-- A field of constants may be any subfield containing the algebraic numbers. -/
def Rotations (K : IntermediateField qbar ℂ) (k : ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (t : (ZMod q)ˣ), ∃ D : CDer, K ≤ D.constField ∧
    (∀ a : (ZMod q)ˣ, D (residue k (a:ZMod q)) =
       2*(k:ℂ)*(residue k ((a:ZMod q)*(t:ZMod q)) -
         (-1:ℂ)^k * residue k (((-a:(ZMod q)ˣ):ZMod q)*(t:ZMod q)))) ∧
    ∀ {m r : ℕ} [NeZero r], 2 ≤ m → m ≠ k →
      ∀ a : (ZMod r)ˣ, D (residue m (a:ZMod r)) = 0

variable {K : IntermediateField qbar ℂ} {k q : ℕ} [NeZero q]

theorem Rotations.mono {L : IntermediateField qbar ℂ} (h : Rotations K k) (hl : L ≤ K) :
    Rotations L k := by
  intro q hq t
  obtain ⟨D,hD,hm⟩ := h q t
  exact ⟨D,hl.trans hD,hm⟩

/-- At one chosen residue the response is 1. At its reflection it is
determined by parity. At every other residue it vanishes. -/
theorem Rotations.isolate (h : Rotations K k) (hk : 2 ≤ k) (u : (ZMod q)ˣ) :
    ∃ E : CDer, K ≤ E.constField ∧
      (∀ a : (ZMod q)ˣ, E (residue k (a:ZMod q)) = 2*(k:ℂ)*
        ((if a=u then 1 else 0) - (-1:ℂ)^k * (if -a=u then 1 else 0))) ∧
      ∀ {m r : ℕ} [NeZero r], 2 ≤ m → m ≠ k →
        ∀ a : (ZMod r)ˣ, E (residue m (a:ZMod r)) = 0 := by
  choose D hD ht ho using h q
  obtain ⟨g,hg⟩ := Products.inverse_row hk u
  let L : ((ZMod q)ˣ → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun a => ∑ t, g t * a t
    map_add' := fun a b => by simp [mul_add,Finset.sum_add_distrib]
    map_smul' := fun c a => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  let E := CDer.combine L D
  have ev (z : ℂ) : E z = ∑ t, g t * D t z := rfl
  refine ⟨E,?_,?_,?_⟩
  · intro z hz
    rw [CDer.mem_constField,ev]
    exact sum_eq_zero fun t _ => by rw [CDer.mem_constField.mp (hD t hz),mul_zero]
  · intro a
    rw [ev, ← hg a, ← hg (-a)]
    simp only [ht,Finset.mul_sum,mul_sub,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · intro m r hr hm he a
    rw [ev]
    exact sum_eq_zero fun t _ => by rw [ho t hm he a,mul_zero]

end ChowlaMilnor.Relative
