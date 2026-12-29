import CMRelative.Coordinates

/-! # Dual derivations for independent rows at a given weight -/

noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Finset
namespace ChowlaMilnor.Relative

variable {K : IntermediateField qbar ℂ} {k q : ℕ} [NeZero q]

lemma read_form (D : CDer) (hD : K ≤ D.constField) (k : ℕ) (f : (ZMod q)ˣ → K) :
    D (form k f) = (q:ℂ)^k * ∑ a, (f a:ℂ) * D (residue k (a:ZMod q)) := by
  rw [form,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [lifted,D.leibniz,CDer.mem_constField.mp (hD (f a).property),smul_zero,add_zero,
      D.leibniz,CDer.mem_constField.mp (pow_mem (D.constField.natCast_mem _) _),smul_zero,
      add_zero,smul_eq_mul,smul_eq_mul,mul_left_comm]

def factor (q k : ℕ) : ℂ := (q:ℂ)^k * (2*(k:ℂ))

lemma factor_ne (q : ℕ) [NeZero q] (hk : 2 ≤ k) : factor q k ≠ 0 := by
  have : k ≠ 0 := by omega
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _)))
    (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr this))

/-- A single cyclotomic coefficient, with its reflection, is read
by a derivation killing the entire ground field and all other weights. -/
lemma Rotations.read (h : Rotations K k) (hk : 2 ≤ k) (u : (ZMod q)ˣ) :
    ∃ D : CDer, K ≤ D.constField ∧
      (∀ f : (ZMod q)ˣ → K, D (form k f) = factor q k * (antisym k f u:ℂ)) ∧
      ∀ {m r : ℕ} [NeZero r], 2 ≤ m → m ≠ k →
        ∀ f : (ZMod r)ˣ → K, D (form m f) = 0 := by
  obtain ⟨D,hD,ht,ho⟩ := h.isolate hk u
  refine ⟨D,hD,?_,?_⟩
  · intro f
    rw [read_form D hD,coe_antisym,factor,mul_assoc]
    congr 1
    have e (a : (ZMod q)ˣ) :
        (f a:ℂ) * D (residue k (a:ZMod q)) =
        (if a=u then 2*(k:ℂ)*(f a:ℂ) else 0) -
        (if a= -u then 2*(k:ℂ)*((-1:ℂ)^k * (f a:ℂ)) else 0) := by
      simp only [ht,neg_eq_iff_eq_neg]
      split_ifs <;> ring
    simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',mem_univ,ite_true,mul_sub]
  · intro m r hr hm ne f
    rw [read_form D hD]
    simp [ho hm ne]

lemma dual_expansion {A : Type} [Fintype A] [DecidableEq A]
    (L : (A → K) →ₗ[K] K) (v : A → K) :
    ∑ u, (L (Pi.single u 1):ℂ) * (v u:ℂ) = (L v:ℂ) := by
  have he : (∑ u, v u • Pi.single u (1:K) : A → K) = v := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hx := congrArg L he
  rw [map_sum] at hx
  simp only [L.map_smul,smul_eq_mul,mul_comm (v _)] at hx
  exact_mod_cast hx

theorem Rotations.dual (h : Rotations K k) (hk : 2 ≤ k) (L : ((ZMod q)ˣ → K) →ₗ[K] K) :
    ∃ E : CDer, K ≤ E.constField ∧
      (∀ f : (ZMod q)ˣ → K, E (form k f) = factor q k * (L (antisym k f):ℂ)) ∧
      ∀ {m r : ℕ} [NeZero r], 2 ≤ m → m ≠ k →
        ∀ f : (ZMod r)ˣ → K, E (form m f) = 0 := by
  choose D hD ht ho using fun u : (ZMod q)ˣ => h.read hk u
  let g (u : (ZMod q)ˣ) : ℂ := L (Pi.single u 1)
  let F : ((ZMod q)ˣ → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun a => ∑ u, g u * a u
    map_add' := fun a b => by simp [mul_add,Finset.sum_add_distrib]
    map_smul' := fun c a => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  let E := CDer.combine F D
  have ev (z : ℂ) : E z = ∑ u, g u * D u z := rfl
  refine ⟨E,?_,?_,?_⟩
  · intro z hz
    rw [CDer.mem_constField,ev]
    exact sum_eq_zero fun u _ => by rw [CDer.mem_constField.mp (hD u hz),mul_zero]
  · intro f
    rw [ev,← dual_expansion L (antisym k f), Finset.mul_sum]
    exact sum_congr rfl fun u _ => by rw [ht,mul_left_comm]
  · intro m r hr hm ne f
    rw [ev]
    exact sum_eq_zero fun u _ => by rw [ho u hm ne f,mul_zero]

end ChowlaMilnor.Relative
