import Scale.Eigen

/-!
# A character action on a filtered algebra

Every element of a filtration step must lie in an invariant finite
dimensional subspace of the same step. The steps themselves can have
infinite dimension. A character of the additive eigenvalue group acts
by homotheties on the generalized eigenspaces.
-/
noncomputable section
namespace PeriodScaling
open Module
variable {K A : Type} [Field K] [Field A] [Algebra K A]

structure Filtered (P : Subalgebra K A) (V : ℕ → Submodule K A) (D : End K A) : Prop where
  leibniz : ProductRule D
  union : ∀ x, x ∈ P ↔ ∃ n, x ∈ V n
  finite : ∀ n x, x ∈ V n → ∃ W : Submodule K A, Module.Finite K W ∧ x ∈ W ∧
    W ≤ V n ∧ ∀ z ∈ W, D z ∈ W

def Scales (D S : End K A) (χ : K → K) : Prop :=
  ∀ a, ∀ x ∈ D.maxGenEigenspace a, S x = χ a • x

variable [IsAlgClosed K] {P : Subalgebra K A} {V : ℕ → Submodule K A} {D S T : End K A}
    {χ : K → K}

lemma Filtered.induction (h : Filtered P V D) {x : A} (hx : x ∈ P)
    {p : A → Prop} (z : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (eig : ∀ a, ∀ y ∈ D.maxGenEigenspace a, p y) : p x := by
  obtain ⟨n,hn⟩ := (h.union x).mp hx
  obtain ⟨W,_,hw,_,hd⟩ := h.finite n x hn
  exact induction_on W hd _ hw z add (fun a y e _ => eig a y e)

lemma preserves (h : Filtered P V D) (hs : Scales D S χ) {n : ℕ} {x : A} (hx : x ∈ V n) :
    S x ∈ V n := by
  obtain ⟨W,_,hw,hle,hd⟩ := h.finite n x hx
  refine induction_on (p:=fun z => S z ∈ V n) W hd _ hw ?_ ?_ ?_
  · rw [map_zero];exact Submodule.zero_mem _
  · intro a b ha hb;rw [map_add];exact Submodule.add_mem _ ha hb
  · intro a y e hy
    rw [hs a y e]
    exact (V n).smul_mem _ (hle hy)

lemma preserves_algebra (h : Filtered P V D) (hs : Scales D S χ) {x : A} (hx : x ∈ P) :
    S x ∈ P := by
  obtain ⟨n,hn⟩ := (h.union x).mp hx
  exact (h.union _).mpr ⟨n,preserves h hs hn⟩

lemma inverse (h : Filtered P V D) {ψ : K → K} (hs : Scales D S χ) (ht : Scales D T ψ)
    (hχ : ∀ a, χ a * ψ a = 1) {x : A} (hx : x ∈ P) : T (S x) = x := by
  refine h.induction (p:=fun z => T (S z) = z) hx (by simp) ?_ ?_
  · intro a b ha hb;rw [map_add,map_add,ha,hb]
  · intro a y e;rw [hs a y e,map_smul,ht a y e,smul_smul,hχ,one_smul]

lemma multiplicative (h : Filtered P V D) (hs : Scales D S χ)
    (hχ : ∀ a b, χ (a+b) = χ a * χ b) {x y : A} (hx : x ∈ P) (hy : y ∈ P) :
    S (x*y) = S x * S y := by
  refine h.induction (p:=fun z => S (x*z) = S x * S z) hy (by simp) ?_ ?_
  · intro a b ha hb;rw [mul_add,map_add,map_add,mul_add,ha,hb]
  intro b w hw
  refine h.induction (p:=fun z => S (z*w) = S z * S w) hx (by simp) ?_ ?_
  · intro a c ha hc;rw [add_mul,map_add,map_add,add_mul,ha,hc]
  intro a z hz
  rw [hs _ _ (multiply h.leibniz hz hw),hs a z hz,hs b w hw,hχ]
  simp only [Algebra.smul_def,map_mul]
  ring

omit [IsAlgClosed K] in
lemma eigen {x : A} {a : K} (h : D x = a • x) : x ∈ D.maxGenEigenspace a := by
  rw [End.mem_maxGenEigenspace]
  exact ⟨1,by rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,h,sub_self]⟩

/-- A ring automorphism with the prescribed scaling and preservation of every step. -/
theorem action (h : Filtered P V D) (χ : K → K) (h0 : χ 0 = 1)
    (hχ : ∀ a b, χ (a+b) = χ a * χ b) :
    ∃ σ : P ≃+* P, (∀ (x : P) n, x.val ∈ V n ↔ (σ x).val ∈ V n) ∧
      (∀ a (x : P), x.val ∈ D.maxGenEigenspace a → (σ x).val = χ a • x.val) := by
  obtain ⟨S,hs⟩ := prescribe D χ
  obtain ⟨T,ht⟩ := prescribe D (fun a => χ (-a))
  have hv : ∀ a, χ a * χ (-a) = 1 := by intro a;rw [← hχ,add_neg_cancel,h0]
  have hw : ∀ a, χ (-a) * χ a = 1 := by intro a;rw [mul_comm,hv]
  let σ : P ≃+* P := {
    toFun := fun x => ⟨S x.val,preserves_algebra h hs x.property⟩
    invFun := fun x => ⟨T x.val,preserves_algebra h ht x.property⟩
    left_inv := fun x => Subtype.ext (inverse h hs ht hv x.property)
    right_inv := fun x => Subtype.ext (inverse h ht hs hw x.property)
    map_add' := fun x y => Subtype.ext (map_add S x.val y.val)
    map_mul' := fun x y => Subtype.ext (multiplicative h hs hχ x.property y.property) }
  refine ⟨σ,fun x n => ⟨fun e => preserves h hs e,?_⟩,fun a x e => hs a x.val e⟩
  intro e
  have he : T (S x.val) ∈ V n := preserves h ht e
  rwa [inverse h hs ht hv x.property] at he

end PeriodScaling
