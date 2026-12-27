import CM.ProductAction

/-!
# Inverting all independent multiplicative translates of a product

A square translation matrix has trivial kernel by the one-variable
Dirichlet character calculation. Its dual point masses multiply.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor.Products

variable {b n : ℕ} [NeZero b]

def matrix (n : ℕ) : ((ZMod b)ˣ → ℂ) →ₗ[ℂ] ((ZMod b)ˣ → ℂ) where
  toFun f := bundle n f
  map_add' f g := by
    funext t
    simp only [bundle,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    funext t
    simp only [bundle,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem inverse_row (hn : 2 ≤ n) (u : (ZMod b)ˣ) :
    ∃ g : (ZMod b)ˣ → ℂ, ∀ a : (ZMod b)ˣ,
      ∑ t, g t * residue n ((a:ZMod b)*(t:ZMod b)) = if a=u then 1 else 0 := by
  have h : Function.Injective (matrix (b:=b) n) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun f hf => funext (bundle_injective hn f (congrFun hf))
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective h
    (fun a : (ZMod b)ˣ => if a=u then 1 else 0)
  refine ⟨g,fun a => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl (fun t _ => ?_)) (congrFun hg a)
  rw [mul_comm (a:ZMod b)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

omit [DecidableEq ι] in
def translated (k : ι → ℕ) (a t : Tuple q) : ℂ :=
  ∏ i, residue (k i) ((a i:ZMod (q i))*(t i:ZMod (q i)))

def combined (k : ι → ℕ) (f : Tuple q → ℂ) (t : Tuple q) : ℂ :=
  ∑ a, f a * translated k a t

theorem dual (hk : ∀ i, 2 ≤ k i) (u : Tuple q) :
    ∃ g : Tuple q → ℂ, ∀ a : Tuple q,
      ∑ t, g t * translated k a t = if a=u then 1 else 0 := by
  classical
  choose h hh using fun i => inverse_row (hk i) (u i)
  refine ⟨fun t => ∏ i, h i (t i),fun a => ?_⟩
  have e := Fintype.prod_sum (fun i (v : (ZMod (q i))ˣ) =>
    h i v * residue (k i) ((a i:ZMod (q i))*(v:ZMod (q i))))
  simp only [Finset.prod_mul_distrib, hh] at e
  refine Eq.trans e.symm ?_
  by_cases he : a=u
  · subst a
    simp
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem injective (hk : ∀ i, 2 ≤ k i) (f : Tuple q → ℂ)
    (h : ∀ t, combined k f t = 0) : ∀ a, f a = 0 := by
  intro a
  obtain ⟨g,hg⟩ := dual hk a
  have hz : ∑ t, g t * combined k f t = 0 := by simp [h]
  unfold combined at hz
  simp only [Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  have he (b : Tuple q) : ∑ t, g t * (f b * translated k b t) =
      if b=a then f b else 0 := by
    simp_rw [mul_left_comm _ (f b),← Finset.mul_sum,hg]
    split <;> simp
  simpa only [he,Finset.sum_ite_eq',mem_univ,ite_true] using hz

end ChowlaMilnor.Products
