import CMRelative.Dimension

/-! # Detecting cancellation weight by weight in sums of products -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open ChowlaMilnor.Hypercube
open Finset Polynomial
namespace ChowlaMilnor.Dimension

/-- The polynomial on the identity Hodge cocharacter. -/
def Profile (F : Polynomial ℂ) : Prop :=
  ∃ I : FI, ∃ X : HSys I, HGeometric X ∧
  ∃ p : Poly I, Degree.read X 1 p = F.eval 1 ∧
    ∀ t : ℂˣ, Degree.read X (nu X (.refl ℂ) t) p = F.eval (t:ℂ)

variable {k l d : ℕ} {z w : ℂ} {F G : Polynomial ℂ}

theorem Profile.add (hF : Profile F) (hG : Profile G) : Profile (F+G) := by
  obtain ⟨I,A,hA,p,hp,he⟩ := hF
  obtain ⟨J,B,hB,q,hq,hf⟩ := hG
  refine ⟨.of (I ⊕ J),A.sum B,(archRule qbar).closed.sum hA hB,left p + right q,?_,?_⟩
  · rw [map_add,read_left_one,read_right_one,hp,hq,eval_add]
  · intro t
    rw [map_add,nu_sum,read_left,read_right,he,hf,eval_add]

theorem Graded.profile (hz : Graded k z) : Profile (C z * X^k) := by
  obtain ⟨I,A,hA,p,hp,he⟩ := hz
  refine ⟨I,A,hA,p,?_,?_⟩
  · rw [hp,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  · intro t
    rw [he,eval_mul,eval_C,eval_pow,eval_X,mul_comm]

theorem Profile.bound (h : Profile F) (hm : F.eval 1 ∈ integralSpan d) : F.natDegree ≤ d := by
  obtain ⟨I,A,hA,p,hp,he⟩ := h
  rw [← hp] at hm
  obtain ⟨q,hq,hg⟩ := Degree.Result.bound PeriodInputs.bound hA p d hm
     1 (one_mem _) 1 (one_mem _) (.refl ℂ)
  have eq : q = F := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro u hu
    let t := Units.mk0 u (show u ≠ 0 from hu)
    change q.eval (t:ℂ) = F.eval (t:ℂ)
    simp only [one_mul,mul_one] at hg
    rw [hg t,he]
  rwa [eq] at hq

variable {J : Type} (s : Finset J) (m : J → ℕ) (x : J → ℂ)

lemma profile_sum (hg : ∀ j ∈ s, Graded (m j) (x j)) :
    Profile (∑ j ∈ s, C (x j) * X^(m j)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (graded_zero 0).profile
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hg j (mem_insert_self _ _)).profile.add
      (ih fun a ha => hg a (mem_insert_of_mem ha))

theorem high_vanish (hg : ∀ j ∈ s, Graded (m j) (x j))
    (hm : ∑ j ∈ s, x j ∈ integralSpan d) {n : ℕ} (hn : d < n) :
    ∑ j ∈ s with m j = n, x j = 0 := by
  have hd := (profile_sum s m x hg).bound (d:=d) (by simpa [eval_finsetSum] using hm)
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_filter,eq_comm (a:=n)] using hz

theorem spectrum (hg : ∀ j ∈ s, Graded (m j) (x j))
    (hu : ∀ j ∈ s, m j ≤ d → x j ∈ integralSpan d) :
    ∑ j ∈ s, x j ∈ integralSpan d ↔ ∀ n > d, ∑ j ∈ s with m j = n, x j = 0 := by
  classical
  refine ⟨fun h _ hn => high_vanish s m x hg h hn,fun h => ?_⟩
  have he := Finset.sum_fiberwise_of_maps_to (s:=s) (t:=s.image m) (g:=m)
    (fun j hj => mem_image_of_mem _ hj) x
  rw [← he]
  refine Submodule.sum_mem _ (fun n _ => ?_)
  rcases le_or_gt n d with hnd|hnd
  · refine Submodule.sum_mem _ (fun j hj => ?_)
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact hu j hj (he.trans_le hnd)
  rw [h n hnd]
  exact zero_mem _

variable {I : J → Type} [∀ j, Fintype (I j)] {n m' b : ∀ j, I j → ℕ}
  [∀ j i, NeZero (m' j i)]

theorem products_span_iff
    (hn : ∀ j i, 2 ≤ n j i) (hb : ∀ j i, 1 ≤ b j i) (hm : ∀ j i, b j i ≤ m' j i)
    (c : J → qbar) (d : ℕ) :
    ∑ j ∈ s, (c j:ℂ) * (∏ i, H (n j i) (m' j i) (b j i)) ∈ integralSpan d ↔
      ∀ r > d, ∑ j ∈ s with (∑ i, n j i) = r,
        (c j:ℂ) * (∏ i, H (n j i) (m' j i) (b j i)) = 0 := by
  apply spectrum s (fun j => ∑ i, n j i)
  · intro j _
    apply Graded.scale _ (mem_algebraicClosure_iff.mp (c j).property)
    exact graded_prod _ _ _ (fun i _ => graded_H (hn j i) (b j i))
  intro j _ hd
  obtain ⟨z,he,hp,_,_⟩ := presentation (hn j) (hb j) (hm j)
  rw [← he]
  exact (integralSpan d).smul_mem (c j) (Submodule.subset_span ⟨z,⟨_,hd,hp⟩,rfl⟩)

end ChowlaMilnor.Dimension
