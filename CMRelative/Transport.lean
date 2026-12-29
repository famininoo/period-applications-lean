import CMRelative.Matroid

/-!
# Specializing effective periods on conjugate Hodge orbits

An effective period has a polynomial restriction to each conjugated
Hodge orbit, including a well-defined value at t = 0. We use a relation
rather than choosing a common geometric presentation for all periods.
The proof of uniqueness uses direct sums and the upstream genericity
and degree theorems.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Groups
namespace ChowlaMilnor.Transport

/-- A possibly degenerate orbit value. The parameter may be zero. -/
def At (σ : GalC) (t z w : ℂ) : Prop :=
  ∃ I : FI, ∃ A : HSys I, HGeometric A ∧ ∃ p : Poly I, Degree.read A 1 p = z ∧
    ∃ F : Polynomial ℂ, (∀ u : ℂˣ, Degree.read A (nu A σ u) p = F.eval (u:ℂ)) ∧ F.eval t = w

variable {σ : GalC} {t x y z w : ℂ}

theorem effective (σ : GalC) (t : ℂ) (hz : z ∈ periodRing) : ∃ w, At σ t z w := by
  obtain ⟨m,hm⟩ := Strict.Orbit.honest Strict.Bridge.description hz
  obtain ⟨I,A,hA,p,hp⟩ := Degree.Result.represented PeriodInputs.bound _ hz
  rw [← hp] at hm
  obtain ⟨F,_,hF⟩ := Degree.Result.bound PeriodInputs.bound hA p m hm
    1 (one_mem _) 1 (one_mem _) σ
  simp only [one_mul,mul_one] at hF
  exact ⟨_,I,A,hA,p,hp,F,fun u => (hF u).symm,rfl⟩

theorem At.unique (h : At σ t z w) (h' : At σ t z y) : w=y := by
  obtain ⟨I,A,hA,p,hp,F,hF,rfl⟩ := h
  obtain ⟨J,B,hB,q,hq,G,hG,rfl⟩ := h'
  have hc := (archRule qbar).closed.sum hA hB
  have h1 : Degree.read (A.sum B) 1 (left p) = Degree.read (A.sum B) 1 (right q) := by
    rw [read_left_one,read_right_one,hp,hq]
  have e : F=G := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro a ha
    let u := Units.mk0 a (show a ≠ 0 from ha)
    have eq := Degree.Result.generic PeriodInputs.bound hc _ _ h1 _
      (nu_mem (A.sum B) σ u)
    rw [nu_sum,read_left,read_right,hF,hG] at eq
    exact eq
  rw [e]

theorem fixed (hx : x ∈ qbar) : At σ t x x := by
  let b : qbar := ⟨x,hx⟩
  refine ⟨.of Unit,(TMatrix.tate 0).toSys,?_,algebraMap qbar _ b,?_,
     Polynomial.C x,?_,Polynomial.eval_C⟩
  · rw [TMatrix.tate_zero_toSys]
    exact .unit
  · rw [AlgHom.commutes]
    rfl
  · intro u
    rw [AlgHom.commutes,Polynomial.eval_C]
    rfl

lemma At.add (h : At σ t x y) (h' : At σ t z w) : At σ t (x+z) (y+w) := by
  obtain ⟨I,A,hA,p,hp,F,hF,rfl⟩ := h
  obtain ⟨J,B,hB,q,hq,G,hG,rfl⟩ := h'
  refine ⟨.of (I ⊕ J),A.sum B,(archRule qbar).closed.sum hA hB,left p + right q,?_,
    F+G,?_,Polynomial.eval_add⟩
  · rw [map_add,read_left_one,read_right_one,hp,hq]
  · intro u
    rw [map_add,nu_sum,read_left,read_right,hF,hG,Polynomial.eval_add]

lemma At.mul (h : At σ t x y) (h' : At σ t z w) : At σ t (x*z) (y*w) := by
  obtain ⟨I,A,hA,p,hp,F,hF,rfl⟩ := h
  obtain ⟨J,B,hB,q,hq,G,hG,rfl⟩ := h'
  refine ⟨.of (I ⊕ J),A.sum B,(archRule qbar).closed.sum hA hB,left p * right q,?_,
    F*G,?_,Polynomial.eval_mul⟩
  · rw [map_mul,read_left_one,read_right_one,hp,hq]
  · intro u
    rw [map_mul,nu_sum,read_left,read_right,hF,hG,Polynomial.eval_mul]

lemma At.sum {I : Type} (s : Finset I) {x y : I → ℂ}
    (h : ∀ i ∈ s, At σ t (x i) (y i)) :
    At σ t (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact fixed qbar.zero_mem
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

open MvPolynomial

lemma At.polynomial {I : Type} {x y : I → ℂ}
    (h : ∀ i, At σ t (x i) (y i)) (P : MvPolynomial I qbar) :
    At σ t (aeval x P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact fixed a.property
  | add p q hp hq =>
    rw [map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    exact hp.mul (h i)

lemma At.denominator (hx : At σ t x y) (hz : At σ t z w)
    (h : x ≠ 0) (hr : z/x ∈ periodRing) (hy : y=0) : w=0 := by
  obtain ⟨u,hu⟩ := effective σ t hr
  have e := hu.mul hx
  rw [div_mul_cancel₀ _ h,hy,mul_zero] at e
  exact hz.unique e

end ChowlaMilnor.Transport
