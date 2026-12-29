import CMRelative.Hypercube
import Power.IntegralDegree

/-! # Sharp-dimensional presentations of finite products of Hurwitz values -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open MeasureTheory MvPolynomial
namespace ChowlaMilnor.Hypercube

def box (k q a : ℕ) : Presentation k where
  region := (Polylog.Cube.presentation 0 k).region
  numerator := (q:MvPolynomial (Fin k) realAlg)^k * (∏ i, X i)^(a-1)
  denominator := 1 - (∏ i, X i)^q

variable {k q a : ℕ} [NeZero q]

lemma domain (k q a : ℕ) : (box k q a).domain = Polylog.Cube.Box k :=
  Polylog.Cube.domain 0 k

lemma integrand (k q a : ℕ) : (box k q a).integrand = (kernel q a (k:=k)) := by
  funext x
  simp only [Presentation.integrand,box,map_sub,map_one,map_mul,map_natCast,
    map_pow,map_prod,aeval_X,kernel]

lemma valid (hk : 2 ≤ k) (ha : 1 ≤ a) : (box k q a).Valid := by
  constructor
  · intro h
    have hz := congrArg (aeval (fun _ : Fin k => (0:ℝ))) h
    have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
    simp [box,NeZero.ne q,show k≠0 by omega] at hz
  · rw [integrand,domain]
    apply Integrable.of_integral_ne_zero
    rw [total hk ha]
    exact (sum_pos hk a).ne'

lemma upper (hk : 2 ≤ k) (ha : 1 ≤ a) : IsRealPeriodIn k (sumReal k q a) := by
  refine ⟨box k q a,valid hk ha,?_⟩
  rw [Presentation.value,domain,integrand,total hk ha]

lemma prod_upper {I : Type} (s : Finset I) (n : I → ℕ) (z : I → ℝ)
    (h : ∀ i ∈ s, IsRealPeriodIn (n i) (z i)) :
    IsRealPeriodIn (∑ i ∈ s, n i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Polylog.Power.one_presentation
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact Polylog.Power.product_presentation (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end ChowlaMilnor.Hypercube
