import Poly.Transport
import Poly.Values

/-!
# Weight-homogeneous products and separation of distinct degrees
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate

noncomputable section
namespace Polylog

theorem Period.mul {x y : ℂ} {k l : ℤ} (hx : Period k x) (hy : Period l y) :
    Period (k+l) (x*y) := by
  obtain ⟨n,p,hp,i,hi,u,hu,rfl⟩ := hx
  obtain ⟨m,q,hq,j,hj,v,hv,rfl⟩ := hy
  refine ⟨.of (n × m),p.tens q,?_,(i,j),?_,_,TMatrix.mem_tens_bet hu hv,rfl⟩
  · rw [TMatrix.tens_toSys]
    exact (archRule qbar).closed.tens hp hq
  · simp only [TMatrix.tens_deg,hi,hj]

theorem Period.product {ι : Type} (s : Finset ι) (k : ι → ℤ) (x : ι → ℂ)
    (h : ∀ i ∈ s, Period (k i) (x i)) :
    Period (∑ i ∈ s, k i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Period.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Period.pow {x : ℂ} {k : ℤ} (h : Period k x) (n : ℕ) : Period ((n:ℤ)*k) (x^n) := by
  induction n with
  | zero => simpa using Period.one
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul h

/-- Every nonzero period read in a nonzero degree on a geometric
Tate-triangular system is transcendental. -/
theorem Period.transcendental [GeometricGeneric] {x : ℂ} {k : ℤ}
    (h : Period k x) (hk : k ≠ 0) (hx : x ≠ 0) : Transcendental ℚ x := by
  intro ha
  have eh : IsAlgebraic ℚ (∑ _i ∈ ({0}:Finset ℕ), (1:ℂ)*x) := by simpa using ha
  have u := coefficient_transport (d:=fun _ => k) (x:=fun _ => x) (s:=({0}:Finset ℕ))
    (fun _ _ => h) (fun _ => 1) (fun _ => isAlgebraic_one) eh (RingEquiv.refl ℂ) hk
  exact hx (by simpa using u)

theorem monomial_descent [GeometricGeneric] {ι : Type} (k : ι → ℤ) (x : ι → ℂ)
    (hx : ∀ i, Period (k i) (x i)) (s : Finset (ι →₀ ℕ))
    (c : (ι →₀ ℕ) → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i))
    (hz : IsAlgebraic ℚ (∑ a ∈ s, c a * (∏ i ∈ a.support, x i ^ a i)))
    (σ : GalC) (w : ℤ) (hw : w ≠ 0) :
    ∑ a ∈ s, (if ∑ i ∈ a.support, (a i:ℤ) * k i = w
      then σ (c a) * (∏ i ∈ a.support, x i ^ a i) else 0) = 0 := by
  refine coefficient_transport (s:=s) (d:=fun a => ∑ i ∈ a.support, (a i:ℤ) * k i)
    (x:=fun a => ∏ i ∈ a.support, x i ^ a i) ?_ c hc hz σ hw
  intro a _
  exact Period.product a.support (fun i => (a i:ℤ) * k i) (fun i => x i ^ a i)
    fun i _ => (hx i).pow (a i)

end Polylog
