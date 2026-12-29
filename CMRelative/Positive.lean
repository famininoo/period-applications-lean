import CMRelative.SACost
import CMRelative.Multiple

/-!
# Semialgebraic volumes for positive integrals

A positive integrand supplies a subgraph without having to subtract
volumes. Products are integrated first, with separate coordinates,
then realized using just one additional coordinate.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open ChowlaMilnor.Dimension
open MeasureTheory Set
namespace ChowlaMilnor.Fibers

local instance : SA.QE := SA.QE.assembled

/-- A nonnegative semialgebraic integrand, extended by zero off its domain. -/
def PositiveIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ f : Space n → ℝ, SA ∅ f ∧ Integrable f ∧ (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = x

/-- The volume degree of a nonzero real number, in terms of its absolute
value. The convention for zero is kept separate. -/
def Wan (x : ℝ) (n : ℕ) : Prop :=
  x ≠ 0 ∧ 1 ≤ n ∧ VolumeIn n |x| ∧ ∀ d, 1 ≤ d → VolumeIn d |x| → n ≤ d

variable {m n k : ℕ} {x y : ℝ}

lemma PositiveIn.volume (hx : PositiveIn n x) : VolumeIn (n+1) x := by
  obtain ⟨f,hf,hi,hp,rfl⟩ := hx
  exact subgraph hf hi hp

lemma PositiveIn.nonneg (hx : PositiveIn n x) : 0 ≤ x := by
  obtain ⟨f,_,_,hp,rfl⟩ := hx
  exact integral_nonneg hp

lemma PositiveIn.integral (hx : PositiveIn n x) : IntegralIn n x := by
  obtain ⟨f,hf,hi,_,rfl⟩ := hx
  exact ⟨f,hf,hi,rfl⟩

lemma PositiveIn.of_presentation {p : Presentation n} (hp : p.Valid)
    (h : ∀ y ∈ p.domain, 0 ≤ p.integrand y) : PositiveIn n p.value :=
  ⟨p.total,p.sa_total,(p.valid_total.mp hp).2,indicator_nonneg h,p.integral_total⟩

lemma PositiveIn.mul (hx : PositiveIn m x) (hy : PositiveIn n y) :
    PositiveIn (m+n) (x*y) := by
  obtain ⟨f,hf,hi,hp,rfl⟩ := hx
  obtain ⟨g,hg,hj,hq,rfl⟩ := hy
  let F (z : Space m × Space n) := f z.1 * g z.2
  refine ⟨F ∘ splitCoords m n,?_,?_,fun _ => mul_nonneg (hp _) (hq _),?_⟩
  · change SA ∅ (fun z : Space (m+n) =>
      f (fun i => z (Fin.castAdd n i)) * g (fun j => z (Fin.natAdd m j)))
    sadef
  · exact ((splitCoords_mp m n).integrable_comp_emb (splitCoords m n).measurableEmbedding).mpr
      (hi.mul_prod hj)
  exact ((splitCoords_mp m n).integral_comp (splitCoords m n).measurableEmbedding F).trans
    (integral_prod_mul f g)

theorem PositiveIn.one (n : ℕ) : PositiveIn n 1 := by
  let p : Presentation n := { Polylog.Cube.presentation 0 n with numerator := 1, denominator := 1 }
  have he : p.integrand = fun _ => 1 := by
    funext x
    simp [Presentation.integrand,p]
  have hd : p.domain = Polylog.Cube.Box n := Polylog.Cube.domain 0 n
  have hp : p.Valid := by
    refine ⟨one_ne_zero,?_⟩
    rw [he,hd]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  have e : p.value = 1 := by
    rw [Presentation.value,he,hd]
    simp [Measure.real,Polylog.Cube.Box,Real.volume_Icc_pi_toReal]
  rw [← e]
  exact PositiveIn.of_presentation hp (fun _ _ => by rw [he];exact zero_le_one)

lemma PositiveIn.power (hx : PositiveIn n x) (k : ℕ) : PositiveIn (k*n) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact PositiveIn.one _
  | succ k ih => rw [Nat.succ_mul,pow_succ]; exact ih.mul hx

lemma positive_product {I : Type} (s : Finset I) (w : I → ℕ) (x : I → ℝ)
    (h : ∀ i ∈ s, PositiveIn (w i) (x i)) :
    PositiveIn (∑ i ∈ s, w i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty];exact PositiveIn.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem wan_of_positive (hx : PositiveIn n x) (hp : x ≠ 0) (hg : Graded n x) :
    Wan x (n+1) := by
  rw [Wan,abs_of_nonneg hx.nonneg]
  refine ⟨hp,Nat.succ_pos _,hx.volume,?_⟩
  rintro (_|d) hd he
  · omega
  exact Nat.succ_le_succ (volume_lower hg hp he)

lemma positive_mzv {s : List ℕ} (hs : Admissible s) : PositiveIn s.sum (mzv s) := by
  have hv : (Multiple.nested s).value = mzv s := by
    rw [Presentation.value,Multiple.domain,Multiple.integrand,Multiple.total_nested hs]
  rw [← hv]
  apply PositiveIn.of_presentation (Multiple.valid hs)
  rw [Multiple.domain,Multiple.integrand]
  intro x hx
  have ha (i : Fin s.length) : 0 ≤ Multiple.block s x i :=
    Finset.prod_nonneg (fun j _ => hx.1 _)
  have hb (i : Fin s.length) : Multiple.block s x i ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hx.1 _) (fun j _ => hx.2 _)
  refine div_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (ha i) _)) ?_
  refine Finset.prod_nonneg fun j _ => sub_nonneg.mpr ?_
  exact Finset.prod_le_one₀ (fun i _ => by split <;> first | exact ha i | exact zero_le_one)
    (fun i _ => by split <;> first | exact hb i | exact le_rfl)

lemma positive_hurwitz {q a : ℕ} [NeZero q] (hk : 2 ≤ k) (ha : 1 ≤ a) :
    PositiveIn k (Hypercube.sumReal k q a) := by
  have hv : (Hypercube.box k q a).value = Hypercube.sumReal k q a := by
    rw [Presentation.value,Hypercube.domain,Hypercube.integrand,Hypercube.total hk ha]
  rw [← hv]
  apply PositiveIn.of_presentation (Hypercube.valid hk ha)
  rw [Hypercube.domain,Hypercube.integrand]
  intro x hx
  have hp : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => hx.1 i
  refine div_nonneg (mul_nonneg (by positivity) (pow_nonneg hp _)) (sub_nonneg.mpr ?_)
  exact pow_le_one₀ hp ((le_abs_self _).trans (Polylog.Cube.prod_bound hx))

end ChowlaMilnor.Fibers
