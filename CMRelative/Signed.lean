import CMRelative.Regular
import CMRelative.Flatten

/-!
# Signed integrals and compact volumes

For every real x the absolute value is representable by an (n+1)-
dimensional compact semialgebraic volume if and only if x is the
integral of an absolutely integrable semialgebraic function of n
variables. The proof uses dyadic averaging in the signed case.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Dimension
open Polylog.Cube (Box)
open MeasureTheory
namespace ChowlaMilnor.Fibers

local instance : SA.QE := SA.QE.assembled
variable {n d : ℕ} {x y : ℝ}

lemma IntegralIn.neg (hx : IntegralIn n x) : IntegralIn n (-x) := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  exact ⟨fun t => -f t,by sadef,hi.neg,integral_neg _⟩

lemma integral_abs_iff : IntegralIn n |x| ↔ IntegralIn n x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact ⟨fun h => by simpa using h.neg,IntegralIn.neg⟩

theorem positive_representation (hx : IntegralIn n x) (hp : 0 < x) :
    ∃ g : Space n → ℝ, SA ∅ g ∧ AlgebraicGraph g ∧ Continuous g ∧
      (∀ t ∈ Box n, 0 < g t) ∧ (∫ t in Box n, g t) = x := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  obtain ⟨g,hg,hc,he,_⟩ := regular hf hi
  obtain ⟨u,hu,hs,hr,hpos⟩ := Average.positive hc hg he hp
  exact ⟨u,hs,equation hs,hu,hpos,hr⟩

theorem signed_iff : IntegralIn n x ↔ CompactVolumeIn (n+1) |x| := by
  rw [← integral_abs_iff]
  constructor
  · intro hx
    rcases (abs_nonneg x).eq_or_lt with h|h
    · rw [← h]
      exact ⟨∅,isCompact_empty,by simp;sadef,by simp⟩
    obtain ⟨g,hg,_,hc,hp,he⟩ := positive_representation hx h
    rw [← he]
    exact compact_subgraph hc hg (fun y hy => (hp y hy).le)
  exact fun h => slice h.volume

lemma IntegralIn.add (hx : IntegralIn n x) (hy : IntegralIn n y) : IntegralIn n (x+y) := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  obtain ⟨g,hg,hj,rfl⟩ := hy
  exact ⟨fun z => f z + g z,by sadef,hi.add hj,integral_add hi hj⟩

lemma IntegralIn.mul (hx : IntegralIn n x) (hy : IntegralIn d y) : IntegralIn (n+d) (x*y) := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  obtain ⟨g,hg,hj,rfl⟩ := hy
  let F (z : Space n × Space d) := f z.1 * g z.2
  refine ⟨F ∘ splitCoords n d,?_,?_,?_⟩
  · change SA ∅ (fun z : Space (n+d) =>
      f (fun i => z (Fin.castAdd d i)) * g (fun j => z (Fin.natAdd n j)))
    sadef
  · exact ((splitCoords_mp n d).integrable_comp_emb (splitCoords n d).measurableEmbedding).mpr
      (hi.mul_prod hj)
  exact ((splitCoords_mp n d).integral_comp (splitCoords n d).measurableEmbedding F).trans
    (integral_prod_mul f g)

lemma IntegralIn.mono (hx : IntegralIn n x) (h : n ≤ d) : IntegralIn d x := by
  have hu := hx.mul (PositiveIn.one (d-n)).integral
  rwa [Nat.add_sub_of_le h,mul_one] at hu

lemma IntegralIn.scale (hx : IntegralIn n x) (ha : IsAlgebraic ℚ y) :
    IntegralIn n (y*x) := by
  obtain ⟨f,hf,hi,rfl⟩ := hx
  have hy : SA ∅ (fun _ : Space n => y) := SA.const (SA.real_alg ha)
  exact ⟨fun z => y*f z,by sadef,hi.const_mul y,integral_const_mul _ _⟩

lemma integral_zero (n : ℕ) : IntegralIn n 0 := by
  simpa using (PositiveIn.one n).integral.scale (isAlgebraic_zero (R:=ℚ) (A:=ℝ))

lemma IntegralIn.sum {I : Type} (s : Finset I) (x : I → ℝ)
    (h : ∀ i ∈ s, IntegralIn n (x i)) : IntegralIn n (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact integral_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Exact representation and optimality via a nonzero homogeneous profile. -/
theorem exact_signed (hx : IntegralIn n x) (hp : x ≠ 0) (hg : Graded n x) :
    CompactVolumeIn (n+1) |x| ∧ Wan x (n+1) := by
  have hc := signed_iff.mp hx
  refine ⟨hc,hp,Nat.succ_pos _,hc.volume,?_⟩
  rintro (_|d) hd hv
  · omega
  have h : IntegralIn d x := integral_abs_iff.mp (slice hv)
  exact Nat.succ_le_succ (semi_lower hg (Complex.ofReal_ne_zero.mpr hp)
    (Submodule.subset_span ⟨x,⟨d,le_rfl,h⟩,rfl⟩))

end ChowlaMilnor.Fibers
