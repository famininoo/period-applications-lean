import CMRelative.Small
import CMRelative.Compact

/-!
# A single continuous semialgebraic roof in the same volume dimension

Apply OpenAI's rectilinearization to the vertical length, with its
nonnegative Jacobian factors. The sum of the resulting continuous
heights extends from the open cube to its closure.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Rect
open Polylog.Cube (Box)
open MeasureTheory Set
namespace ChowlaMilnor.Fibers

local instance : SA.QE := SA.QE.assembled
variable {n : ℕ} {x : ℝ}

def clip (z : Space n) : Space n := fun i => max 0 (min 1 (z i))

lemma clip_tile (z : Space n) : clip z ∈ tile := by
  rw [mem_tile]
  intro i
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma clip_eq (z : Space n) (hz : z ∈ tile) : clip z = z := by
  funext i
  have h := mem_tile.mp hz i
  exact (congrArg (max 0) (min_eq_right h.2)).trans (max_eq_right h.1)

lemma continuous_clip : Continuous (@clip n) := by
  unfold clip
  fun_prop

lemma tile_eq : @tile n = Box n := Set.pi_univ_Icc _ _

lemma box_ae : @box n =ᵐ[volume] Box n := by
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

def smoothSum {k : ℕ} (l : Fin k → Leaf n) (z : Space n) : ℝ :=
  ∑ i, (l i).val z

theorem regular {f : Space n → ℝ} (hf : SA ∅ f) (hi : Integrable f) :
    ∃ g : Space n → ℝ, SA ∅ g ∧ Continuous g ∧
      (∫ t in Box n, g t) = (∫ t, f t) ∧ ((∀ y, 0 ≤ f y) → ∀ t, 0 ≤ g t) := by
  rcases certificates hf with ⟨k,t,l,ht,hl,h⟩|⟨u,_,hu⟩
  · let F := smoothSum l
    have hF : ContinuousOn F tile :=
      continuousOn_finsetSum _ fun i _ => Leaf.cont (h.1 i).2.1
    refine ⟨F ∘ clip,?_,hF.comp_continuous continuous_clip clip_tile,?_,?_⟩
    · unfold F smoothSum Leaf.val clip
      sadef
    · rw [← Measure.restrict_congr_set box_ae,(h.sound ht).2]
      have he : Set.EqOn (F ∘ clip) F box := fun z hz => by
        rw [Function.comp_apply,clip_eq z (box_tile hz)]
      rw [setIntegral_congr_fun measurable_box he]
      exact integral_finsetSum _ (fun i _ => Leaf.integrable (h.1 i).2.1)
    · intro hp z
      refine from_box (p:=fun z : ℝ => 0 ≤ z) hF isClosed_Ici ?_ _ (clip_tile z)
      intro y hy
      refine Finset.sum_nonneg fun i _ => ?_
      rw [← (h.1 i).2.2 hy]
      exact mul_nonneg (abs_nonneg _) (hp _)
  exact False.elim (hu.not_integrable hi)

def Roof (n : ℕ) (x : ℝ) : Prop :=
  ∃ g : Space n → ℝ, SA ∅ g ∧ AlgebraicGraph g ∧ Continuous g ∧
    (∀ t, 0 ≤ g t) ∧ (∫ t in Box n, g t) = x

lemma positive_roof (hx : PositiveIn n x) : Roof n x := by
  obtain ⟨f,hf,hi,hp,rfl⟩ := hx
  obtain ⟨g,hg,hc,he,hn⟩ := regular hf hi
  exact ⟨g,hg,equation hg,hc,hn hp,he⟩

lemma Roof.compact (h : Roof n x) : CompactVolumeIn (n+1) x := by
  obtain ⟨g,hg,_,hc,hp,rfl⟩ := h
  exact compact_subgraph hc hg (fun t _ => hp t)

theorem volume_iff_roof : VolumeIn (n+1) x ↔ Roof n x :=
  ⟨fun h => positive_roof (volume_iff_positive.mp h),fun h => h.compact.volume⟩

theorem compact_iff : CompactVolumeIn (n+1) x ↔ VolumeIn (n+1) x :=
  ⟨CompactVolumeIn.volume,fun h => (volume_iff_roof.mp h).compact⟩

/-- A real number has degree two precisely when it is transcendental
and its absolute value is the integral of a single continuous
nonnegative semialgebraic algebraic function on the unit interval. -/
theorem wan_two_roof : Wan x 2 ↔ Transcendental ℚ x ∧ Roof 1 |x| := by
  constructor
  · intro h
    exact ⟨(wan_two_iff.mp h).1,volume_iff_roof.mp h.2.2.1⟩
  rintro ⟨ht,hr⟩
  have h : VolumeIn 2 |x| := hr.compact.volume
  refine ⟨ht.ne_zero,by decide,h,?_⟩
  intro d hd hh
  by_contra! e
  have : d=1 := by omega
  subst d
  exact ht (degree_one_iff.mp hh)

end ChowlaMilnor.Fibers
