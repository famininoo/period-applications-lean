import CMRelative.Signed
import CMRelative.Units

/-!
# Semialgebraic integration gives the shifted volume filtration

For complex numbers use the larger volume requirement of the real and
imaginary coordinates. This filtration is a vector space over the algebraic
numbers and multiplication of two levels saves one ambient coordinate.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open ChowlaMilnor.Dimension
namespace ChowlaMilnor.Fibers

local instance : SA.QE := SA.QE.assembled

def ComplexVolumeIn (m : ℕ) (z : ℂ) : Prop :=
  VolumeIn m |z.re| ∧ VolumeIn m |z.im|

def ComplexWan (z : ℂ) (m : ℕ) : Prop :=
  z ≠ 0 ∧ 1 ≤ m ∧ ComplexVolumeIn m z ∧ ∀ p, 1 ≤ p → ComplexVolumeIn p z → m ≤ p

variable {m n : ℕ} {x : ℝ} {z w : ℂ}

lemma integral_iff_volume : IntegralIn n x ↔ VolumeIn (n+1) |x| :=
  signed_iff.trans compact_iff

lemma integral_semi (h : IntegralIn n x) : (x:ℂ) ∈ semiSpan n :=
  Submodule.subset_span ⟨x,⟨n,le_rfl,h⟩,rfl⟩

lemma parts (h : z ∈ semiSpan n) : IntegralIn n z.re ∧ IntegralIn n z.im := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,⟨d,hd,h⟩,rfl⟩ := hz
    exact ⟨h.mono hd,by rw [Complex.ofReal_im];exact integral_zero _⟩
  | zero => exact ⟨by rw [Complex.zero_re];exact integral_zero _,
      by rw [Complex.zero_im];exact integral_zero _⟩
  | add a b _ _ ha hb =>
    rw [Complex.add_re,Complex.add_im]
    exact ⟨ha.1.add hb.1,ha.2.add hb.2⟩
  | smul c z _ h =>
    have hc := SA.const_complex_empty_iff.mpr (mem_algebraicClosure_iff.mp c.property)
    have hr := SA.const_real_empty_iff.mp hc.re
    have hi := SA.const_real_empty_iff.mp hc.im
    change IntegralIn n ((c:ℂ)*z).re ∧ IntegralIn n ((c:ℂ)*z).im
    rw [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    exact ⟨(h.1.scale hr).add (h.2.scale hi).neg,(h.2.scale hr).add (h.1.scale hi)⟩

theorem parts_iff : z ∈ semiSpan n ↔ IntegralIn n z.re ∧ IntegralIn n z.im := by
  refine ⟨parts,fun h => ?_⟩
  have ha := (semiSpan n).smul_mem (⟨Complex.I,Complex.isIntegral_I ℚ⟩:qbar)
    (integral_semi h.2)
  change Complex.I * (z.im:ℂ) ∈ semiSpan n at ha
  rw [mul_comm] at ha
  simpa using add_mem (integral_semi h.1) ha

theorem volume_filtration : ComplexVolumeIn (n+1) z ↔ z ∈ semiSpan n := by
  rw [parts_iff,ComplexVolumeIn,integral_iff_volume,integral_iff_volume]

theorem compact_filtration :
    z ∈ semiSpan n ↔ CompactVolumeIn (n+1) |z.re| ∧ CompactVolumeIn (n+1) |z.im| := by
  rw [parts_iff,signed_iff,signed_iff]

theorem semi_mono (h : z ∈ semiSpan n) (le : n ≤ m) : z ∈ semiSpan m :=
  parts_iff.mpr ⟨(parts h).1.mono le,(parts h).2.mono le⟩

theorem semi_mul (hz : z ∈ semiSpan n) (hw : w ∈ semiSpan m) : z*w ∈ semiSpan (n+m) := by
  obtain ⟨hr,hi⟩ := parts hz
  obtain ⟨gr,gi⟩ := parts hw
  rw [parts_iff, Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  exact ⟨(hr.mul gr).add (hi.mul gi).neg,(hr.mul gi).add (hi.mul gr)⟩

/-- Product volume degree is at most the sum of the degrees minus one. -/
theorem volume_product (hz : ComplexVolumeIn (n+1) z) (hw : ComplexVolumeIn (m+1) w) :
    ComplexVolumeIn (n+m+1) (z*w) :=
  volume_filtration.mpr (semi_mul (volume_filtration.mp hz) (volume_filtration.mp hw))

theorem volume_sum (hz : ComplexVolumeIn (n+1) z) (hw : ComplexVolumeIn (m+1) w) :
    ComplexVolumeIn (max n m+1) (z+w) :=
  volume_filtration.mpr (add_mem (semi_mono (volume_filtration.mp hz) (le_max_left _ _))
    (semi_mono (volume_filtration.mp hw) (le_max_right _ _)))

theorem complex_exact (h : z ∈ semiSpan n) (hne : z ≠ 0) (hg : Graded n z) :
    ComplexWan z (n+1) := by
  refine ⟨hne,Nat.succ_pos _,volume_filtration.mpr h,?_⟩
  rintro (_|d) hd hv
  · omega
  exact Nat.succ_le_succ (semi_lower hg hne (volume_filtration.mp hv))

theorem complex_wan_one : ComplexWan z 1 ↔ z ≠ 0 ∧ IsAlgebraic ℚ z :=
  ⟨fun h => ⟨h.1,(at_most_one_iff _).mp h.2.2.1⟩,
    fun h => ⟨h.1,le_rfl,(at_most_one_iff _).mpr h.2,fun _ h _ => h⟩⟩

theorem complex_wan_two :
    ComplexWan z 2 ↔ Transcendental ℚ z ∧ Roof 1 |z.re| ∧ Roof 1 |z.im| := by
  constructor
  · intro h
    exact ⟨fun e => (by decide : ¬2 ≤ (1:ℕ))
      (h.2.2.2 1 le_rfl ((at_most_one_iff _).mpr e)),volume_iff_roof.mp h.2.2.1.1,
      volume_iff_roof.mp h.2.2.1.2⟩
  rintro ⟨ht,hr,hi⟩
  refine ⟨ht.ne_zero,by decide,⟨hr.compact.volume,hi.compact.volume⟩,?_⟩
  intro d hd hh
  by_contra! he
  have : d=1 := by omega
  subst d
  exact ht ((at_most_one_iff _).mp hh)

end ChowlaMilnor.Fibers
