import Power.Base
import Dilog.Motion
import Dilog.Roots

/-!
# Vanishing of the logarithmic determinant forces an integral power relation
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Filter Topology
open scoped ComplexConjugate

namespace Polylog.Dilog

open Polylog.Power

private theorem dual_nonzero {z : ℂ} (hn : z.re ≠ 0) :
    ∃ f : Direction, f.val z ≠ 0 := by
  have h : z ∉ Submodule.span ℚ {tatePeriod} := by
    intro hz
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact hn (by simp [tatePeriod,Rat.smul_def])
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hs : f tatePeriod ∈ Submodule.map f (Submodule.span ℚ {tatePeriod}) :=
    ⟨tatePeriod,Submodule.subset_span (by simp),rfl⟩
  rw [he,Submodule.mem_bot] at hs
  exact ⟨⟨f,hs⟩,hf⟩

theorem log_proportional {x : ℂˣ} (h : symbol x = 0)
    (hl : (leftLog x).re ≠ 0) :
    ∃ q : ℚ, -(rightLog x).re = (q:ℝ) * (leftLog x).re := by
  obtain ⟨f,hf⟩ := dual_nonzero hl
  let q : ℚ := -f.val (rightLog x) / f.val (leftLog x)
  have hz (g : Direction) : g.val (-rightLog x - q • leftLog x) = 0 := by
    have he : f.val (leftLog x) * g.val (rightLog x) -
        g.val (leftLog x) * f.val (rightLog x) = 0 := congrFun h (f,g)
    rw [map_sub,map_neg,map_smul,smul_eq_mul]
    unfold q
    field_simp
    linear_combination -he
  refine ⟨q,sub_eq_zero.mp ?_⟩
  have hr : (-rightLog x - q • leftLog x).re = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := dual_nonzero hn
    exact hg (hz g)
  simpa only [Complex.sub_re, Complex.neg_re, Rat.smul_def, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im,zero_mul, sub_zero] using hr

theorem integral_relation {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    {q : ℚ} (h : Real.log (1-t) = (q:ℝ) * Real.log t) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ t^a = (1-t)^b := by
  have ht := Real.log_neg h0 h1
  have hs := Real.log_neg (by linarith : 0<1-t) (by linarith)
  have hq : (0:ℝ) < q := by
    by_contra! hq
    exact hs.not_ge (by rw [h];exact mul_nonneg_of_nonpos_of_nonpos hq ht.le)
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq)
  refine ⟨q.num.toNat,q.den,by omega,q.den_pos,?_⟩
  have he : (q.den:ℝ) * q = ((q.num.toNat:ℕ):ℝ) := by
    have h' : (q.den:ℝ) * q = (q.num:ℝ) := by exact_mod_cast q.den_mul_eq_num
    rw [h']
    exact_mod_cast (Int.toNat_of_nonneg hn.le).symm
  have hl : Real.log (t^q.num.toNat) = Real.log ((1-t)^q.den) := by
    rw [Real.log_pow,Real.log_pow,h,← mul_assoc,he]
  exact Real.log_injOn_pos (pow_pos h0 q.num.toNat) (pow_pos (by linarith : 0<1-t) q.den) hl

theorem relation_of_symbol {t : ℝ} (h0 : 0<t) (h1 : t<1)
    {x : ℂˣ} (he : (x:ℂ) = t) (h : symbol x = 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ t^a = (1-t)^b := by
  have hl : (leftLog x).re = Real.log t := by rw [leftLog,he,Complex.log_ofReal_re]
  have hr : -(rightLog x).re = Real.log (1-t) := by
    rw [rightLog,Complex.neg_re,neg_neg,he,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.log_ofReal_re]
  obtain ⟨q,hq⟩ := log_proportional h (by rw [hl];exact (Real.log_neg h0 h1).ne)
  rw [hl,hr] at hq
  exact integral_relation h0 h1 hq

def Special (t : ℝ) : Prop := t = 1/2 ∨ t^2+t = 1 ∨ (1-t)^2+(1-t) = 1

theorem special_of_real_relation {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hr : RealOrbit (t:ℂ)) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : t^a = (1-t)^b) :
    Special t := by
  rcases lt_trichotomy b a with h|h|h
  · exact Or.inr (Or.inl (real_power_golden hb h h0 h1 he hr))
  · subst b
    have hh := (pow_left_strictMonoOn₀ ha.ne').injOn h0.le (sub_nonneg.mpr h1.le) he
    exact Or.inl (by linarith)
  · have hu : RealOrbit ((1-t:ℝ):ℂ) := by
      intro σ
      rw [Complex.ofReal_sub,Complex.ofReal_one,map_sub,map_one,Complex.sub_im,hr,
        Complex.one_im,sub_zero]
    exact Or.inr (Or.inr (real_power_golden ha h (by linarith) (by linarith)
      (by rwa [sub_sub_cancel,eq_comm]) hu))

end Polylog.Dilog
