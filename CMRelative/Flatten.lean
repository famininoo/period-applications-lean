import CMRelative.Halve

/-!
# Positive integral implies a positive averaged height

Start from a continuous semialgebraic function on a cube. Each coordinate
averaging doubles the admissible distance in that coordinate for a fixed
oscillation bound. A finite number of rounds gives oscillation smaller
than a prescribed positive integral. No value of the integral occurs
as a parameter of the constructed height.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open Polylog.Cube (Box)
open MeasureTheory
namespace ChowlaMilnor.Average

variable {n : ℕ} {f : Space n → ℝ} {ε v : ℝ} {D : Fin n → ℝ}

def Modulus (f : Space n → ℝ) (ε : ℝ) (D : Fin n → ℝ) : Prop :=
  ∀ x ∈ Box n, ∀ y ∈ Box n, (∀ i, |x i - y i| < D i) → f x ≤ f y + ε

def Filtered (f : Space n → ℝ) (v ε : ℝ) (D : Fin n → ℝ) : Prop :=
  Continuous f ∧ SA ∅ f ∧ (∫ z in Box n, f z) = v ∧ Modulus f ε D

def widen (i : Fin n) (r : ℕ) (D : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j=i then 2^r * D j else D j

lemma smaller (i : Fin n) (a : ℝ) (x y : Space n)
    (h : ∀ j, |x j - y j| < widen i 1 D j) (j : Fin n) :
    |branch i a x j - branch i a y j| < D j := by
  specialize h j
  by_cases he : j = i
  · simp only [widen,he,ite_true,pow_one] at h
    simp only [branch,he,ite_true,add_sub_add_right_eq_sub,← sub_div,abs_div,
      abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith
  simpa only [branch,widen,ite_eq_right he] using h

lemma Filtered.double (h : Filtered f v ε D) (i : Fin n) :
    Filtered (average i f) v ε (widen i 1 D) := by
  refine ⟨continuous i h.1,semialgebraic i h.2.1,(unchanged h.1 i).trans h.2.2.1,?_⟩
  intro x hx y hy hd
  have e0 := h.2.2.2 _ (branch_mem i le_rfl (by norm_num) hx)
    _ (branch_mem i le_rfl (by norm_num) hy) (smaller i 0 x y hd)
  have e1 := h.2.2.2 _ (branch_mem i (by norm_num) le_rfl hx)
    _ (branch_mem i (by norm_num) le_rfl hy) (smaller i (1/2) x y hd)
  unfold average
  linarith

lemma Filtered.single (h : Filtered f v ε D) (i : Fin n) (r : ℕ) :
    ∃ g, Filtered g v ε (widen i r D) := by
  induction r with
  | zero =>
    rw [show widen i 0 D = D by funext j;simp [widen]]
    exact ⟨f,h⟩
  | succ r ih =>
    obtain ⟨g,hg⟩ := ih
    have he : widen i 1 (widen i r D) = widen i (r+1) D := by
      funext j
      by_cases h : j=i <;> simp [widen,h,pow_succ',mul_assoc]
    exact ⟨average i g,he ▸ hg.double i⟩

lemma Filtered.every (h : Filtered f v ε D) (s : Finset (Fin n)) (r : ℕ) :
    ∃ g, Filtered g v ε (fun j => if j∈s then 2^r*D j else D j) := by
  induction s using Finset.induction with
  | empty => exact ⟨f,by simpa using h⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨u,hu⟩ := hg.single i r
    have he : widen i r (fun j => if j∈s then 2^r*D j else D j) =
        (fun j => if j∈insert i s then 2^r*D j else D j) := by
      funext j
      by_cases h : j=i <;> simp [widen,h,hi]
    exact ⟨u,he ▸ hu⟩

theorem shrink (hf : Continuous f) (hs : SA ∅ f) (he : (∫ z in Box n, f z) = v)
    (hε : 0 < ε) : ∃ g : Space n → ℝ,
      Continuous g ∧ SA ∅ g ∧ (∫ z in Box n, g z) = v ∧
      ∀ x ∈ Box n, ∀ y ∈ Box n, g x ≤ g y + ε := by
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Box n)).uniformContinuousOn_of_continuous hf.continuousOn)
    ε hε
  have h : Filtered f v ε (fun _ => δ) := by
    refine ⟨hf,hs,he,?_⟩
    intro x hx y hy hd
    have e := hm x hx y hy ((dist_pi_lt_iff hδ).mpr (fun i => by rw [Real.dist_eq];exact hd i))
    rw [Real.dist_eq] at e
    linarith [(abs_lt.mp e).2]
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  obtain ⟨g,hc,hg,he',hd⟩ := h.every Finset.univ r
  refine ⟨g,hc,hg,he',?_⟩
  intro x hx y hy
  apply hd x hx y hy
  intro i
  simp only [Finset.mem_univ,ite_true]
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hδ).mp hr)
  have hx0 : 0 ≤ x i := hx.1 i
  have hx1 : x i ≤ 1 := hx.2 i
  have hy0 : 0 ≤ y i := hy.1 i
  have hy1 : y i ≤ 1 := hy.2 i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem positive (hf : Continuous f) (hs : SA ∅ f) (he : (∫ z in Box n, f z) = v)
    (hv : 0 < v) : ∃ g : Space n → ℝ,
      Continuous g ∧ SA ∅ g ∧ (∫ z in Box n, g z) = v ∧ ∀ y ∈ Box n, 0 < g y := by
  obtain ⟨g,hc,hg,he',hd⟩ := shrink hf hs he (half_pos hv)
  refine ⟨g,hc,hg,he',?_⟩
  intro y hy
  have h : (∫ x in Box n, g x) ≤ ∫ _x in Box n, g y + v/2 :=
    setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
      (continuousOn_const.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun x hx => hd x hx y hy)
  rw [he',show (∫ _x in Box n, g y + v/2) = g y + v/2 by
    simp [Box,Measure.real,Real.volume_Icc_pi_toReal]] at h
  linarith

end ChowlaMilnor.Average
