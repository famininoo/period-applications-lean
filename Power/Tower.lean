import Power.IterateThird
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Positive algebraic arguments in all weights beginning at four

The argument at weight three gives transcendence for each point.
After at least one commutator, each degree also detects arbitrary
independent logarithmic coordinates.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
namespace Polylog.Power

open OAI.NumberTheory.Transcendence.KZ

/-- An explicit multiplicative independence condition with arbitrary finite support. -/
def Multiplicative {ι : Type} (x : ι → ℂˣ) : Prop :=
  ∀ (c : ι → ℤ) (s : Finset ι), (∏ i ∈ s, (x i:ℂ)^c i) = 1 → ∀ i ∈ s, c i = 0

theorem log_selector {ι : Type} {x : ι → ℂˣ} (h : Multiplicative x) (i : ι) :
    ∃ f : Direction, f.val (leftLog (x i)) = 1 ∧
      ∀ j, j ≠ i → f.val (leftLog (x j)) = 0 := by
  classical
  have hi : LinearIndependent ℚ (fun o : Option ι => o.elim tatePeriod
      (fun j => leftLog (x j))) := by
    rw [linearIndependent_tatePeriod_iff]
    simp only [leftLog,Complex.exp_log (Units.ne_zero _)]
    exact h
  obtain ⟨f,hf⟩ := Fields.exists_linearMap hi (fun o => if o=some i then (1:ℚ) else 0)
  refine ⟨⟨f,by simpa using hf none⟩,?_,?_⟩
  · simpa using hf (some i)
  · intro j hji
    simpa [hji] using hf (some j)

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp in
theorem positive_trilog {x : ℂˣ} (hx : Positive x) :
    Transcendental (cutoff 2) (series 3 (x:ℂ)) := by
  obtain ⟨B,hb,hne⟩ := choose_third hp hx
  obtain ⟨F,hF⟩ := hb.pure
  have hk : cutoff 2 ≤ B.constField := cutoff_le hb.short (hF.base_le (by decide) hb.tau)
    (fun _ hy n hn => hb.off hy (n+1) (by omega))
  have hai : AlgebraicIndependent (cutoff 2) (fun _ : Unit => pathLi 2 x) := by
    apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
    exact fun i => ⟨B,hk,hne,fun j hji => (hji (Subsingleton.elim _ _)).elim⟩
  rw [series_eq_path hx.point.closed.2 (by decide)]
  exact hai.transcendental ()

include hp hlog in
theorem raised_coordinate {x : ℂˣ} (hx : Positive x) (f : Direction) (m : ℕ) :
    ∃ (G : CDer) (c : ℂˣ → ℂ), cubicField (m+3) ≤ G.constField ∧ c x ≠ 0 ∧
      ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, G (pathLi j y) =
        if j=m+3 then (f.val (leftLog y):ℂ)^(m+1) * c y else 0 := by
  obtain ⟨A,ha⟩ := choose_lower hp hlog f
  obtain ⟨B,hb,hx3⟩ := choose_third hp hx
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*((↑(m+2:ℕ):ℤ)+2)) (raise A B (m+1))
  obtain ⟨G,hG⟩ := choose_part (m+2+2) F
  have formula {y : ℂˣ} (hy : Closed y) (j : ℕ) : G (pathLi j y) =
      if j = m+3 then (f.val (leftLog y):ℂ)^(m+1) * B (pathLi 2 y) else 0 := by
    rw [projection_value (m:=m+2) hF hG j (hy.geometric hp _),
      project_path (m:=m+2) (raise_zero ha.tau hb.tau _) (ha.log_zero hb hy _) hF j
        (hy.geometric hp _)]
    by_cases hj : j=m+3
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact ha.cubic hb hy (m+1)
    · rw [ite_eq_right hj,ite_eq_right hj]
  have hτ : G tatePeriod = 0 := hG.tau (hx.point.closed.geometric hp 1)
  have hshort : shortField HGeometric ≤ G.constField :=
    projection_short hG (hF.short_le (by omega))
  have hfix := project_adjacent hF hG (ha.fix_bracket hb m)
  refine ⟨G,fun y => B (pathLi 2 y),sup_le ?_ hfix,hx3,formula⟩
  apply cutoff_le hshort (hG.base_le (by omega) hτ)
  intro y hy n hn
  rw [formula hy,ite_eq_right (by omega)]

abbrev HighWeight (r : ℕ) := {m : ℕ // r < m+4}

include hp hlog in
theorem positive_tower {ι : Type} {x : ι → ℂˣ}
    (hx : ∀ i, Positive (x i)) (hi : Multiplicative x) (r : ℕ) :
    AlgebraicIndependent (cubicField r)
      (fun z : ι × HighWeight r => series (z.2.val+4) (x z.1:ℂ)) := by
  apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
  intro z
  obtain ⟨f,hf,hj⟩ := log_selector hi z.1
  obtain ⟨G,c,hg,hn,he⟩ := raised_coordinate hp hlog (hx z.1) f z.2.val
  have hle : r ≤ z.2.val+3 := by have := z.2.property; omega
  refine ⟨G,(cubicField_mono hle).trans hg,?_,?_⟩
  · rw [series_eq_path (hx z.1).point.closed.2 (by omega),
      show z.2.val+4-1=z.2.val+3 by omega, he (hx z.1).point.closed,ite_eq_left rfl,hf,
      Rat.cast_one,one_pow,one_mul]
    exact hn
  intro w hw _
  rw [series_eq_path (hx w.1).point.closed.2 (by omega),
    show w.2.val+4-1=w.2.val+3 by omega, he (hx w.1).point.closed]
  split
  · rename_i eq
    have ne : w.1 ≠ z.1 := fun h => hw (Prod.ext h (Subtype.ext (by omega)))
    rw [hj _ ne,Rat.cast_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
  · rfl

end Polylog.Power
