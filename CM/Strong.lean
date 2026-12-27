import CM.Critical
import CM.Velocity

/-!
# The strong Chowla–Milnor statement, with simultaneous weights

The only two external inputs to this file are written as explicit
hypotheses. A separate bridge provides them from the period library.
-/

noncomputable section
namespace ChowlaMilnor
open Polynomial ZMod Finset HurwitzZeta
open scoped Real

theorem packet_coefficient_zero
    (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (f : ∀ n, (ZMod (Q n))ˣ → ℚ)
    (h : IsAlgebraic ℚ (∑ n ∈ S, packet n (f n) 1)) :
    ∀ n ∈ S, ∀ a, f n a=0 := by
  let b (n : ℕ) := aeval (stdAddChar (1 : ZMod (Q n))) (packetPoly n (f n))
  have hb : ∀ n, b n ∈ Alg := fun n => algebraic_eval _ _ (root_algebraic _)
  have hsum : (∑ n ∈ S, tate^n * b n) ∈ Alg := by
    have eq : (∑ n ∈ S, tate^n * b n) = (∑ n ∈ S, packet n (f n) 1) +
        (∑ n ∈ S, packet n (f n) 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hen => ?_
      have hp := critical (hs n hen) (f n) 1
      rw [Units.val_one, ← skew hs f family h hen 1] at hp
      exact hp.symm
    rw [eq]
    exact mem_algebraicClosure_iff.mpr (h.add h)
  have hc := coefficient_zero hs hb hπ hsum
  intro n hen
  apply packet_injective (hs n hen)
  intro t
  have ez := critical_zero (hs n hen) (f n) (hc n hen) t
  rw [← skew hs f family h hen t, ← two_mul] at ez
  exact (mul_eq_zero.mp ez).resolve_left (by norm_num)

variable {q : ℕ} [NeZero q]

/-- The actual Hurwitz value at the standard rational representative a/q. -/
def value (n : ℕ) (a : (ZMod q)ˣ) : ℂ :=
  hurwitzZeta ((((a:ZMod q).val : ℝ)/q:ℝ) : UnitAddCircle) n

def linearForm (n : ℕ) (f : (ZMod q)ˣ → ℚ) : ℂ :=
  ∑ a, (f a:ℂ) * value n a

lemma linearForm_eq (n : ℕ) (f : (ZMod q)ˣ → ℚ) :
    linearForm n f = packet n (fun a => (q:ℚ)^n * f a) 1 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.val_one,mul_one,value,residue,toAddCircle_apply]
  push_cast
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

/-- Any nonzero rational linear combination of reduced Hurwitz values is
transcendental, simultaneously for distinct integer weights and with any
choice of positive denominator at each weight. -/
theorem simultaneous
    (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (f : ∀ n, (ZMod (Q n))ˣ → ℚ)
    (hne : ∃ n ∈ S, ∃ a, f n a≠0) :
    Transcendental ℚ (∑ n ∈ S, linearForm n (f n)) := by
  intro h
  simp_rw [linearForm_eq] at h
  obtain ⟨n,hen,a,hne⟩ := hne
  have hc := packet_coefficient_zero hπ family hs (Q:=Q)
    (fun m x => (Q m : ℚ)^m * f m x) h n hen a
  exact mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne (Q n)))) hne hc

theorem transcendental_linearForm
    (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    {n : ℕ} (hn : 2≤n) (f : (ZMod q)ˣ → ℚ) (hne : ∃ a, f a≠0) :
    Transcendental ℚ (linearForm n f) := by
  have h := simultaneous hπ family (S:={n}) (Q:=fun _ => q)
    (by simpa using hn) (fun _ => f) ⟨n,by simp,hne⟩
  rwa [Finset.sum_singleton] at h

/-- Including the constant 1 in the linear independence assertion. -/
theorem constant_plus
    (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    {n : ℕ} (hn : 2≤n) (f : (ZMod q)ˣ → ℚ) (c : ℚ)
    (h : (c:ℂ) + linearForm n f = 0) : c=0 ∧ ∀ a, f a=0 := by
  have hf : ∀ a, f a=0 := by
    intro a
    by_contra e
    apply transcendental_linearForm hπ family hn f ⟨a,e⟩
    rw [eq_neg_of_add_eq_zero_right h]
    exact (isAlgebraic_ratCast _ _).neg
  refine ⟨?_,hf⟩
  simpa [linearForm,hf] using h

theorem strong
    (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    {n : ℕ} (hn : 2≤n) :
    LinearIndependent ℚ (fun i : Option (ZMod q)ˣ =>
      Option.elim i (1 : ℂ) (fun a => value n a)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option] at hg
  have eq : (g none:ℂ) + linearForm n (fun a => g (some a)) = 0 := by
    simpa only [Option.elim_none,Option.elim_some,Rat.smul_def,mul_one,linearForm] using hg
  obtain ⟨hc,hf⟩ := constant_plus hπ family hn _ _ eq
  rintro (_|a)
  · exact hc
  · exact hf a

end ChowlaMilnor
