import Strict.Levels
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Families of witnesses with multiplicatively independent parameters on each level

All lower-dimensional integrals enter the ground field simultaneously. The
multiplicative independence restriction is imposed separately at each level,
so a parameter may be reused at other levels.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion

open Strict.Orbit (measurement)

lemma FreeCoords.comp {ι ι' : Type} {f : ι → Point}
    (hf : FreeCoords f) (g : ι' → ι) (hg : Function.Injective g) :
    FreeCoords (f ∘ g) := by
  intro i hi
  apply hf (g i)
  apply Submodule.span_mono _ hi
  rintro _ (rfl|⟨j,hj,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨g j,fun h => (show j ≠ i from hj) (hg h),rfl⟩

lemma value_low {k n : ℕ} (p : Point) (h : k < n) : value k p ∈ base n :=
  base_mono h (low_mem (Nat.succ_pos k) (Witness.P k p.val))

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})
include hp hlog

theorem joint {ι : Type} {k : ℕ} (l : ι → ℕ) (f : ι → Point)
    (hpos : ∀ i, 1 ≤ l i) (hk : ∀ i, k ≤ l i)
    (hb : ∀ i, 2^(l i + 1) ≤ (f i).val)
    (hf : ∀ n, FreeCoords (fun i : {i // l i = n} => f i.val)) :
    AlgebraicIndependent (base k) (fun i => value (l i) (f i)) := by
  apply CDer.algebraicIndependent_of_triangular l
  intro i
  obtain ⟨H,F,hF,hτ,hi,hj⟩ := select_component hp hlog (hpos i) (hf (l i)) ⟨i,rfl⟩
  have hle := hF.base_le (lt_add_one (l i)) hτ
  refine ⟨F,(base_mono (hk i)).trans hle,?_,?_⟩
  · exact fun e => hi ((value_zero (hpos i) (f i) (hb i) hle).mp e)
  · intro j hne hjl
    rcases lt_or_eq_of_le hjl with hlt|he
    · exact hle (value_low (f j) hlt)
    · have e : 2^(l i+1) ≤ (f j).val := by rw [← he]; exact hb j
      rw [he]
      exact (value_zero (hpos i) (f j) e hle).mpr
        (hj ⟨j,he⟩ (fun h => hne (congrArg Subtype.val h)))

theorem joint_mul {ι : Type} {k : ℕ} (l : ι → ℕ) (f : ι → Point)
    (hpos : ∀ i, 1 ≤ l i) (hk : ∀ i, k ≤ l i)
    (hb : ∀ i, 2^(l i + 1) ≤ (f i).val)
    (hf : ∀ n, MulIndependent (fun i : {i // l i = n} => f i.val)) :
    AlgebraicIndependent (base k) (fun i => value (l i) (f i)) :=
  joint hp hlog l f hpos hk hb (fun n => (hf n).free)

theorem at_one_level {ι : Type} {n : ℕ} (hn : 1 ≤ n) {f : ι → Point}
    (hb : ∀ i, 2^(n+1) ≤ (f i).val) (hf : FreeCoords f) :
    AlgebraicIndependent (base n) (fun i => value n (f i)) :=
  joint hp hlog (fun _ => n) f (fun _ => hn) (fun _ => le_rfl) hb
     (fun _ => hf.comp Subtype.val Subtype.val_injective)

theorem transcendental {n : ℕ} (hn : 1 ≤ n) (p : Point) (hb : 2^(n+1) ≤ p.val) :
    Transcendental (base n) (value n p) :=
  (at_one_level hp hlog hn (fun _ => hb) (single_free p)).transcendental ()

theorem transcendental_measure {n N : ℕ} (hn : 1 ≤ n) (hb : 2^(n+1) ≤ N) :
    Transcendental (base n) (measurement (Witness.P n N) : ℂ) :=
  transcendental hp hlog hn ⟨N,Witness.N_gt_one hb⟩ hb

theorem separate {n N : ℕ} (hn : 1 ≤ n) (hb : 2^(n+1) ≤ N) :
    measurement (Witness.P n N) ∈ MultivariableMahlerMeasure.intLogMahlerSet (n+1) \
      MultivariableMahlerMeasure.intLogMahlerSet n := by
  refine ⟨⟨_,(Witness.explicit n N hb).1,rfl⟩,?_⟩
  intro h
  have hm : (measurement (Witness.P n N):ℂ) ∈ base n := set_mem hn h
  exact transcendental_measure hp hlog hn hb
    (isAlgebraic_algebraMap (⟨_,hm⟩ : base n))

theorem strict : MultivariableMahlerMeasure.StrictHierarchy := by
  intro n hn
  have h := separate hp hlog hn (le_refl (2^(n+1)))
  exact ⟨Strict.step n,fun hle => h.2 (hle h.1)⟩

end Strict.Motion
