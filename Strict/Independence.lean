import Strict.Slices

/-!
# Algebraic independence across the whole Mahler tower

The level index n starts at one. The witness of level n uses n+1 variables.
For every floor k the witnesses for all n ≥ k are jointly algebraically
independent over the field of periods of dimension at most k, with π adjoined.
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

structure Index (k : ℕ) where
  level : ℕ
  prime : Nat.Primes
  pos : 1 ≤ level
  lower : k ≤ level
  large : 2^(level+1) ≤ prime.val

def family {k : ℕ} (i : Index k) : ℂ := value i.level (ofPrime i.prime)

lemma family_low {k n : ℕ} (i : Index k) (h : i.level < n) :
    family i ∈ base n :=
  base_mono h (low_mem (Nat.succ_pos i.level) (Witness.P i.level i.prime.val))

lemma family_mem {k : ℕ} (i : Index k) :
    measurement (Witness.P i.level i.prime.val) ∈
      MultivariableMahlerMeasure.intLogMahlerSet (i.level+1) :=
  ⟨_,(Witness.explicit i.level i.prime.val i.large).1,rfl⟩

theorem same_index {k : ℕ} {j i : Index k}
    (he : j.level = i.level) (hp : j.prime = i.prime) : j = i := by
  cases i
  cases j
  simp only at he hp
  subst_vars
  rfl

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog in
theorem independent (k : ℕ) : AlgebraicIndependent (base k) (@family k) := by
  apply joint hp hlog Index.level (fun i => ofPrime i.prime)
      Index.pos Index.lower Index.large
  intro n
  apply primes_free.comp (fun i : {i : Index k // i.level = n} => i.val.prime)
  intro i j e
  exact Subtype.ext (same_index (i.property.trans j.property.symm) e)

end Strict.Motion
