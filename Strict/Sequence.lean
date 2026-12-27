import Strict.Independence

/-! # A strictly increasing unbounded independent sequence in every gap. -/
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
open Filter

def nextPrime (r : ℕ) : Nat.Primes :=
  ⟨(Nat.exists_infinite_primes r).choose,(Nat.exists_infinite_primes r).choose_spec.2⟩

theorem nextPrime_ge (r : ℕ) : r ≤ (nextPrime r).val :=
  (Nat.exists_infinite_primes r).choose_spec.1

def primeSeq (n : ℕ) : ℕ → Nat.Primes
  | 0 => nextPrime (max 5 (2^(n+1)))
  | j+1 => nextPrime ((primeSeq n j).val + 1)

theorem primeSeq_mono (n : ℕ) : StrictMono fun j => (primeSeq n j).val :=
  strictMono_nat_of_lt_succ (fun j => nextPrime_ge ((primeSeq n j).val + 1))

theorem primeSeq_ge (n j : ℕ) :
    5 ≤ (primeSeq n j).val ∧ 2^(n+1) ≤ (primeSeq n j).val :=
  max_le_iff.mp ((nextPrime_ge (max 5 (2^(n+1)))).trans
     ((primeSeq_mono n).monotone (Nat.zero_le j)))

def seq (n j : ℕ) : ℝ := measurement (Witness.P n (primeSeq n j).val)

theorem increasing (n : ℕ) : StrictMono (seq n) :=
  fun i _ hij => Witness.strict n (primeSeq n i).property.one_lt (primeSeq_mono n hij)

theorem unbounded (n : ℕ) : Tendsto (seq n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN,hb⟩ := Witness.unbounded n b
  filter_upwards [eventually_ge_atTop (N+1)] with j hj
  have hgt : N < (primeSeq n j).val := hj.trans ((primeSeq_mono n).id_le j)
  exact (hb.trans (Witness.strict n (Witness.N_gt_one hN) hgt)).le

def atLevel {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : Index n :=
  ⟨n,primeSeq n j,hn,le_rfl,(primeSeq_ge n j).2⟩

lemma atLevel_inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (atLevel hn) :=
  fun _ _ h => (primeSeq_mono n).injective (congrArg (fun i => i.prime.val) h)

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp hlog in
theorem gap_sequence {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ Tendsto x atTop atTop ∧
      (∀ j, x j ∈ MultivariableMahlerMeasure.intLogMahlerSet (n+1) \
        MultivariableMahlerMeasure.intLogMahlerSet n) ∧
      AlgebraicIndependent (base n) (fun j => (x j : ℂ)) :=
  ⟨seq n,increasing n,unbounded n,
    fun j => separate hp hlog hn (primeSeq_ge n j).2,
    (independent hp hlog n).comp (atLevel hn) (atLevel_inj hn)⟩

end Strict.Motion
