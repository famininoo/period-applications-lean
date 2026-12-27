import Strict.Target
import Strict.Conditional
import Witness.Growth
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Gamma

/-!
# From the two period results to the literal Formal Conjectures target

The period-ring description and free fundamental-group input are proved
by direct application of their source theorems. The last two large inputs
are connected separately in the final assembly.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open MultivariableMahlerMeasure

namespace Strict.Bridge

local instance free : FreeLine := Bipartite.assemblyStepFreeLine

private theorem qe : Geo.SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep

theorem description : KZ.RingDescription := @KZ.assemblyStepRingDescription qe
theorem pi_mem : (Real.pi:ℂ) ∈ periodRing := @KZ.Gamma.assemblyStepPiPeriod qe

theorem same (n : ℕ) :
    Strict.intLogMahlerSet n = MultivariableMahlerMeasure.intLogMahlerSet n := rfl

theorem target_iff :
    StrictHierarchy ↔ ∀ {n : ℕ}, 1 ≤ n →
      Strict.intLogMahlerSet n ⊂ Strict.intLogMahlerSet (n + 1) := Iff.rfl

variable (paths : PathConjugates) (degree : DegreeBound)
include paths degree

theorem target : StrictHierarchy :=
  target_iff.mpr (fun {_} hn => Strict.Orbit.all_dimensions paths degree description hn)

theorem outside {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    Strict.Orbit.measurement (Witness.P n N) ∈
    MultivariableMahlerMeasure.intLogMahlerSet (n+1) \
    MultivariableMahlerMeasure.intLogMahlerSet n :=
  Strict.Orbit.explicit_separation paths degree description hn hN

theorem growth {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    ∃ x ∈ MultivariableMahlerMeasure.intLogMahlerSet (n + 1) \
      MultivariableMahlerMeasure.intLogMahlerSet n, b < x := by
  obtain ⟨N,hN,hb⟩ := Witness.unbounded n b
  exact ⟨_,outside paths degree hn hN,hb⟩

theorem threshold {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) (j : ℕ) :
    ((Real.pi^j * Strict.Orbit.measurement (Witness.P n N) : ℝ) : ℂ) ∈
      periodRing ↔ n ≤ j :=
  Strict.Orbit.exact_order paths degree description pi_mem hn hN j

end Strict.Bridge
