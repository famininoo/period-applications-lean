import Poly.Quotient
import Poly.PrimeDerivCore
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Rational directions and the alternating logarithmic symbol
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
namespace Polylog.Power

abbrev Direction := {f : ℂ →ₗ[ℚ] ℚ // f tatePeriod = 0}

/-- A nonzero algebraic point on the closed disk, away from the logarithmic pole. -/
def Disk (x : ℂˣ) : Prop := (x:ℂ) ∈ qbar ∧ ‖(x:ℂ)‖ ≤ 1 ∧ (x:ℂ) ≠ 1

def Closed (x : ℂˣ) : Prop := (x:ℂ) ∈ qbar ∧ ‖(x:ℂ)‖ ≤ 1

theorem Disk.closed {x : ℂˣ} (h : Disk x) : Closed x := ⟨h.1,h.2.1⟩

theorem Closed.geometric [FreeLine] (hp : PathConjugates) {x : ℂˣ} (h : Closed x) (j : ℕ) :
    HGeometric (standard x j).toSys := standard_geometric hp h.1 h.2 j

def leftLog (x : ℂˣ) := Complex.log (x:ℂ)
def rightLog (x : ℂˣ) := -Complex.log (1-(x:ℂ))

def symbol (x : ℂˣ) (u : Direction × Direction) : ℚ :=
  u.1.val (leftLog x) * u.2.val (rightLog x) -
    u.2.val (leftLog x) * u.1.val (rightLog x)

theorem Closed.log_mem {x : ℂˣ} (h : Closed x) : leftLog x ∈ logSpace := by
  rw [mem_logSpace,leftLog,Complex.exp_log x.ne_zero]
  exact h.1

theorem Disk.log_mem {x : ℂˣ} (h : Disk x) : rightLog x ∈ logSpace := by
  have he : 1 - (x:ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h.2.2)
  rw [mem_logSpace,rightLog,Complex.exp_neg,Complex.exp_log he]
  exact qbar.inv_mem (qbar.sub_mem qbar.one_mem h.1)

theorem independent_cast {ι J : Type} (v : ι → J → ℚ)
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i j => (v i j:ℂ)) := by
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  apply hf
  refine linearIndependent_iff'.mp hv s (fun k => f (c k)) ?_ i hi
  funext j
  have hj := congrFun h j
  simp only [Finset.sum_apply, Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hj
  have e := congrArg f hj
  rw [map_sum,map_zero] at e
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) e
  rw [mul_comm (c k), ← Rat.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

variable {ι : Type} {x : ι → ℂˣ}

theorem exists_direction (h : LinearIndependent ℚ (fun i => symbol (x i))) (i : ι) :
    ∃ f : Direction, f.val (leftLog (x i)) ≠ 0 := by
  by_contra! hn
  apply h.ne_zero i
  funext u
  simp [symbol,hn]

theorem direction_derivative (hlog : Exponential.LogAI.{0}) (f : Direction) :
    ∃ D : CDer, D tatePeriod = 0 ∧ ∀ z : ℂ, z ∈ logSpace → D z = (f.val z:ℂ) := by
  obtain ⟨D,hD⟩ := derivation_of_log_functional hlog f.val
  exact ⟨D,by rw [hD tatePeriod two_pi_I_mem_logSpace,f.property,Rat.cast_zero],hD⟩

end Polylog.Power
