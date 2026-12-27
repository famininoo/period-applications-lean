import Strict.Jump
import Strict.Hierarchy
import Low.Period

/-!
# The separation of the two value sets from the explicit series identity

Only the precise upstream period theorems and the stated witness identity
enter the final transfer. The lower-dimensional estimate is unconditional
and uses the exact normalized integral of Formal Conjectures.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Orbit

open Real
open MvPolynomial
open Complex (I)

lemma scaled_nonperiod [FreeLine] (hp : PathConjugates)
    (deg : DegreeBound) (rd : RingDescription)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    let z := series n n (N:ℝ)⁻¹
    ((π^(n-1) * ((2:ℝ)^(2*n+1) / π^n * z) : ℝ) : ℂ) ∉ periodRing := by
  have hb : 1 < N := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)) hN
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hb
  have h0 : 0 < (N:ℝ)⁻¹ := by positivity
  have h1 : (N:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN'
  have halg : (((N:ℝ)⁻¹:ℝ):ℂ) ∈ qbar := by push_cast; exact qbar.inv_mem (qbar.natCast_mem _)
  have h := odd_not_period hp deg rd n h0 h1 halg
  intro z hx
  apply h
  let A : ℂ := I^n / ((2:ℂ)^(2*n+1) * I)
  have ha : A ∈ qbar :=
    qbar.div_mem (pow_mem (show I ∈ qbar from Complex.isIntegral_I ℚ) n)
      (qbar.mul_mem (pow_mem (by simp : (2:ℂ) ∈ qbar) (2*n+1)) (Complex.isIntegral_I ℚ))
  have ha' : A ∈ periodRing := periodRing.algebraMap_mem ⟨A,ha⟩
  have e : 2 * I^n * (z:ℂ) / tatePeriod =
      A * ((π^(n-1) * ((2:ℝ)^(2*n+1) / π^n * z) : ℝ) : ℂ) := by
    unfold A tatePeriod
    push_cast
    have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have ei : I ≠ 0 := Complex.I_ne_zero
    have ep : (π:ℂ)^n = (π:ℂ)^(n-1)*π := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [ep]
    field_simp
  exact e.symm ▸ periodRing.mul_mem ha' hx

def cost (n : ℕ) (x : ℝ) : ℂ := ((π^(n-1)*x : ℝ) : ℂ)

lemma low {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : x ∈ intLogMahlerSet n) :
    cost n x ∈ periodRing := by
  obtain ⟨P,_,rfl⟩ := h
  exact Boyd.Low.period_mem hn P

def measurement {d : ℕ} (P : MvPolynomial (Fin d) ℤ) : ℝ :=
  logMahlerMeasure (P.map (Int.castRingHom ℂ))

def Witness (n N : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin (n+1)) ℤ, ∃ Q : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ Q ≠ 0 ∧ 2 * measurement P - measurement Q =
      (2:ℝ)^(2*n+1)/π^n * series n n (N:ℝ)⁻¹

theorem new_value [FreeLine] (hp : PathConjugates) (deg : DegreeBound) (rd : RingDescription)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) (witness : Witness n N) :
    ∃ x ∈ intLogMahlerSet (n+1), cost n x ∉ periodRing := by
  obtain ⟨P,Q,hP,_,h⟩ := witness
  refine ⟨measurement P,⟨P,hP,rfl⟩,fun hx => ?_⟩
  apply scaled_nonperiod hp deg rd hn hN
  change cost n ((2:ℝ)^(2*n+1)/π^n * series n n (N:ℝ)⁻¹) ∈ periodRing
  rw [← h, show cost n (2 * measurement P - measurement Q) =
      2 * cost n (measurement P) - cost n (measurement Q) by unfold cost; push_cast; ring]
  exact periodRing.sub_mem (periodRing.mul_mem (by simp) hx) (Boyd.Low.period_mem hn Q)

theorem strict [FreeLine] (hp : PathConjugates) (deg : DegreeBound) (rd : RingDescription)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) (witness : Witness n N) :
    intLogMahlerSet n ⊂ intLogMahlerSet (n+1) := by
  obtain ⟨x,hx,hnx⟩ := new_value hp deg rd hn hN witness
  exact ⟨step n,fun h => hnx (low hn (h hx))⟩

end Strict.Orbit
