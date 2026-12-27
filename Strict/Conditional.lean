import Strict.Obstruction
import Witness.Main

/-!
# All-dimensional strict hierarchy, before upstream assembly

The explicit family is realizable in n+1 variables and has no realization
in n variables. In fact the least nonnegative exponent taking the logarithmic
measure into the effective period ring upon multiplication by a power of π
is precisely n.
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

open Real MvPolynomial
variable [FreeLine] (hp : PathConjugates) (deg : DegreeBound) (rd : RingDescription)

include hp deg rd

theorem explicit_outside {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    cost n (measurement (_root_.Witness.P n N)) ∉ periodRing := by
  obtain ⟨_,_,he⟩ := _root_.Witness.explicit n N hN
  intro hx
  apply scaled_nonperiod hp deg rd hn hN
  change cost n ((2:ℝ)^(2*n+1)/π^n * ∑' j:ℕ, (-1:ℝ)^(j*n) *
    ((N:ℝ)⁻¹)^(2*j+1) / (2*(j:ℝ)+1)^(n+1)) ∈ periodRing
  rw [← he]
  let x := measurement (_root_.Witness.P n N)
  let y := measurement (_root_.Witness.Q n N)
  change cost n (2*x-y) ∈ periodRing
  rw [show cost n (2*x-y) = 2 * cost n x - cost n y by unfold cost; push_cast; ring]
  exact periodRing.sub_mem (periodRing.mul_mem (by simp) hx) (Boyd.Low.period_mem hn _)

theorem explicit_separation {n N : ℕ} (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    measurement (_root_.Witness.P n N) ∈ intLogMahlerSet (n+1) \ intLogMahlerSet n :=
  ⟨⟨_,(_root_.Witness.explicit n N hN).1,rfl⟩,
    fun h => explicit_outside hp deg rd hn hN (low hn h)⟩

theorem exact_order (pi_mem : (π:ℂ) ∈ periodRing) {n N : ℕ}
    (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) (j : ℕ) :
    ((π^j * measurement (_root_.Witness.P n N) : ℝ) : ℂ) ∈ periodRing ↔ n ≤ j := by
  let x := measurement (_root_.Witness.P n N)
  have raise_degree {a b : ℕ} (hab : a ≤ b)
      (ha : ((π^a * x:ℝ):ℂ) ∈ periodRing) :
      ((π^b * x:ℝ):ℂ) ∈ periodRing := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le' hab
    rw [hq,pow_add,mul_assoc,Complex.ofReal_mul,Complex.ofReal_pow]
    exact periodRing.mul_mem (pow_mem pi_mem _) ha
  constructor
  · intro hz
    by_contra! h
    exact explicit_outside hp deg rd hn hN (raise_degree (a:=j) (b:=n-1) (by omega) hz)
  · intro h
    exact raise_degree h (Boyd.Low.period_mem (Nat.succ_pos n) (_root_.Witness.P n N))

theorem all_dimensions {n : ℕ} (hn : 1 ≤ n) :
    intLogMahlerSet n ⊂ intLogMahlerSet (n+1) := by
  have h := explicit_separation hp deg rd hn (le_refl (2^(n+1)))
  exact ⟨step _,fun le => h.2 (le h.1)⟩

end Strict.Orbit
