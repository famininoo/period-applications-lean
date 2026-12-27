import Witness.Integrate

/-!
# An explicit witness family for the Mahler hierarchy

The identity also holds for n = 0, in which case its right hand side is
twice atanh (1/N). The interface below specializes to positive n.
-/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n : ℕ} {r : ℝ}

theorem explicit (n N : ℕ) (hN : 2^(n+1) ≤ N) :
    P n N ≠ 0 ∧ Q n N ≠ 0 ∧
    2 * logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) -
      logMahlerMeasure ((Q n N).map (Int.castRingHom ℂ)) =
    (2:ℝ)^(2*n+1)/π^n *
      ∑' j : ℕ, (-1:ℝ)^(j*n) * ((N:ℝ)⁻¹)^(2*j+1) / (2*(j:ℝ)+1)^(n+1) :=
  ⟨P_ne (N_gt_one hN) n, Q_ne (N_gt_one hN) n,
    (gap_integral (N_gt_one hN) n).trans (exact_integral hN)⟩

theorem witness (n N : ℕ) (_hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    ∃ P : MvPolynomial (Fin (n+1)) ℤ, ∃ Q : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ Q ≠ 0 ∧
    2 * logMahlerMeasure (P.map (Int.castRingHom ℂ)) -
      logMahlerMeasure (Q.map (Int.castRingHom ℂ)) =
    (2:ℝ)^(2*n+1)/π^n *
      ∑' j : ℕ, (-1:ℝ)^(j*n) * ((N:ℝ)⁻¹)^(2*j+1) / (2*(j:ℝ)+1)^(n+1) :=
  ⟨P n N, Q n N, explicit n N hN⟩

end Witness
