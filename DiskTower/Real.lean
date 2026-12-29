import DiskTower.Family
import Power.IntegralDegree

/-!
# A weight-three motion on both real intervals

For negative arguments the principal logarithm is not real. The
involution from the four-row computation uses the average of the two
logarithms, which is the logarithm of the absolute value.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower
open Cubic

set_option maxHeartbeats 700000 in
lemma swap_two_logs (t l r a b c : ℂ) :
    swap r a b c * block t l a b c = block (-t) (2*r-l) a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,swap,block] <;> ring

lemma formula_real (x : ℂˣ) (D : CDer)
    (hd : (standard x 3).toSys.velocity D = ((standard x 3).toSys.wtInf id).map conj)
    (hv : ∀ j, conj (pathLi j x) = pathLi j x) :
    let r := ((leftLog x).re:ℂ)
    (standard x 3).toSys.velocityR D 3 0 =
      12 * pathLi 2 x - 12 * r * pathLi 1 x + 4 * r ^ 2 * pathLi 0 x := by
  intro r
  have hr : 2*r-leftLog x = conj (leftLog x) := by
    unfold r
    apply Complex.ext <;> simp
    ring
  have hq : (standard x 3).P.val.map conj =
      block (-tatePeriod) (conj (leftLog x)) (pathLi 0 x) (pathLi 1 x) (pathLi 2 x) := by
    rw [standard_block]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,map_ofNat,hv]
  rw [transition _ D hd (standard_deg x 3)
    (swap r (pathLi 0 x) (pathLi 1 x) (pathLi 2 x)),central]
  · rw [hq,standard_block,swap_two_logs,hr]
  · rw [hq,standard_block,swap_two_logs,neg_neg,← hr,sub_sub_cancel]

variable {x : ℂˣ} {t : ℝ}

lemma path_real (he : (x:ℂ) = t) (ht : |t| < 1) (j : ℕ) :
    pathLi j x = Cube.total t (j+1) := by
  have hn : ‖(x:ℂ)‖ < 1 := by simpa [he,Complex.norm_real] using ht
  rw [Cube.total_series ht]
  have hs := Strict.Orbit.open_series hn j
  have eq := (hasSum_nat_add_iff' 1).mpr hs
  simpa [series,he] using eq.tsum_eq.symm

lemma signed_nonzero (ht : |t| < 1) (hn : t ≠ 0) (l : ℝ) (hl : l < 0) :
    12 * Cube.total t 3 - 12 * l * Cube.total t 2 + 4 * l^2 * Cube.total t 1 ≠ 0 := by
  have h (j) : 0 < t * Cube.total t j := lt_of_lt_of_le
    (div_pos (sq_pos_of_ne_zero hn) (by norm_num)) (signed_cube ht j)
  intro e
  have hf : 0 < 12 * (t * Cube.total t 3) + 12 * (-l) * (t * Cube.total t 2)
      + 4 * l^2 * (t * Cube.total t 1) :=
    add_pos_of_pos_of_nonneg
      (add_pos (mul_pos (by norm_num) (h 3))
        (mul_pos (mul_pos (by norm_num) (neg_pos.mpr hl)) (h 2)))
      (mul_nonneg (by positivity) (h 1).le)
  apply hf.ne'
  linear_combination t * e

theorem active_real [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hx : Closed x) (he : (x:ℂ) = t) (ht : |t| < 1) : Active x 1 := by
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  have hv (j) : conj (pathLi j x) = pathLi j x := by rw [path_real he ht,Complex.conj_ofReal]
  have hn : t ≠ 0 := by intro e;exact x.ne_zero (by rw [he,e,Complex.ofReal_zero])
  have hl : (leftLog x).re < 0 := by
    rw [leftLog,Complex.log_re,he,Complex.norm_real,Real.norm_eq_abs]
    exact Real.log_neg (abs_pos.mpr hn) ht
  refine ⟨D,?_⟩
  change (standard x 3).toSys.velocityR D 3 0 ≠ 0
  rw [formula_real x D (hD (hx.geometric hp 3)) hv]
  simp only [path_real he ht]
  exact_mod_cast signed_nonzero ht hn _ hl

end Tower
end Polylog.Power
