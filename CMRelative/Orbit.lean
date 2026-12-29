import CM.Series
import Strict.Ground
import Strict.Step
import OAI.NumberTheory.Transcendence.MixedTate.ArchVelocity
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Cyclotomic velocities over all lower-dimensional real periods

The two-by-two computation step_formula and shifted are adapted from
OpenAI, MixedTate.Dirichlet.Velocity, openai/math at 0364b3e06d1c,
Apache 2.0. We apply a second projection on the first Hodge index.
For a two-step system its surviving entry agrees with the original shift.
This additional projection kills the entire field of lower-dimensional periods.
-/

noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open ZMod Finset
namespace ChowlaMilnor.Relative

open Matrix
open scoped ComplexConjugate

private lemma step_formula (d : ℕ) (y : ℂ) (D : CDer)
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    ((TMatrix.step d y).toSys.velocityR D) 0 1 =
      2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) := by
  let t := tatePeriod^(d+1)
  have ht : t ≠ 0 := pow_ne_zero _ tatePeriod_ne_zero
  have he : ((TMatrix.step d y).P⁻¹).val = !![t⁻¹,-y*t⁻¹; 0,1] := by
    have hmul : !![t⁻¹,-y*t⁻¹; 0,1] * (TMatrix.step d y).P.val = 1 := by
      change _ * !![t,y; 0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
      ring
    rw [← one_mul ((TMatrix.step d y).P⁻¹).val, ← hmul, mul_assoc, Units.mul_inv, mul_one]
  have hc : conj t = (-1 : ℂ)^(d+1) * t := by
    unfold t; rw [map_pow, conj_tatePeriod, neg_pow]
  have hci : (conj t)⁻¹ = (-1 : ℂ)^(d+1) * t⁻¹ := by
    rw [hc, mul_inv, ← inv_pow, inv_neg, inv_one]
  let w : ℂ := -2 * (d+1 : ℂ)
  have ewt : (TMatrix.step d y).toSys.wtInf id =
      !![w,t⁻¹*w*y; 0,0] := by
    rw [TMatrix.wtInf_eq, he, TMatrix.step_deg,
      show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [w]
    field_simp
  have ew : conj w = w := by simp [w,map_ofNat]
  rw [← RSys.dR_velocity, h, RSys.dR, ewt, TMatrix.toSys_P, he,
    show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
  simp [hci, ew]
  unfold w
  field_simp
  ring


private lemma shifted {x y : ℂ} {d k : ℕ} (hk : 2 ≤ k) {D E : CDer}
    (eq : (TMatrix.step d x).toSys.velocityR E = shiftPart (TMatrix.step d y).deg
      (TMatrix.step d y).deg k ((TMatrix.step d y).toSys.velocityR D))
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    E x = if d+1=k then 2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) else 0 := by
  change (TMatrix.step d x).toSys.P.val.map E 0 1 = _
  rw [← RSys.velocityR_mul_P, eq, Matrix.mul_apply,
    Fin.sum_univ_two, shiftPart_apply, shiftPart_apply]
  rw [sub_self, ite_eq_right (by omega), zero_mul, zero_add, step_formula _ _ _ h,
    show (TMatrix.step d x).toSys.P 1 1 = 1 by rfl, mul_one]
  simp only [TMatrix.step_deg, cons_val_zero, cons_val_one, sub_zero]
  have : ((d : ℤ) + 1 = (k:ℤ)) ↔ d+1=k := by omega
  simp only [this]

section
variable [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    [FrameMixed] [Geo.LogComparison] [CellCapture] (hp : PathConjugates)

include hp in
theorem projected {k : ℕ} (hk : 2 ≤ k) (σ : GalC) :
    ∃ E : CDer, base (k-1) ≤ E.constField ∧
      ∀ (d : ℕ) {ξ η : ℂˣ}, σ ξ = η → ξ.val ∈ qbar → IsOfFinOrder ξ →
        E (pathLi d ξ) = if d+1 = k then 2 * (d+1 : ℂ) *
          (pathLi d η - (-1 : ℂ)^(d+1) * conj (pathLi d η)) else 0 := by
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  obtain ⟨A,_,hA⟩ := velocity_bridge_tate σ (k := (k:ℤ)) (by omega) D
  obtain ⟨E,hE⟩ := choose_part k A
  have hτ : E tatePeriod = 0 := by
    cases k with
    | zero => omega
    | succ k => exact hE.tau (Polylog.standard_geometric hp (ξ:=1) (by simp) (by simp) _)
  refine ⟨E,hE.base_le (by omega) hτ,?_⟩
  intro d ξ η he hq ho
  have hm := Paths.pathLi_match hp he hq ho d
  have hd := (TMatrix.step_deg d (pathLi d ξ)).trans (TMatrix.step_deg d (pathLi d η)).symm
  apply shifted hk _ (hD hm.snd)
  ext i j
  rw [hE.entry hm.fst,hA hd hm,hd,shiftPart_apply]
  split <;> simp_all only

end

variable {q : ℕ} [NeZero q]

def z (j : ZMod q) : ℂˣ :=
  Units.mk0 ((tateChar q (-j)):ℂ) (by exact_mod_cast tateChar_ne_zero (-j))

omit [NeZero q] in
lemma z_mem (j : ZMod q) : (z j : ℂ) ∈ qbar := (tateChar q (-j)).property

lemma z_val (j : ZMod q) : (z j : ℂ) = stdAddChar (-j) := coe_tateChar _

lemma z_order (j : ZMod q) : IsOfFinOrder (z j) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨q,NeZero.pos q,Units.ext ?_⟩
  change (tateChar q (-j):ℂ)^q = 1
  exact_mod_cast tateChar_pow _

lemma path_eq {n : ℕ} (hn : 2≤n) (j : ZMod q) : pathLi (n-1) (z j) = expo n j := by
  have hz : ‖(z j : ℂ)‖ ≤ 1 := by rw [z_val]; simp
  have h := hasSum_pathLi hz (n-1) (by omega)
  simp only [z_val,Nat.sub_add_cancel (show 1≤n by omega)] at h
  exact h.unique (expo_series hn j)

omit [NeZero q] in
lemma z_map {σ : GQ} {τ : GalC} (hτ : ∀ x : qbar, τ x = σ x) (j : ZMod q) :
    τ (z j) = z ((modCyc q σ).val * j) := by
  change τ (tateChar q (-j)) = _
  rw [hτ,gal_tateChar,mul_neg]
  rfl

end ChowlaMilnor.Relative
