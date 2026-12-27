import Strict.Bridge
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeProof
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity

/-!
# Extraction along one Hodge cocharacter

Adapted from OpenAI, Groups.Velocity.Weight, MixedTate.TMatrix.Velocity and
MumfordTate.KZ.DegreeProof at openai/math 0364b3e06d1c (Apache 2.0).
Here the bound uses the first Hodge index alone. Extracting shift d kills
all periods given by a rational integral in strictly fewer than d variables.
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

def first (t : HT) : HT := (t.1, 1)

def Part (d : ℕ) (D E : CDer) : Prop :=
  ∀ {m : Type} [DecidableEq m] [Fintype m] {X : HSys m},
    HGeometric X → X.VelocityPart first (-(d:ℤ)) D E

lemma choose_part [GeometricGeneric] (d : ℕ) (D : CDer) : ∃ E, Part d D E :=
  geometric_generic.toIsGeneric.velocity_part first (-(d:ℤ)) D

variable {m : Type} [DecidableEq m] [Fintype m]
    {X : HSys m} {D E : CDer} {d n : ℕ}

lemma hodge_action {v : m → ℂ} {i : ℤ × ℤ} (hv : v ∈ X.hodgePiece id i)
    (t : ℂˣ) :
    (X.T (first (t,t))).val *ᵥ v = (t:ℂ)^i.1 • v := by
  simpa [first, hodgeChar_apply] using RSys.mem_hodgePiece.mp hv (t,1)

lemma lower_zero (hv : X.VelocityPart first (-(d:ℤ)) D E)
    (lo : X.F id 0 = ⊤) (hi : X.F id (n+1) = ⊥) (h : n < d) :
    X.velocity E = 0 := by
  have elim {P : (m → ℂ) → Prop} (v : m → ℂ)
      (mem : ∀ i : ℤ × ℤ, 0 ≤ i.1 → i.1 ≤ (n:ℤ) →
        ∀ u ∈ X.hodgePiece id i, P u)
      (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) : P v := by
    refine Submodule.iSup_induction _ (show v ∈ X.F id 0 by rw [lo]; trivial)
      (motive := P) (fun i _ hu =>
        Submodule.iSup_induction _ hu (motive := P) (fun h0 w hw => ?_) zero add) zero add
    by_cases hn : i.1 ≤ (n:ℤ)
    · exact mem i h0 hn w hw
    · have hz : w ∈ X.F id (n+1) :=
        X.anti_F id (by omega) (X.hodgePiece_le_F id i hw)
      rw [hi,Submodule.mem_bot] at hz
      exact hz.symm ▸ zero
  rw [Matrix.ext_iff_mulVec]
  simp_rw [Matrix.zero_mulVec]
  intro x
  refine elim (P := fun v => X.velocity E *ᵥ v = 0) x ?_ (by simp)
    (fun a b ha hb => by rw [mulVec_add,ha,hb,add_zero])
  intro i _ hix v hx
  ext a
  rw [hv.mulVec (hodge_action hx)]
  refine elim (P := fun y => wtCoeff (-(d:ℤ)) (fun t =>
    (t:ℂ)^(-i.1) * ((X.T (first (t,t))).val *ᵥ y) a) = 0) _ ?_ ?_ ?_
  · intro j h0 _ y hy
    simp_rw [hodge_action hy,Pi.smul_apply,smul_eq_mul,← mul_assoc,
      ← zpow_add₀ (Units.ne_zero _)]
    rw [wtCoeff_monomial,ite_eq_right (by omega)]
  · simp only [mulVec_zero,Pi.zero_apply,mul_zero]
    exact map_zero (wtCoeff _)
  · intro a b ha hb
    simp only [mulVec_add,Pi.add_apply,mul_add]
    simpa only [← map_add,add_zero] using! congrArg₂ (· + ·) ha hb

lemma Part.kills [FrameMixed] [Geo.LogComparison] [CellCapture] (e : Part d D E)
    (h : n < d) {x : ℝ} (hx : IsRealPeriodIn n x) : E (x:ℂ) = 0 := by
  change (x:ℂ) ∈ E.constField
  refine CellCapture.capture (algebraMap ℚ ℂ) hx
    (E.constField.toSubalgebra.toSubmodule.restrictScalars ℚ) ?_
  intro C hc s r a b
  have lo : r.hsys.F id 0 = ⊤ := by
    rw [r.hsys_F, Cell.Frames.F, C.F_eq_top _ _ le_rfl, Submodule.comap_top]
  have hi : r.hsys.F id (n+1) = ⊥ := by
    rw [r.hsys_F, Cell.Frames.F, C.F_eq_bot_of_lt, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr r.bijective_B.injective]
    exact fun i => by have := hc.ge i; omega
  have hz := lower_zero (e ((archRule qbar).geometric_rat r)) lo hi h
  have hfield : matrixField qbar (r.hsys.P⁻¹) ≤ E.constField := by
    rw [matrixField_inv, ← RSys.velocity_zero_iff]
    exact hz
  exact matrixField_le_iff.mp hfield a b

lemma on_tate (p : TMatrix m) (t : ℂˣ) (A : Matrix m m ℂ) (i j : m) :
    p.dR p (p.toSys.wtAct first t A) i j =
      (t:ℂ)^(-(p.deg i - p.deg j)) * p.dR p A i j := by
  unfold RSys.wtAct first
  have hinv := p.exhausts.inv (t,1)
  simp only [id_eq] at hinv
  rw [← hinv, TMatrix.dR_mul_T,TMatrix.dR_T_mul,gradeUnit_val,
      gradeUnit_val,mul_diagonal,diagonal_mul,mul_right_comm]
  congr 1
  simp [zpow_sub₀ t.ne_zero, div_eq_mul_inv, mul_comm]

lemma Part.entry {p : TMatrix m} (e : Part d D E) (hp : HGeometric p.toSys) (i j : m) :
    p.toSys.velocityR E i j = if p.deg i - p.deg j = (d:ℤ)
      then p.toSys.velocityR D i j else 0 := by
  rw [(e hp).dR]
  conv_lhs =>
    arg 2
    ext t
    change p.dR p (p.toSys.wtAct first t _) i j
    rw [on_tate]
  rw [RSys.wtCoeff_monomial, ← RSys.dR_velocity]
  simp only [neg_inj]

end Strict.Motion
