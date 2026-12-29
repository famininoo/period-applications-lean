import CMRelative.Orbit
import CMRelative.Translation
import PeriodInputs

/-! # Constructing weight-selective derivations of residue-class series -/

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

local instance : FreeLine := FreeLine.assembled
local instance : GeometricGeneric := PeriodInputs.generic
local instance : FrameMixed := FrameMixed.assembled
local instance : Geo.LogComparison := Geo.LogComparison.assembled
local instance : CellCapture := PeriodInputs.capture
local instance : HComparisonTheorem := HComparisonTheorem.assembled

theorem rotations {k : ℕ} (hk : 2 ≤ k) : Rotations (base (k-1)) k := by
  intro q hq t
  obtain ⟨σ,hσ⟩ := Arith.Local.modCyc_surjective q t⁻¹
  obtain ⟨τ,hτ⟩ := Fields.exists_extend_qbar σ
  let w := τ.toRingEquiv
  have hw : ∀ x : qbar, w x = σ x := hτ
  obtain ⟨D,hD,formula⟩ := projected PeriodInputs.paths hk w
  have eq {r n : ℕ} [NeZero r] (hn : 2 ≤ n) (j : ZMod r) :
      D (expo n j) =
       if n=k then 2*(n:ℂ) * (expo n ((modCyc r σ).val*j)
       - (-1:ℂ)^n * expo n (-((modCyc r σ).val*j))) else 0 := by
    have e := formula (n-1) (z_map hw j) (z_mem j) (z_order j)
    simp only [path_eq hn, ← Nat.cast_add_one, Nat.sub_add_cancel (show 1≤n by omega),
      conjugate_expo hn] at e
    exact e
  have model : ∃ v : Velocity k t, ∀ x : ℂ, v.D x = D x := by
    refine ⟨⟨D.toLinearMap.toAddMonoidHom,?_,?_,?_,?_⟩,fun _ => rfl⟩
    · intro a ha
      exact D.eq_zero_qbar (mem_algebraicClosure_iff.mpr ha)
    · intro a b ha
      change D (a*b) = a * D b
      rw [Derivation.leibniz, D.eq_zero_qbar (mem_algebraicClosure_iff.mpr ha),
        smul_zero,add_zero,smul_eq_mul]
    · intro j
      change D (expo k j) = _
      rw [eq hk,ite_eq_left rfl,hσ,inv_neg,Units.val_neg,neg_mul]
    · intro m r hr hm ne j
      change D (expo m j) = _
      rw [eq hm,ite_eq_right ne]
  obtain ⟨v,hv⟩ := model
  refine ⟨D,hD,?_,?_⟩
  · intro a
    rw [← hv, v.residue_self hk, Units.val_neg, Units.val_neg, mul_neg, neg_mul]
  · intro m r hr hm ne a
    rw [← hv,v.residue_other hm ne]

end ChowlaMilnor.Relative
