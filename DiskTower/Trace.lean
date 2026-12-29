import DiskTower.Family
import Mathlib.NumberTheory.NumberField.House
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Choosing a conjugate of a root of unity

For the odd-weight test it suffices that the real part have magnitude
at least 1/2. Apply the algebraic-integer house bound to z + 1/z. The
trace-zero case is exactly where we must use the second term instead.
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
open NumberField IntermediateField

lemma big_conjugate {z : ℂ} (hi : IsIntegral ℤ z) (hz : z ≠ 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, 1 ≤ ‖σ z‖ := by
  let K := ℚ⟮z⟯
  let a : K := AdjoinSimple.gen ℚ z
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  let : NumberField K := NumberField.of_module_finite ℚ K
  have ha : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (R:=ℤ) (A:=K) (B:=ℂ) (x:=a)).mp hi
  let α : 𝓞 K := ⟨a,ha⟩
  have hn : α ≠ 0 := by
    intro e
    have h : a = 0 := congrArg Subtype.val e
    exact hz (congrArg (fun u : K => (u:ℂ)) h)
  obtain ⟨f,hf⟩ := exists_conjugate_one_le_norm hn
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton z) f.toRatAlgHom
  exact ⟨σ,by change 1 ≤ ‖σ (a:ℂ)‖;rw [hσ a];exact hf⟩

lemma conjugate_trace {x : ℂˣ} (ho : IsOfFinOrder x) :
    ∃ (σ : GalC) (y : ℂˣ), σ (x:ℂ) = y ∧ ‖(y:ℂ)‖ = 1 ∧
      ((y:ℂ).re = 0 ∨ 1/2 ≤ |(y:ℂ).re|) := by
  have ht := Units.isOfFinOrder_val.mpr ho
  obtain ⟨n,hn,he⟩ := ht.exists_pow_eq_one
  by_cases hz : (x:ℂ) + (x:ℂ)⁻¹ = 0
  · refine ⟨1,x,rfl,ht.norm_eq_one,Or.inl ?_⟩
    rw [Complex.inv_eq_conj ht.norm_eq_one,Complex.add_conj,Complex.ofReal_eq_zero] at hz
    linarith
  have hx : IsIntegral ℤ (x:ℂ) := IsIntegral.of_pow hn (by rw [he];exact isIntegral_one)
  have hi : IsIntegral ℤ (x:ℂ)⁻¹ := IsIntegral.of_pow hn (by
    rw [inv_pow,he,inv_one];exact isIntegral_one)
  obtain ⟨σ,hσ⟩ := big_conjugate (hx.add hi) hz
  let y := Units.mk0 _ ((map_ne_zero σ).mpr x.ne_zero)
  have hy : IsOfFinOrder (y:ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
      change σ (x:ℂ)^n = 1
      rw [← map_pow,he,map_one]⟩
  refine ⟨σ.toRingEquiv,y,rfl,hy.norm_eq_one,Or.inr ?_⟩
  rw [map_add,map_inv₀] at hσ
  change 1 ≤ ‖(y:ℂ)+(y:ℂ)⁻¹‖ at hσ
  rw [Complex.inv_eq_conj hy.norm_eq_one,Complex.add_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hσ
  linarith

end Tower
end Polylog.Power
