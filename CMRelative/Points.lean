import CMRelative.Eliminate
import CMRelative.Affine
import Poly.Products

/-!
# Reaching every algebraic point, including the fiber at π = 0

The free coordinates are algebraically independent over the field
containing π and all algebraic numbers. We may therefore prescribe their
images under an automorphism by an invertible affine change over this
field. The cocharacter parameter is chosen to give the requested value
of π. Since π is transcendental the change has no zero slopes.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open Strict.Motion (base pi_mem)
open Real
namespace ChowlaMilnor.Transport

abbrev Ground := base 0

lemma tau_independent : Transcendental ℚ tatePeriod := by
  let : ArchTateTheory := ArchTateTheory.assembled
  let : GeometricGeneric := PeriodInputs.generic
  have ht : Polylog.Period 1 tatePeriod := by
    refine ⟨.of Unit,TMatrix.tate 1,?_,(),rfl,_,TMatrix.col_mem_bet _ (),?_⟩
    · rw [TMatrix.tate_one_toSys]
      exact geometric_hTate
    · change (TMatrix.tate 1).P () () = _
      rw [TMatrix.tate_P_apply,zpow_one]
  exact ht.transcendental one_ne_zero tatePeriod_ne_zero

lemma pi_independent : Transcendental ℚ (π:ℂ) := by
  intro h
  apply tau_independent
  rw [tatePeriod]
  exact ((show IsAlgebraic ℚ (2:ℂ) by simpa using (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) 2)).mul
    h).mul (Complex.isIntegral_I ℚ).isAlgebraic

lemma pi_move (σ : GalC) (t : ℂ) : At σ t (π:ℂ) (t*π) := by
  have ha : (2*Complex.I)⁻¹ ∈ qbar :=
    qbar.inv_mem (qbar.mul_mem (by simp) (Complex.isIntegral_I ℚ))
  have h := (fixed ha).mul (tate σ t)
  have hz : 2*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have he : (2*Complex.I)⁻¹ * tatePeriod = (π:ℂ) := by
    rw [tatePeriod,mul_right_comm (2:ℂ),inv_mul_cancel_left₀ hz]
  rwa [he,mul_left_comm,he] at h

lemma multiplier_ne (y : qbar) {k : ℕ} (hk : 0 < k) : ((y:ℂ)/π)^k - 1 ≠ 0 := by
  intro he
  have ep := sub_eq_zero.mp he
  rw [div_pow,div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero)),one_mul] at ep
  apply pi_independent
  apply IsAlgebraic.of_pow hk
  rw [← ep]
  exact (mem_algebraicClosure_iff.mp y.property).pow _

variable {I : Type} {x : I → ℂ}

lemma independent_affine {K : IntermediateField qbar ℂ} (h : AlgebraicIndependent K x)
    (a b : I → K) (hb : ∀ i, (b i:ℂ) ≠ 0) :
    AlgebraicIndependent K (fun i => ((a i:ℂ) - x i) / (b i:ℂ)) := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro v
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent h (fun i => -(v i * (b i:ℂ)))
  refine ⟨D,fun i => ?_⟩
  have hd : D ((b i:ℂ)⁻¹) = 0 := by
    rw [D.leibniz_inv,show D (b i:ℂ) = 0 from D.map_algebraMap _,smul_zero]
  rw [div_eq_mul_inv,D.leibniz,hd,smul_zero,zero_add,map_sub,
    show D (a i:ℂ) = 0 from D.map_algebraMap _,zero_sub,hD,neg_neg,smul_eq_mul,
    mul_comm, mul_inv_cancel_right₀ (hb i)]

def withPi (x : I → ℂ) : Option I → ℂ := fun i => i.elim (π:ℂ) x

def Shiftable (k : ℕ) (z : ℂ) : Prop :=
  ∀ σ : ℂ ≃ₐ[Ground] ℂ, ∀ t : ℂ, Shift σ.toRingEquiv t k z

theorem reaches_over [Finite I] {K : IntermediateField qbar ℂ} (hπ : (π:ℂ) ∈ K)
    (k : I → ℕ) (hk : ∀ i, 0 < k i)
    (ha : AlgebraicIndependent K x)
    (hs : ∀ i, ∀ σ : ℂ ≃ₐ[K] ℂ, ∀ t : ℂ, Shift σ.toRingEquiv t (k i) (x i)) :
    Covers (withPi x) := by
  intro y
  let t : ℂ := (y none:ℂ)/π
  have ht : t ∈ K :=
    K.div_mem (K.algebraMap_mem (y none)) hπ
  let a (i : I) : K := algebraMap qbar K (y (some i))
  let b (i : I) : K := ⟨t^(k i)-1,K.sub_mem (pow_mem ht _) K.one_mem⟩
  have hb (i : I) : (b i:ℂ) ≠ 0 := multiplier_ne (y none) (hk i)
  obtain ⟨σ,hσ⟩ := Fields.exists_auto_ai ha (independent_affine ha a b hb)
  refine ⟨σ.toRingEquiv,t,?_⟩
  rintro (_|i)
  · have he : t * π = (y none:ℂ) := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    exact he ▸ pi_move σ.toRingEquiv t
  · have h := hs i σ t
    change At σ.toRingEquiv t (x i) (x i + (b i:ℂ) * σ (x i)) at h
    rw [hσ,mul_div_cancel₀ _ (hb i),add_sub_cancel] at h
    exact h

theorem reaches [Finite I] (k : I → ℕ) (hk : ∀ i, 0 < k i)
    (ha : AlgebraicIndependent Ground x) (hs : ∀ i, Shiftable (k i) (x i)) :
    Covers (withPi x) :=
  reaches_over (pi_mem 0) k hk ha hs

end ChowlaMilnor.Transport
