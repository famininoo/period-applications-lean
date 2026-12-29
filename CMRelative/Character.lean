import CMRelative.Coordinates
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! # Dirichlet characters as coordinates for the antisymmetric quotient -/

noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Finset DirichletCharacter
namespace ChowlaMilnor.Relative

variable {k q : ℕ} [NeZero q]

def L (k : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  LSeries (fun n : ℕ => χ n) k

lemma high (hk : 2 ≤ k) : 1 < (k:ℂ).re := by
  rw [Complex.natCast_re]
  exact_mod_cast (show 1<k from hk)

lemma L_residues (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    L k χ = ∑ a : (ZMod q)ˣ, χ a * residue k (a:ZMod q) := by
  rw [L,← ZMod.LFunction_eq_LSeries χ (high hk)]
  symm
  trans ∑ a : ZMod q, χ a * residue k a
  · refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ => (a:ZMod q))
      Units.val_injective _ _ ?_ (fun _ => rfl)
    intro a ha
    rw [χ.map_nonunit (fun h' => ha ⟨h'.unit,h'.unit_spec⟩), zero_mul]
  · rw [ZMod.LFunction, Complex.cpow_neg, Complex.cpow_natCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma L_ne (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) : L k χ ≠ 0 := by
  rw [L_residues hk]
  exact character_sum_ne_zero hk χ

lemma char_mem (χ : DirichletCharacter ℂ q) (a : ZMod q) : χ a ∈ qbar := by
  by_cases h : IsUnit a
  · obtain ⟨u,rfl⟩ := h
    apply IsIntegral.of_pow (orderOf_pos u)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit h]
    exact qbar.zero_mem

def charK (K : IntermediateField qbar ℂ) (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : K := ⟨χ a,K.algebraMap_mem ⟨_,char_mem χ a⟩⟩

lemma charK_coe (K : IntermediateField qbar ℂ) (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    (charK K χ a:ℂ) = χ a := rfl

def unitChar (K : IntermediateField qbar ℂ) (χ : DirichletCharacter ℂ q) : (ZMod q)ˣ →* K where
  toFun a := charK K χ a
  map_one' := Subtype.ext (by rw [charK_coe,Units.val_one,map_one,IntermediateField.coe_one])
  map_mul' x y := Subtype.ext (by rw [charK_coe,Units.val_mul,map_mul,
    IntermediateField.coe_mul,charK_coe,charK_coe])

theorem unitChar_inj (K : IntermediateField qbar ℂ) :
    Function.Injective (unitChar (q:=q) K) := by
  intro χ ψ e
  rw [MulChar.ext_iff]
  intro a
  exact congrArg (fun x : K => (x:ℂ)) (DFunLike.congr_fun e a)

abbrev Noncritical (q k : ℕ) := {χ : DirichletCharacter ℂ q // χ (-1) ≠ (-1:ℂ)^k}

def row (K : IntermediateField qbar ℂ) (k : ℕ) (χ : DirichletCharacter ℂ q)
    (a : (ZMod q)ˣ) : K := ((q:K)^k)⁻¹ * unitChar K χ a

lemma form_row (K : IntermediateField qbar ℂ) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    form k (row K k χ) = L k χ := by
  rw [form,L_residues hk]
  refine sum_congr rfl fun a _ => ?_
  rw [row,IntermediateField.coe_mul,IntermediateField.coe_inv,IntermediateField.coe_pow,
    show ((q:K):ℂ)=(q:ℂ) from map_natCast (algebraMap K ℂ) q,lifted]
  change _ * χ (a:ZMod q) * _ = _
  rw [mul_comm _ (χ _),mul_assoc,inv_mul_cancel_left₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _)))]

def multiplier (K : IntermediateField qbar ℂ) (k : ℕ) (χ : DirichletCharacter ℂ q) : K :=
  ((q:K)^k)⁻¹ * (1 - (-1:K)^k * charK K χ (-1))

lemma anti_row (K : IntermediateField qbar ℂ) (k : ℕ) (χ : DirichletCharacter ℂ q) :
    antisym k (row K k χ) = multiplier K k χ • ⇑(unitChar K χ) := by
  funext a
  have hm : unitChar K χ (-a) = charK K χ (-1) * unitChar K χ a := by
    apply Subtype.ext
    change χ ((-a:(ZMod q)ˣ):ZMod q) = χ (-1) * χ a
    rw [Units.val_neg,← map_mul,neg_one_mul]
  rw [antisym,row,row,hm,multiplier,Pi.smul_apply,smul_eq_mul]
  ring

lemma multiplier_ne (K : IntermediateField qbar ℂ) (χ : Noncritical q k) :
    multiplier K k χ.val ≠ 0 := by
  refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _)))) ?_
  intro e
  have he := sub_eq_zero.mp e
  apply χ.property
  have hs : (-1:K)^k * (-1:K)^k = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hz : charK K χ.val (-1) = (-1:K)^k :=
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (he.symm.trans hs.symm)
  simpa only [map_pow,map_neg,map_one] using! congrArg (algebraMap K ℂ) hz

theorem independent_rows (K : IntermediateField qbar ℂ) (k : ℕ) :
    LinearIndependent K (fun χ : Noncritical q k => antisym k (row K k χ.val)) := by
  let embed : Noncritical q k → ((ZMod q)ˣ →* K) := fun χ => unitChar K χ.val
  have hi : Function.Injective embed := fun _ _ h => Subtype.ext (unitChar_inj K h)
  have hl := (linearIndependent_monoidHom (ZMod q)ˣ K).comp embed hi
  simp_rw [anti_row]
  rw [linearIndependent_iff']
  intro s c hc i hi
  have e := linearIndependent_iff'.mp hl s (fun χ => c χ * multiplier K k χ.val)
    (by simpa only [mul_smul,Function.comp_apply,embed] using hc) i hi
  exact (mul_eq_zero.mp e).resolve_right (multiplier_ne K i)

end ChowlaMilnor.Relative
