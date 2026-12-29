import CMRelative.Character

/-! # Euler factors, critical evaluations and Fourier inversion -/

noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Finset DirichletCharacter
namespace ChowlaMilnor.Relative

variable {k q N : ℕ} [NeZero q] [NeZero N]

/-- Evaluation over the enlarged level divided by this scalar
recovers the original Dirichlet value. -/
def euler (K : IntermediateField qbar ℂ) (k N : ℕ) (χ : DirichletCharacter ℂ q) : K :=
  ∏ p ∈ N.primeFactors, (1 - charK K χ p * ((p:K)^k)⁻¹)

lemma euler_product (K : IntermediateField qbar ℂ) (hk : 2 ≤ k) (h : q ∣ N)
    (χ : DirichletCharacter ℂ q) :
    L k (changeLevel h χ) = L k χ * (euler K k N χ:ℂ) := by
  rw [L,L,DirichletCharacter.LSeries_changeLevel h χ (high hk)]
  congr 1
  change _ = algebraMap K ℂ (∏ p ∈ N.primeFactors, (1 - charK K χ p * ((p:K)^k)⁻¹))
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.cpow_neg,Complex.cpow_natCast,map_sub,map_one,map_mul,map_inv₀,
      map_pow,map_natCast (algebraMap K ℂ)]
  rfl

lemma euler_ne (K : IntermediateField qbar ℂ) (hk : 2 ≤ k) (h : q ∣ N)
    (χ : DirichletCharacter ℂ q) : (euler K k N χ:ℂ) ≠ 0 := by
  intro hz
  have e := euler_product K hk h χ
  rw [hz,mul_zero] at e
  exact L_ne hk _ e

/-- The finite Bernoulli expression for each critical character. -/
def criticalScalar (K : IntermediateField qbar ℂ) (hπ : (Real.pi:ℂ) ∈ K)
    (k : ℕ) (χ : DirichletCharacter ℂ q) : K :=
  (∑ a : (ZMod q)ˣ, charK K χ a *
    ((⟨tate,(tatePeriod_mem_iff_pi K).mpr hπ⟩:K)^k *
      (⟨Polynomial.aeval (stdAddChar (1:ZMod q)) (kernel k (a:ZMod q)),
       K.algebraMap_mem ⟨_,algebraic_eval _ _ (root_algebraic _)⟩⟩:K))) / 2

lemma critical_eq (K : IntermediateField qbar ℂ) (hπ : (Real.pi:ℂ) ∈ K)
    (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) (hc : χ (-1) = (-1:ℂ)^k) :
    (criticalScalar K hπ k χ:ℂ) = L k χ := by
  have he (a : (ZMod q)ˣ) :
      χ a * (tate^k * Polynomial.aeval (stdAddChar (1:ZMod q)) (kernel k (a:ZMod q))) =
       χ a * residue k (a:ZMod q) + χ (-a:(ZMod q)ˣ) * residue k ((-a:(ZMod q)ˣ):ZMod q) := by
    rw [← reflected_residue hk,mul_one,mul_add,Units.val_neg,← hc,← mul_assoc,← map_mul,
      mul_neg_one]
  have hs := Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)
    (fun a => χ a * residue k (a:ZMod q))
  simp only [Equiv.neg_apply] at hs
  rw [L_residues hk,criticalScalar,IntermediateField.coe_div,IntermediateField.coe_sum]
  simp only [IntermediateField.coe_mul,IntermediateField.coe_pow,charK_coe,he,
    Finset.sum_add_distrib,hs]
  have e : ((2:K):ℂ) = 2 := map_ofNat (algebraMap K ℂ) _
  rw [e]
  ring

/-- Recover every reduced Hurwitz value from the L-values at the same level. -/
theorem invert (hk : 2 ≤ k) (a : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, χ ((a:ZMod q)⁻¹) * L k χ =
      (q.totient:ℂ) * residue k (a:ZMod q) := by
  simp_rw [L_residues hk,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,sum_char_inv_mul_char_eq ℂ (Units.isUnit _),
    Units.val_inj,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]

end ChowlaMilnor.Relative
