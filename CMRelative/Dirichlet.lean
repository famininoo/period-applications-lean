import CMRelative.Points
import CMRelative.Test

/-!
# Rational functions of π and primitive noncritical Dirichlet values

Every finite family of distinct primitive noncritical coordinates may
be used. The effective-period test is formal polynomial divisibility,
including arbitrary multiplicities and unreduced fractions.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Groups
open Strict.Motion (base pi_mem)
open MvPolynomial
namespace ChowlaMilnor.Transport

variable {k q : ℕ} [NeZero q] {z w t : ℂ}

lemma fix_ground (σ : ℂ ≃ₐ[Ground] ℂ) {z : ℂ} (h : z ∈ Ground) :
    σ.toRingEquiv z = z := σ.commutes ⟨z,h⟩

lemma Shiftable.scale (h : Shiftable k z) (ha : w ∈ qbar) :
    Shiftable k (w*z) :=
  fun σ t => (h σ t).scale ha (fix_ground σ (Ground.algebraMap_mem ⟨w,ha⟩))

lemma Shiftable.sum {I : Type} (s : Finset I) {x : I → ℂ}
    (h : ∀ i ∈ s, Shiftable k (x i)) : Shiftable k (∑ i ∈ s, x i) :=
  fun σ t => Shift.sum s (fun i hi => h i hi σ t)

lemma residue_shiftable (hk : 2 ≤ k) (a : ZMod q) : Shiftable k (residue k a) := by
  rw [residue_fourier hk]
  apply Shiftable.scale _ (qbar.inv_mem (qbar.natCast_mem _))
  apply Shiftable.sum
  intro j _
  apply Shiftable.scale _ (mem_algebraicClosure_iff.mpr (root_algebraic _))
  intro σ t
  exact expo_shift hk (fix_ground σ ((tatePeriod_mem_iff_pi Ground).mpr (pi_mem 0))) j

lemma L_shiftable (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    Shiftable k (Relative.L k χ) := by
  rw [Relative.L_residues hk]
  exact Shiftable.sum _ fun a _ => (residue_shiftable hk _).scale (Relative.char_mem χ _)

lemma residue_mem (hk : 2 ≤ k) (a : (ZMod q)ˣ) :
    residue k (a:ZMod q) ∈ periodRing := by
  obtain ⟨b,hb,hq,he⟩ := Dimension.positive_fraction a
  have hp : value k a ∈ periodRing := by
    rw [he,← Hypercube.sum_eq hk hq]
    exact Algebra.subset_adjoin ⟨_,⟨_,Hypercube.upper hk hb⟩,rfl⟩
  rw [Relative.lifted] at hp
  have hne : (q:ℂ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hm : ((q:ℂ)^k)⁻¹ ∈ periodRing :=
    periodRing.algebraMap_mem ⟨_,qbar.inv_mem (pow_mem (qbar.natCast_mem _) _)⟩
  have h := periodRing.mul_mem hm hp
  rwa [inv_mul_cancel_left₀ hne] at h

lemma L_mem (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    Relative.L k χ ∈ periodRing := by
  rw [Relative.L_residues hk]
  exact sum_mem fun a _ => periodRing.mul_mem
    (periodRing.algebraMap_mem ⟨_,Relative.char_mem χ _⟩) (residue_mem hk a)

variable {I : Type} [Finite I]

theorem primitive_cover (i : I → DLIndex) (hi : Function.Injective i) :
    Covers (withPi (fun j => (i j).val)) := by
  let a : I → Relative.Primitive 0 := fun j =>
    ⟨i j,lt_trans zero_lt_one (show 1 < (i j).n from (i j).two_le)⟩
  have ha : Function.Injective a :=
    fun _ _ h => hi (congrArg Subtype.val h)
  apply reaches (fun j => (i j).n)
    (fun j => lt_trans zero_lt_one (show 1 < (i j).n from (i j).two_le))
  · exact (Relative.primitive_values 0).comp a ha
  exact fun j => L_shiftable (i j).two_le (i j).χ

/-- The full quotient test with algebraic coefficients. The variable
none denotes π and variable some j denotes the j-th Dirichlet value. -/
theorem dirichlet_quotient (i : I → DLIndex) (hi : Function.Injective i)
    (P Q : MvPolynomial (Option I) qbar)
    (hne : aeval (withPi (fun j => (i j).val)) Q ≠ 0) :
    aeval (withPi (fun j => (i j).val)) P / aeval (withPi (fun j => (i j).val)) Q ∈
      periodRing ↔ Q ∣ P := by
  refine (primitive_cover i hi).quotient_iff ?_ P Q hne
  rintro (_|j)
  · exact Strict.Bridge.pi_mem
  exact L_mem (i j).two_le (i j).χ

end ChowlaMilnor.Transport
