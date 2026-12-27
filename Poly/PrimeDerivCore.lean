import OAI.NumberTheory.Transcendence.Shared.CDer
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
import OAI.NumberTheory.Transcendence.Exponential.Headline
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Prescribing rational derivatives of logarithms

Compare the rational forms in Adam Henriksson, *A proof of the sharp
four exponentials conjecture*, hexagon:2612.07714v1 (25 December 2026),
§7, Proposition 6. Here we use the logarithm-independence theorem
`Exponential.LogAI` and the dual of a quotient vector space.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open scoped ComplexConjugate
namespace Polylog

/-- A rational prescription on logarithms can be extended to a field derivation.
The transcendence input is needed only in this step. -/
theorem derivation_of_log_functional (hlog : Exponential.LogAI.{0}) (f : ℂ →ₗ[ℚ] ℚ) :
    ∃ D : CDer, ∀ z : ℂ, z ∈ logSpace → D z = (f z : ℂ) := by
  let b := Module.Free.chooseBasis ℚ logSpace
  have hai : AlgebraicIndependent ℚ (logSpace.subtype ∘ b) :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ qbar).injective
      (hlog _ _ (fun i => (b i).property)
        (b.linearIndependent.map' logSpace.subtype
          (LinearMap.ker_eq_bot.mpr logSpace.subtype_injective)))
  obtain ⟨D,hD⟩ := FieldDerivation.algebraicIndependent_iff_deriv.mp hai
    (fun i => (f (b i) : ℂ))
  have heq : D.toLinearMap.comp logSpace.subtype =
      (Algebra.linearMap ℚ ℂ).comp (f.comp logSpace.subtype) := b.ext hD
  exact ⟨D, fun z hz => LinearMap.congr_fun heq (⟨z,hz⟩ : logSpace)⟩

/-- Dual separation normalized to take value one. -/
theorem separate_log (hlog : Exponential.LogAI.{0}) {s : Set ℂ}
    {x : ℂ} (hx : x ∈ logSpace) (hs : s ⊆ logSpace)
    (hn : x ∉ Submodule.span ℚ s) :
    ∃ D : CDer, (∀ z : ℂ, z ∈ logSpace → ∃ r : ℚ, D z = r) ∧
      D x = 1 ∧ ∀ z ∈ s, D z = 0 := by
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨D,hD⟩ := derivation_of_log_functional hlog ((f x)⁻¹ • f)
  refine ⟨D,fun z hz => ⟨_,hD z hz⟩,?_,?_⟩
  · rw [hD x hx]
    simp [hf]
  · intro z hz
    have aux : f z ∈ Submodule.map f (Submodule.span ℚ s) :=
      ⟨z,Submodule.subset_span hz,rfl⟩
    rw [he,Submodule.mem_bot] at aux
    rw [hD z (hs hz)]
    simp [aux]

theorem prime_selector (hlog : Exponential.LogAI.{0}) (p : Nat.Primes) :
    ∃ D : CDer, D tatePeriod = 0 ∧
      (∀ z : ℂ, z ∈ logSpace → ∃ r : ℚ, D z = r) ∧
      (∀ q : Nat.Primes, D (primeLog q) = if q = p then 1 else 0) := by
  have hn := linearIndependent_tatePeriod_primeLog.notMem_span (some p)
  obtain ⟨D,hr,hp,hD⟩ := separate_log hlog (primeLog_mem_logSpace p) (by
    rintro _ ⟨(_ | q),_,rfl⟩
    · exact two_pi_I_mem_logSpace
    · exact primeLog_mem_logSpace q) hn
  refine ⟨D,hD _ ⟨none,by simp,rfl⟩,hr,?_⟩
  intro q
  split
  · subst q
    exact hp
  · rename_i h
    exact hD _ ⟨some q,by simpa using h,rfl⟩

def integerLog (N : ℕ) : ℂ := (Real.log (N:ℝ):ℂ)

lemma exp_integerLog {N : ℕ} (h : 1 < N) : Complex.exp (integerLog N) = N := by
  rw [integerLog,← Complex.ofReal_exp,Real.exp_log (by exact_mod_cast (by omega : 0 < N))]
  norm_cast

lemma integerLog_mem_logSpace {N : ℕ} (h : 1 < N) : integerLog N ∈ logSpace := by
  rw [mem_logSpace,exp_integerLog h]
  exact qbar.natCast_mem _

lemma integerLog_not_tate {N : ℕ} (h : 1 < N) :
    integerLog N ∉ Submodule.span ℚ {tatePeriod} := by
  intro hz
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hz
  have he : (integerLog N).re = 0 := by
    rw [← ha,Rat.smul_def,tatePeriod]
    simp
  exact (Real.log_pos (by exact_mod_cast h : (1:ℝ) < N)).ne' he

end Polylog
