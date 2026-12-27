import Power.Positive

/-!
# Removing shifts zero and one without changing the third shift
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
namespace Polylog.Power

open Matrix
variable {D H F B : CDer} {x : ℂˣ}

theorem zero_tau [FreeLine] (hp : PathConjugates) (h : Part 0 D F) :
    F tatePeriod = D tatePeriod := by
  let p := standard 1 1
  have hg : HGeometric p.toSys := standard_geometric hp qbar.one_mem (by simp) _
  have ht : p.P.val 1 1 = tatePeriod := by
    rw [show p.P.val 1 1 = _ from standard_pos 1 1 1 1 (by decide)]
    norm_num
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1)
    (p.toSys.velocityR_mul_P D)
  simp only [TMatrix.toSys_P,Matrix.mul_apply,Matrix.map_apply] at he
  have hz : p.P.val 0 1 = 0 := by
    rw [show p.P.val 0 1 = _ from standard_pos 1 1 0 1 (by decide)]
    norm_num
  rw [Finset.sum_eq_single 1] at he
  · rw [← ht,h.run _ hg (standard_deg 1 1) 1 1 1 rfl,he]
  · intro i _ hne
    have hi : i = 0 := by
      have : i.val ≠ 1 := fun e => hne (Fin.ext e)
      exact Fin.ext (show i.val = 0 by omega)
    rw [hi,hz,mul_zero]
  · simp

theorem high_log_zero [FreeLine] (hp : PathConjugates)
    (h : Part 3 F B) (hx : Closed x) : B (leftLog x) = 0 := by
  have hz := h.low_entry _ (hx.geometric hp 2) (standard_deg x 2) 2 1 (by decide)
  rw [standard_pos x 2 2 1 (by decide)] at hz
  norm_num at hz
  rw [h.tau (hx.geometric hp 1),mul_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left tatePeriod_ne_zero

structure Normalized (D H : CDer) : Prop where
  tau : H tatePeriod = 0
  log : ∀ {x}, Closed x → H (leftLog x) = 0
  third : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (p : TMatrix ι),
    HGeometric p.toSys → ∀ i j, p.deg i - p.deg j = 3 →
      p.toSys.velocityR H i j = p.toSys.velocityR D i j

theorem normalize [FreeLine] [GeometricGeneric] (hp : PathConjugates) (D : CDer) :
    ∃ H : CDer, Normalized D H := by
  obtain ⟨D₀,h₀⟩ := choose_part 0 D
  obtain ⟨D₁,h₁⟩ := choose_part 1 (D-D₀)
  have ht : (D-D₀) tatePeriod = 0 := by rw [Derivation.sub_apply,zero_tau hp h₀,sub_self]
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  refine ⟨D-D₀-D₁,?_,?_,?_⟩
  · rw [Derivation.sub_apply,ht,h₁.tau (h1.geometric hp 1),sub_self]
  · intro x hx
    rw [Derivation.sub_apply,leftLog,h₁.logarithm ht (hx.geometric hp),sub_self]
  · intro ι _ _ p hg i j hj
    rw [map_sub,map_sub,Matrix.sub_apply,Matrix.sub_apply,h₀.entry hg,h₁.entry hg,
      ite_eq_right (by omega : p.deg i-p.deg j ≠ (0:ℕ)),ite_eq_right (by omega),
      sub_zero,sub_zero]

theorem Normalized.read (h : Normalized D H) {x : ℂˣ}
    (hg : HGeometric (standard x 3).toSys) (hx : Closed x) :
    H (pathLi 2 x) = (standard x 3).toSys.velocityR D 3 0 := by
  rw [← h.third _ hg 3 0 (by simp),velocity_column h.tau (h.log hx),
    ite_eq_left rfl,standard_zero]
  norm_num

end Polylog.Power
