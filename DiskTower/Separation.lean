import DiskTower.Motion

/-!
# Separating points and weights

A common ground field contains the logarithms of all algebraic numbers.
For a raised coordinate it additionally contains the full adjacent field.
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

/-- Low-dimensional periods, low-weight polylogarithms, short geometric
systems, and all logarithms of nonzero algebraic numbers. -/
def basic (r : ℕ) : IntermediateField qbar ℂ := cutoff r ⊔ logField

def extended (r : ℕ) : IntermediateField qbar ℂ := basic r ⊔ adjacentField

theorem basic_mono : Monotone basic :=
  fun _ _ h => sup_le_sup_right (cutoff_mono h) _

theorem extended_mono : Monotone extended :=
  fun _ _ h => sup_le_sup_right (basic_mono h) _

theorem log_le {D : CDer} (ht : D tatePeriod = 0)
    (hl : ∀ {y : ℂˣ}, Closed y → D (leftLog y) = 0) : logField ≤ D.constField := by
  have aux {z : ℂ} (hz : Complex.exp z ∈ qbar) (hn : ‖Complex.exp z‖ ≤ 1) : D z = 0 := by
    let x := Units.mk0 _ (Complex.exp_ne_zero z)
    have hx : Closed x := ⟨hz,hn⟩
    have he : Complex.exp (z - leftLog x) = 1 := by
      rw [Complex.exp_sub,leftLog,Complex.exp_log x.ne_zero]
      exact div_self (Complex.exp_ne_zero z)
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
    have e : z-leftLog x = k • tatePeriod := by rw [zsmul_eq_mul];exact hk
    have hh := congrArg D e
    rw [map_sub,hl hx,sub_zero,map_zsmul,ht,smul_zero] at hh
    exact hh
  apply logField_le.mpr
  intro z hz
  apply CDer.mem_constField.mpr
  by_cases hn : ‖Complex.exp z‖ ≤ 1
  · exact aux hz hn
  have he := aux (z:=-z) (by rw [Complex.exp_neg];exact qbar.inv_mem hz)
    (by rw [Complex.exp_neg,norm_inv];exact inv_le_one_of_one_le₀ (lt_of_not_ge hn).le)
  simpa only [map_neg,neg_eq_zero] using he

theorem transcendental_moves {z : ℂ} (hz : Transcendental logField z) :
    ∃ D : CDer, logField ≤ D.constField ∧ D z ≠ 0 := by
  obtain ⟨d,hd⟩ := Fields.exists_derivation (algebraicIndependent_iff_transcendental.mpr hz)
    (fun _ => (1:ℂ))
  refine ⟨d.restrictScalars ℚ,?_,?_⟩
  · intro x hx
    exact d.map_algebraMap (⟨x,hx⟩ : logField)
  · have e : d z = 1 := hd 0
    exact e.trans_ne one_ne_zero

variable {x : ℂˣ} {m : ℕ}

theorem active_of_trans (hx : Closed x) (h : Transcendental logField (series (m+2) (x:ℂ))) :
    Active x m := by
  rw [series_eq_path hx.2 (by omega),show m+2-1=m+1 by omega] at h
  obtain ⟨D,hd,hne⟩ := transcendental_moves h
  have ht := CDer.mem_constField.mp (hd (mem_logField ((mem_logSpace _).mp two_pi_I_mem_logSpace)))
  have hl := CDer.mem_constField.mp (hd (mem_logField ((mem_logSpace _).mp hx.log_mem)))
  refine ⟨D,?_⟩
  rw [velocity_column ht hl,ite_eq_left rfl,standard_zero]
  simpa using hne

section
variable [FreeLine] (hp : PathConjugates)

/- Derivations projected to the high weight also kill all logarithms. -/
include hp in
theorem kill_logs {D F G : CDer}
    (hf : WeightVelocity HGeometric (-2*(m+2:ℤ)) D F)
    (hg : Part (m+2) F G) : logField ≤ G.constField := by
  have h1 : Closed 1 := ⟨qbar.one_mem,by simp⟩
  have ht := hg.tau (h1.geometric hp 1)
  apply log_le ht
  intro y hy
  have e : Dilog.v y G = Dilog.v y F := projection_agrees hf hg _ (hy.geometric hp 2)
  rw [← (Dilog.read_values y G ht).2.1,e,Dilog.shift hf (hy.geometric hp 2),
    ite_eq_right (by simp; omega)]

end

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
  (hp : PathConjugates) (hlog : Exponential.LogAI.{0})

include hp in
theorem active_coordinate (hx : Closed x) (ha : Active x m) :
    ∃ G : CDer, basic (m+1) ≤ G.constField ∧ G (pathLi (m+1) x) ≠ 0 ∧
      ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, j ≠ m+1 → G (pathLi j y) = 0 := by
  obtain ⟨B,hb,hne⟩ := seed hp hx ha
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*((m:ℤ)+2)) B
  obtain ⟨G,hG⟩ := choose_part (m+2) F
  have hf {y} (hy : Closed y) (j : ℕ) :
      G (pathLi j y) = if j=m+1 then B (pathLi j y) else 0 := by
    rw [projection_value hF hG j (hy.geometric hp _),
      project_path hb.tau (hb.log hy) hF j (hy.geometric hp _)]
  refine ⟨G,sup_le ?_ (kill_logs hp hF hG),?_,?_⟩
  · apply cutoff_le (projection_short hG (hF.short_le (by omega)))
      (hG.base_le (by omega) (hG.tau (hx.geometric hp 1)))
    intro y hy n hn
    rw [hf hy,ite_eq_right (by omega)]
  · rwa [hf hx,ite_eq_left rfl]
  · intro y hy j hj
    rw [hf hy,ite_eq_right hj]

include hp hlog in
theorem raised_coordinate (hx : Closed x) (ha : Active x m) (f : Direction) (k : ℕ) :
    ∃ (G : CDer) (c : ℂˣ → ℂ), extended (k+1+m+1) ≤ G.constField ∧ c x ≠ 0 ∧
      ∀ {y : ℂˣ}, Closed y → ∀ j : ℕ, G (pathLi j y) =
        if j=k+1+m+1 then (f.val (leftLog y):ℂ)^(k+1) * c y else 0 := by
  obtain ⟨A,hA⟩ := choose_lower hp hlog f
  obtain ⟨B,hb,hne⟩ := seed hp hx ha
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric
    (-2*((↑(k+1+m:ℕ):ℤ)+2)) (raise A B (k+1))
  obtain ⟨G,hG⟩ := choose_part (k+1+m+2) F
  have hf {y} (hy : Closed y) (j : ℕ) : G (pathLi j y) =
      if j=k+1+m+1 then (f.val (leftLog y):ℂ)^(k+1) * B (pathLi (m+1) y) else 0 := by
    rw [projection_value hF hG j (hy.geometric hp _),
      project_path (raise_zero hA.tau hb.tau _) (hb.log_zero hA hy _) hF j (hy.geometric hp _)]
    split
    · subst j
      exact hb.raised hA hy (k+1)
    · rfl
  refine ⟨G,fun y => B (pathLi (m+1) y),sup_le (sup_le ?_ (kill_logs hp hF hG))
    (project_adjacent hF hG (hb.adjacent hA k)),hne,hf⟩
  apply cutoff_le (projection_short hG (hF.short_le (by omega)))
    (hG.base_le (by omega) (hG.tau (hx.geometric hp 1)))
  intro y hy n hn
  rw [hf hy,ite_eq_right (by omega)]

end Tower
end Polylog.Power
