import CMRelative.ComplexVolume

/-!
# A direct definition with polynomial sign conditions

Compare Sylvain Julien, MathOverflow 405458, and the Left to Solve
statement mo-405458. We use the same three constructors and give the
conversion to the volume filtration. Dimension zero is handled separately.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Geo
open ChowlaMilnor.Fibers
namespace PeriodScaling

inductive SignSet (d : ℕ) : Set (Fin d → ℝ) → Prop where
  | pos (p : MvPolynomial (Fin d) ℝ) (ha : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
      SignSet d {x | 0 < p.eval x}
  | cap {s t} : SignSet d s → SignSet d t → SignSet d (s ∩ t)
  | neg {s} : SignSet d s → SignSet d sᶜ

def RealBound (d : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (m : ℕ) (s : Set (Fin m → ℝ)), 0 < m ∧ m ≤ d ∧ SignSet m s ∧
    MeasurableSet s ∧ volume s < ∞ ∧ (volume s).toReal = |x|

def Bound (d : ℕ) (z : ℂ) : Prop := RealBound d z.re ∧ RealBound d z.im

local instance : SA.QE := SA.QE.assembled
variable {n : ℕ} {s : Set (Fin n → ℝ)} {x : ℝ} {z : ℂ}

theorem SignSet.definable (h : SignSet n s) : SA ∅ (fun y => y ∈ s) := by
  induction h with
  | pos p ha => exact SA.zero.lt (SA.mv_eval p SA.self (fun d => SA.real_alg (ha d)))
  | cap _ _ ih ig => exact ih.and ig
  | neg _ ih => exact ih.not

theorem to_signs (h : SA ∅ (fun y => y ∈ s)) : SignSet n s := by
  suffices aux : ∀ p : (Fin n → ℝ) → Prop, SA.QF (Int.castRingHom ℝ) p → SignSet n {x | p x} from
    aux _ (h.qf_empty _)
  intro p hp
  induction hp with
  | pos f =>
    have he : (fun x => MvPolynomial.eval₂ (Int.castRingHom ℝ) x f) =
        fun x => MvPolynomial.eval x (f.map (Int.castRingHom ℝ)) := by
      funext x
      exact MvPolynomial.eval₂_eq_eval_map (Int.castRingHom ℝ) x f
    simp_rw [congrFun he]
    apply SignSet.pos
    intro i
    have e := MvPolynomial.coeff_map (Int.castRingHom ℝ) f i
    exact (congrArg (IsAlgebraic ℚ) e).mpr (isAlgebraic_intCast (A:=ℝ) _)
  | and _ _ ih ig => exact SignSet.cap ih ig
  | not _ ih => exact SignSet.neg ih

theorem real_bound_succ : RealBound (n+1) x ↔ IntegralIn n x := by
  constructor
  · rintro (rfl|⟨m,S,hm,h,hs,_,hv,he⟩)
    · exact integral_zero _
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hI : IntegralIn p x := integral_iff_volume.mpr ⟨S,hs.definable,hv.ne,he⟩
    exact hI.mono (by omega)
  · intro h
    obtain ⟨S,hS,hf,he⟩ := integral_iff_volume.mp h
    exact .inr ⟨n+1,S,by omega,le_rfl,to_signs hS,hS.qf.measurableSet,lt_top_iff_ne_top.mpr hf,he⟩

theorem bound_succ : Bound (n+1) z ↔ z ∈ semiSpan n := by
  rw [Bound,real_bound_succ,real_bound_succ,parts_iff]

theorem bound_zero : Bound 0 z ↔ z = 0 := by
  simp [Bound,RealBound,Complex.ext_iff]

end PeriodScaling
