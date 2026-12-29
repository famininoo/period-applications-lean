import CMRelative.Transport
import CMRelative.Primitive
import Poly.Orbit

/-!
# Twisted two-step orbits of cyclotomic polylogarithms

Fix an automorphism fixing π and the algebraic numbers. An extension
period z of weight k then specializes to z + (t^k-1) σ(z).
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open Matrix
namespace ChowlaMilnor.Transport

variable {σ : GalC} {t z w : ℂ} {k q : ℕ}

def Shift (σ : GalC) (t : ℂ) (k : ℕ) (z : ℂ) : Prop :=
  At σ t z (z + (t^k - 1) * σ z)

lemma Shift.scale (h : Shift σ t k z) (ha : w ∈ qbar) (hw : σ w = w) :
    Shift σ t k (w*z) := by
  unfold Shift
  rw [map_mul,hw,mul_left_comm (t^k-1),← mul_add]
  exact (fixed ha).mul h

lemma Shift.sum {I : Type} (s : Finset I) {x : I → ℂ}
    (h : ∀ i ∈ s, Shift σ t k (x i)) : Shift σ t k (∑ i ∈ s, x i) := by
  unfold Shift
  rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact At.sum s (fun i hi => h i hi)

lemma transposed {I : Type} [DecidableEq I] [Fintype I]
    (p : TMatrix I) (u : ℂˣ) :
    p.P * (nu p.toSys σ u)⁻¹ = Polylog.move p σ u := by
  simp only [nu, TMatrix.toSys_T,mul_one,map_inv,twist_mul,twist_inv,Polylog.twist_grade,
    twist_twist_symm,_root_.mul_inv_rev,inv_inv,Polylog.move,mul_assoc]

lemma step_value (d : ℕ) (z : ℂ) (hσ : σ tatePeriod = tatePeriod) (u : ℂˣ) :
    ((TMatrix.step d z).P * (nu (TMatrix.step d z).toSys σ u)⁻¹).val 0 1 =
      z + ((u:ℂ)^(d+1) - 1) * σ z := by
  let a := tatePeriod^(d+1)
  have ha : a ≠ 0 := pow_ne_zero _ tatePeriod_ne_zero
  have ea : σ a = a := by unfold a;rw [map_pow,hσ]
  have he : ((TMatrix.step d z).P⁻¹).val = !![a⁻¹,-z*a⁻¹; 0,1] := by
    have hmul : !![a⁻¹,-z*a⁻¹; 0,1] * (TMatrix.step d z).P.val = 1 := by
      change _ * !![a,z; 0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
      ring
    rw [← one_mul ((TMatrix.step d z).P⁻¹).val, ← hmul, mul_assoc, Units.mul_inv, mul_one]
  rw [transposed,Polylog.move_expansion,Fin.sum_univ_two,he,
    show (TMatrix.step d z).P.val = !![a,z; 0,1] from rfl]
  simp [TMatrix.step_deg,Matrix.mul_apply,Fin.sum_univ_two,ea,ha,
    zpow_add₀ (Units.ne_zero _),pow_succ]
  field_simp
  ring

theorem step_shift {d : ℕ} {z : ℂ} (hσ : σ tatePeriod = tatePeriod)
    (hg : HGeometric (TMatrix.step d z).toSys) : Shift σ t (d+1) z := by
  let F : Polynomial ℂ := .C z + (Polynomial.X^(d+1)-1) * Polynomial.C (σ z)
  refine ⟨.of (Fin 2),(TMatrix.step d z).toSys,hg,Strict.Orbit.get 0 1,?_,F,?_,?_⟩
  · rw [Strict.Orbit.read_get,inv_one,mul_one]
    rfl
  · intro u
    rw [Strict.Orbit.read_get,TMatrix.toSys_P,step_value d z hσ]
    simp [F]
  · simp [F]

theorem expo_shift [NeZero q] (hk : 2 ≤ k) (hσ : σ tatePeriod = tatePeriod) (j : ZMod q) :
    Shift σ t k (expo k j) := by
  let : FreeLine := FreeLine.assembled
  have h := Paths.pathLi_match PeriodInputs.paths (σ:=.refl ℂ) (ξ:=Relative.z j)
    (η:=Relative.z j) rfl (Relative.z_mem j) (Relative.z_order j) (k-1)
  have e := step_shift (t:=t) hσ h.fst
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega),Relative.path_eq hk] at e
  exact e

theorem tate (σ : GalC) (t : ℂ) : At σ t tatePeriod (t*tatePeriod) := by
  let : ArchTateTheory := ArchTateTheory.assembled
  refine ⟨.of Unit,(TMatrix.tate 1).toSys,?_,Strict.Orbit.get () (),?_,
    Polynomial.X * Polynomial.C tatePeriod,?_,?_⟩
  · rw [TMatrix.tate_one_toSys]
    exact geometric_hTate
  · rw [Strict.Orbit.read_get,inv_one,mul_one,TMatrix.toSys_P,TMatrix.tate_P_apply,zpow_one]
  · intro u
    rw [Strict.Orbit.read_get,TMatrix.toSys_P,transposed,Polylog.move_expansion,
      Fintype.sum_unique]
    simp only [TMatrix.tate_deg,zpow_one,Matrix.mul_apply,Fintype.sum_unique,Matrix.map_apply]
    rw [(TMatrix.tate 1).triangular_inv _ _ le_rfl]
    simp [tatePeriod_ne_zero]
    field_simp
  · rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]

end ChowlaMilnor.Transport
