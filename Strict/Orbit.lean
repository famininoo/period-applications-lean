import Poly.Standard
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GeometricDefs
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeStatement
import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open Polylog Matrix
open scoped ComplexConjugate

/-!
# A pole test on the conjugated Hodge cocharacter

A matrix coefficient having a nonzero constant term on this orbit cannot
be divided by a Tate period while staying in the effective period ring.
The assertion below applies to two polylogarithm systems jointly.
-/

namespace Strict.Orbit

def cc : GalC := Complex.conjAe.toRingEquiv

lemma cc_apply (x : ℂ) : cc x = conj x := rfl

lemma conj_twist {I : Type} [DecidableEq I] [Fintype I] (P : GL I ℂ) (i j : I) :
    (twist cc P).val i j = conj (P.val i j) := rfl

lemma twist_grade {I : Type} [DecidableEq I] [Fintype I] (d : I → ℤ) (t : ℂˣ) :
    twist cc (gradeUnit d (twist cc.symm t)) = gradeUnit d t := by
  apply Units.ext
  ext i j
  rw [conj_twist,gradeUnit_val,gradeUnit_val]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq,diagonal_apply_eq,Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val,map_zpow₀]
    congr 1
    exact cc.apply_symm_apply _
  · rw [diagonal_apply_ne _ hij,diagonal_apply_ne _ hij,map_zero]

variable {d : ℕ}

def bridge (ξ : ℂˣ) (d : ℕ) : GL (Fin (d+1)) ℂ :=
  (standard ξ d).P * (twist cc (standard ξ d).P)⁻¹

/-- The ordinary polynomial on the orbit, defined also at t=0. -/
def entryPoly (ξ : ℂˣ) (d : ℕ) (i j : Fin (d+1)) : Polynomial ℂ :=
  ∑ a : Fin (d+1), Polynomial.C ((bridge ξ d).val i a) * Polynomial.X ^ a.val *
    Polynomial.C (conj ((standard ξ d).P.val a j))

lemma transported (ξ : ℂˣ) (d : ℕ) (t : ℂˣ) :
    (standard ξ d).P * (nu (standard ξ d).toSys cc t)⁻¹ =
      bridge ξ d * gradeUnit (standard ξ d).deg t * twist cc (standard ξ d).P := by
  simp only [nu, TMatrix.toSys_T, mul_one, map_inv, twist_mul, twist_inv, twist_grade,
      _root_.mul_inv_rev, inv_inv, bridge, mul_assoc]

lemma eval_entry (ξ : ℂˣ) (d : ℕ) (t : ℂˣ) (i j : Fin (d+1)) :
    (entryPoly ξ d i j).eval (t:ℂ) =
     ((standard ξ d).P * (nu (standard ξ d).toSys cc t)⁻¹).val i j := by
  rw [transported, entryPoly, Polynomial.eval_finsetSum, Units.val_mul, Units.val_mul,
    gradeUnit_val, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, standard_deg, zpow_natCast, Units.val_pow_eq_pow_val, conj_twist]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma eval_zero (ξ : ℂˣ) (d : ℕ) (i j : Fin (d+1)) :
    (entryPoly ξ d i j).eval 0 =
      (bridge ξ d).val i 0 * conj ((standard ξ d).P.val 0 j) := by
  rw [entryPoly, Polynomial.eval_finsetSum, Fin.sum_univ_succ]
  simp

lemma eval_top (ξ : ℂˣ) (d : ℕ) :
    (entryPoly ξ d (Fin.last d) 0).eval 0 = (bridge ξ d).val (Fin.last d) 0 := by
  rw [eval_zero, standard_zero]
  simp

lemma eval_diag_zero (ξ : ℂˣ) (i : Fin (d+1)) (hi : i.val = 1) :
    (entryPoly ξ d i i).eval 0 = 0 := by
  rw [eval_zero, standard_pos _ _ _ _ (by omega)]
  simp [hi]

lemma honest (r : RingDescription) {z : ℂ} (hz : z ∈ periodRing) :
    ∃ m : ℕ, z ∈ integralSpan m := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (r z).mp hz
  refine ⟨max a b,?_⟩
  have re : (z.re : ℂ) ∈ integralSpan (max a b) :=
    Submodule.subset_span ⟨z.re,⟨a,le_max_left _ _,ha⟩,rfl⟩
  have im : (z.im : ℂ) ∈ integralSpan (max a b) :=
    Submodule.subset_span ⟨z.im,⟨b,le_max_right _ _,hb⟩,rfl⟩
  have hi : Complex.I ∈ qbar := Complex.isIntegral_I ℚ
  have h := (integralSpan (max a b)).add_mem re
    ((integralSpan (max a b)).smul_mem (⟨Complex.I,hi⟩ : qbar) im)
  change (z.re:ℂ) + Complex.I * (z.im:ℂ) ∈ _ at h
  rwa [mul_comm Complex.I, Complex.re_add_im] at h

variable {I : Type} [DecidableEq I] [Fintype I]

def get (i j : I) : Poly I := MvPolynomial.X (true,i,j)
def getInv (i j : I) : Poly I := MvPolynomial.X (false,i,j)

lemma read_get (X : HSys I) (g : GL I ℂ) (i j : I) :
    Degree.read X g (get i j) = (X.P * g⁻¹).val i j := by
  rw [Degree.read, get, MvPolynomial.aeval_X, glEntries_true, _root_.mul_inv_rev, inv_inv]

lemma read_inv (X : HSys I) (i j : I) :
    Degree.read X 1 (getInv i j) = (X.P⁻¹).val i j := by
  rw [Degree.read, getInv, MvPolynomial.aeval_X, glEntries_false, one_mul]

def along (X : HSys I) (t : ℂˣ) := Degree.read X (nu X cc t)

lemma nu_allowed (X : HSys I) (t : ℂˣ) : nu X cc t ∈ X.mt id :=
  X.definedOver_mt id cc (.rat cc) (X.T_mem_mt id _)

/-- A relation x·d=y cannot persist through t=0 if the denominator
vanishes there and the numerator does not. -/
theorem pole (deg : DegreeBound) (rd : RingDescription)
    {X : HSys I} (hX : HGeometric X) (x den num : Poly I)
    (rel : Degree.read X 1 (x * den) = Degree.read X 1 num)
    (a b : Polynomial ℂ)
    (ea : ∀ t : ℂˣ, along X t den = a.eval (t:ℂ))
    (eb : ∀ t : ℂˣ, along X t num = b.eval (t:ℂ))
    (ha : a.eval 0 = 0) (hb : b.eval 0 ≠ 0) :
    Degree.read X 1 x ∉ periodRing := by
  intro hm
  obtain ⟨m,hi⟩ := honest rd hm
  obtain ⟨q,_,hq⟩ := Degree.Result.bound deg hX x m hi 1 (one_mem _)
    1 (one_mem _) cc
  simp only [one_mul, mul_one] at hq
  have eq (t : ℂˣ) : (q*a).eval (t:ℂ) = b.eval (t:ℂ) := by
    rw [Polynomial.eval_mul,hq,← ea,← eb]
    exact (map_mul (along X t) x den).symm.trans
      (Degree.Result.generic deg hX _ _ rel _ (nu_allowed X t))
  have e : q*a = b := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.finite_singleton (0:ℂ)).infinite_compl.mono fun z hz =>
        eq (Units.mk0 z hz)
  apply hb
  rw [← e,Polynomial.eval_mul,ha,mul_zero]

end Strict.Orbit
