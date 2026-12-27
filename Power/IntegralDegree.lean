import Low.Period
import Strict.WeightOne
import Poly.Quotient
import Power.Presentation
import PeriodInputs

/-!
# The number of integration variables for the whole open real interval

Taking the identity embedding makes each row homogeneous on the
Hodge cocharacter. Thus a nonzero period of degree n cannot even
belong to the algebraic linear span of integrals in fewer variables.
The cube integral has the sign of the argument, including for negative
arguments. This argument covers the first two weights as well.
-/
noncomputable section

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.Curves
open Strict.Orbit Matrix MeasureTheory
namespace Polylog.Power

theorem ordinary_orbit {I : Type} [DecidableEq I] [Fintype I]
    (p : TMatrix I) (t : ℂˣ) :
    p.P * (nu p.toSys (.refl ℂ) t)⁻¹ = gradeUnit p.deg t * p.P := by
  have h : (RingEquiv.refl ℂ).symm = RingEquiv.refl ℂ := rfl
  rw [nu, twist_refl,h,twist_refl, TMatrix.toSys_T]
  simp [mul_assoc]

theorem polynomial_entry_bound {I : Type} [DecidableEq I] [Fintype I] {p : TMatrix I}
    (hp : HGeometric p.toSys) (i j : I) {n d : ℕ}
    (hn : p.deg i = (n:ℤ)) (hne : p.P.val i j ≠ 0)
    (F : Polynomial qbar) (hm : Polynomial.aeval (p.P.val i j) F ∈ integralSpan d) :
    F.natDegree * n ≤ d := by
  let f := Polynomial.aeval (get i j) F
  have h : Degree.read p.toSys 1 f ∈ integralSpan d := by
    unfold f
    rw [← Polynomial.aeval_algHom_apply,read_get,inv_one,mul_one,TMatrix.toSys_P]
    exact hm
  obtain ⟨q,hq,he⟩ := Degree.Result.bound PeriodInputs.bound hp f d h
    1 (one_mem _) 1 (one_mem _) (.refl ℂ)
  have eq : q = (F.map (algebraMap qbar ℂ)).comp (Polynomial.X^n * Polynomial.C (p.P.val i j)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro z hz
    let t := Units.mk0 z (show z ≠ 0 from hz)
    change q.eval (t:ℂ) = _
    simp only [one_mul,mul_one] at he
    rw [he t,Polynomial.eval_comp,Polynomial.eval_map_algebraMap]
    unfold f
    rw [← Polynomial.aeval_algHom_apply,read_get,TMatrix.toSys_P,ordinary_orbit,
      Units.val_mul,gradeUnit_val,diagonal_mul,hn,zpow_natCast,Units.val_pow_eq_pow_val,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    rfl
  rwa [eq,Polynomial.natDegree_comp,Polynomial.natDegree_map,Polynomial.natDegree_mul_C hne,Polynomial.natDegree_X_pow] at hq

lemma signed_cube {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    t^2/2 ≤ t * Cube.total t n := by
  have m : (∫ _x in Cube.Box n, t^2/2 : ℝ) = t^2/2 := by
    simp [Measure.real,Cube.Box,Real.volume_Icc_pi_toReal]
  rw [Cube.total,← integral_const_mul,← m]
  apply setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
    ((Cube.exp_integrable ht n).const_mul _) measurableSet_Icc
  intro x hx
  have bound : |t * ∏ i, x i| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Cube.prod_bound hx)).trans_lt ht
  obtain ⟨h0,h1⟩ := abs_lt.mp bound
  rw [Cube.expression,← mul_div_assoc,← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

theorem polynomial_degree_lower_bound {t : ℝ} (ha : IsAlgebraic ℚ t)
    (ht : |t| < 1) (h0 : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (F : Polynomial qbar)
    (hm : Polynomial.aeval (series n (t:ℂ)) F ∈ integralSpan d) :
    F.natDegree * n ≤ d := by
  have hne : Cube.total t n ≠ 0 := by
    intro e
    have hh := signed_cube ht n
    rw [e,mul_zero] at hh
    exact (show 0 < t^2/2 by positivity).not_ge hh
  let x := Units.mk0 (t:ℂ) (Complex.ofReal_ne_zero.mpr h0)
  have hx : ‖(x:ℂ)‖ < 1 := by simpa [x,Complex.norm_real] using ht
  have hq : (x:ℂ) ∈ qbar :=
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap_iff (R:=ℚ)
      (algebraMap ℝ ℂ).injective).mpr ha)
  let : FreeLine := FreeLine.assembled
  have hgeo := standard_geometric PeriodInputs.paths hq hx.le n
  have hP : (standard x n).P.val (Fin.last n) 0 = series n t := by
    rw [standard_zero,Fin.val_last,ite_eq_right (by omega)]
    have hs := Strict.Orbit.open_series hx (n-1)
    rw [Nat.sub_add_cancel hn] at hs
    have eq := (hasSum_nat_add_iff' 1).mpr hs
    simpa [series,x,show n ≠ 0 by omega] using eq.tsum_eq.symm
  refine polynomial_entry_bound hgeo (Fin.last n) 0 (by simp) ?_ F ?_
  · rw [hP,← Cube.total_series ht]
    exact Complex.ofReal_ne_zero.mpr hne
  · rwa [hP]

theorem exact_discrete_degree {t : ℝ} (ha : IsAlgebraic ℚ t)
    (ht : |t| < 1) (h0 : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    series n (t:ℂ) ∈ integralSpan d ↔ n ≤ d := by
  constructor
  · intro hm
    have h := polynomial_degree_lower_bound ha ht h0 hn (d:=d) Polynomial.X
      (by rw [Polynomial.aeval_X];exact hm)
    simpa using h
  · intro he
    exact Submodule.subset_span ⟨Cube.total t n,
      ⟨n,he,Cube.presented ha ht n⟩,Cube.total_series ht n⟩

/-- This also rules out any algebraic linear combination of lower-dimensional
integrals. The coefficient field in the span is the field of algebraic numbers. -/
theorem exact_real_dimension {t : ℝ} (ha : IsAlgebraic ℚ t)
    (ht : |t| < 1) (h0 : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℝ, (z:ℂ) = series n t ∧ IsRealPeriodIn n z ∧
      ∀ r < n, (z:ℂ) ∉ integralSpan r ∧ ¬IsRealPeriodIn r z := by
  obtain ⟨z,ez,hz⟩ := Cube.series_presented ha ht n
  refine ⟨z,ez,hz,fun r hr => ?_⟩
  have h : (z:ℂ) ∉ integralSpan r := by
    rw [ez,exact_discrete_degree ha ht h0 hn]
    exact hr.not_ge
  exact ⟨h,fun hy => h (Submodule.subset_span ⟨z,⟨r,le_rfl,hy⟩,rfl⟩)⟩

section
open Geo MvPolynomial

/-- Fubini with separate blocks gives an exact upper bound on dimension. -/
theorem product_presentation {m n : ℕ} {u v : ℝ}
    (hu : IsRealPeriodIn m u) (hv : IsRealPeriodIn n v) :
    IsRealPeriodIn (m+n) (u*v) := by
  let : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  let a : Fin m → Fin (m+n) := Fin.castAdd n
  let b : Fin n → Fin (m+n) := Fin.natAdd m
  let S := {x : KZ.Space (m+n) | x ∘ a ∈ p.domain ∧ x ∘ b ∈ q.domain}
  have hS : SA ∅ (fun x => x ∈ S) := by
    have h₁ := p.sa_domain
    have h₂ := q.sa_domain
    unfold S
    simp only [Set.mem_ofPred_eq]
    exact (h₁.comp (SA.pi (fun i => SA.self.app _))).and
      (h₂.comp (SA.pi (fun i => SA.self.app _)))
  let R := rename a p.numerator * rename b q.numerator
  let T := rename a p.denominator * rename b q.denominator
  obtain ⟨P,hP,ht,hb⟩ := exists_presentation (s:=S)
    (hS.qf_empty (algebraMap realAlg ℝ)) R T
  have ne : T ≠ 0 := by
    apply mul_ne_zero
    · exact (map_ne_zero_iff _ (rename_injective a (Fin.castAdd_injective _ _))).mpr hp.1
    · exact (map_ne_zero_iff _ (rename_injective b (Fin.natAdd_injective _ _))).mpr hq.1
  let f (z : KZ.Space m × KZ.Space n) := p.total z.1 * q.total z.2
  have heq : P.total = f ∘ splitCoords m n := by
    funext x
    change P.total x = p.total (x ∘ a) * q.total (x ∘ b)
    simp only [Presentation.total,hP]
    by_cases h₁ : x ∘ a ∈ p.domain <;> by_cases h₂ : x ∘ b ∈ q.domain <;>
      simp [Set.indicator,S,h₁,h₂]
    simp only [Presentation.integrand,ht,hb,R,T,map_mul,aeval_rename,div_mul_div_comm]
  have h1 := (p.valid_total.mp hp).2
  have h2 := (q.valid_total.mp hq).2
  refine ⟨P,P.valid_total.mpr ⟨hb.symm ▸ ne,?_⟩,?_⟩
  · rw [heq]
    exact ((splitCoords_mp m n).integrable_comp_emb (splitCoords m n).measurableEmbedding).mpr
      (h1.mul_prod h2)
  · rw [← P.integral_total,heq]
    exact ((splitCoords_mp m n).integral_comp (splitCoords m n).measurableEmbedding f).trans
      ((integral_prod_mul p.total q.total).trans (by rw [p.integral_total,q.integral_total]))

end

theorem one_presentation : IsRealPeriodIn 0 1 := by
  let P : Presentation 0 := { Cube.presentation 0 0 with numerator := 1, denominator := 1 }
  have he : P.integrand = fun _ => 1 := by
    funext x
    simp [Presentation.integrand,P]
  have hd : P.domain = Cube.Box 0 := Cube.domain 0 0
  refine ⟨P,⟨one_ne_zero,?_⟩,?_⟩
  · rw [he,hd]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  · rw [Presentation.value,he,hd]
    simp [Measure.real,Cube.Box,Real.volume_Icc_pi_toReal]

theorem power_presentation {z : ℝ} {n : ℕ} (hz : IsRealPeriodIn n z) (k : ℕ) :
    IsRealPeriodIn (k*n) (z^k) := by
  induction k with
  | zero => rw [zero_mul,pow_zero]; exact one_presentation
  | succ k ih => rw [Nat.succ_mul,pow_succ];exact product_presentation ih hz

/-- A sharp formula, in every positive weight and for either sign, for
the least dimension in the algebraic linear span of real integral values. -/
theorem polynomial_span_degree {t : ℝ} (ha : IsAlgebraic ℚ t)
    (ht : |t| < 1) (h0 : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (F : Polynomial qbar) :
    Polynomial.aeval (series n (t:ℂ)) F ∈ integralSpan d ↔ F.natDegree * n ≤ d := by
  refine ⟨polynomial_degree_lower_bound ha ht h0 hn F,fun hd => ?_⟩
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ (fun i hi => (integralSpan d).smul_mem _ ?_)
  have hi' : i ≤ F.natDegree := by have := Finset.mem_range.mp hi;omega
  refine Submodule.subset_span ⟨Cube.total t n ^ i,⟨i*n,(Nat.mul_le_mul_right n hi').trans hd,
    power_presentation (Cube.presented ha ht n) i⟩,?_⟩
  rw [Complex.ofReal_pow,Cube.total_series ht]

/-- In particular, a power attains its minimum by a single integral. -/
theorem exact_power_dimension {t : ℝ} (ha : IsAlgebraic ℚ t)
    (ht : |t| < 1) (h0 : t ≠ 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ z : ℝ, (z:ℂ) = (series n (t:ℂ))^k ∧ IsRealPeriodIn (k*n) z ∧
      ∀ d < k*n, ¬IsRealPeriodIn d z := by
  have h : ((Cube.total t n ^ k:ℝ):ℂ) = (series n (t:ℂ))^k := by
    rw [Complex.ofReal_pow,Cube.total_series ht]
  refine ⟨_,h,power_presentation (Cube.presented ha ht n) k,?_⟩
  intro d hd hw
  have hm := polynomial_degree_lower_bound ha ht h0 hn (d:=d) (Polynomial.X^k) (by
    rw [map_pow,Polynomial.aeval_X,←h]
    exact Submodule.subset_span ⟨_,⟨d,le_rfl,hw⟩,rfl⟩)
  rw [Polynomial.natDegree_X_pow] at hm
  exact hd.not_ge hm

end Polylog.Power
