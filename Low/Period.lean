import Low.Semialgebraic
import Low.Layer
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF

/-!
# The dimension-preserving effective period bound

For every integer polynomial in n ≥ 1 variables, π^(n−1) times its
logarithmic Mahler measure is given by one absolutely convergent
Kontsevich–Zagier integral in exactly n real variables. The numerator is
one. The domain is given by the signed logarithmic strip over the graph
of the specialized ordinary Mahler measure.
-/

noncomputable section
namespace Boyd.Low

open MeasureTheory Real MvPolynomial Set
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo

variable {n : ℕ}

def region (P : MvPolynomial (Fin (n+1)) ℤ) : Set (ℝ × Space n) :=
  {p | p.1 ∈ strip (ordinate P p.2)}

def flat (n : ℕ) : Space (n+1) ≃ᵐ ℝ × Space n := (separate n).symm

lemma flat_mp (n : ℕ) :
    MeasurePreserving (flat n) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

lemma flat_eval (x : Space (n+1)) : flat n x = (x 0,fun i : Fin n => x i.succ) := by
  simp [flat,separate,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv]
  rfl

lemma sa_region (P : MvPolynomial (Fin (n+1)) ℤ) :
    SA ∅ (fun x => x ∈ flat n ⁻¹' region P) := by
  have ho := sa_ordinate P
  simp only [Set.mem_preimage, region, mem_ofPred_eq, strip, flat_eval]
  sadef

def denominator (n : ℕ) : MvPolynomial (Fin (n+1)) KZ.realAlg :=
  X 0 * ∏ i : Fin n, (1 + (X i.succ)^2)

lemma denominator_ne (n : ℕ) : denominator n ≠ 0 := by
  apply mul_ne_zero (MvPolynomial.X_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have h := congrArg (eval (fun _ : Fin (n+1) => (0:KZ.realAlg))) hi
  simp at h

lemma integrand (T : KZ.Presentation (n+1))
    (ht : T.numerator = 1) (hb : T.denominator = denominator n) (x : Space (n+1)) :
    T.integrand x = weight (flat n x).2 * (flat n x).1⁻¹ := by
  rw [KZ.Presentation.integrand,ht,hb,denominator,flat_eval]
  simp [weight, map_prod, Finset.prod_inv_distrib, mul_inv_rev]

lemma indicator_integrand (P : MvPolynomial (Fin (n+1)) ℤ)
    (T : KZ.Presentation (n+1)) (ht : T.numerator = 1)
    (hb : T.denominator = denominator n) :
    (flat n ⁻¹' region P).indicator T.integrand =
      (fun p : ℝ × Space n => weight p.2 * layer (ordinate P p.2) p.1) ∘ flat n := by
  funext x
  rw [Function.comp_apply,layer]
  by_cases h : x ∈ flat n ⁻¹' region P
  · rw [indicator_of_mem h, indicator_of_mem
      (show (flat n x).1 ∈ strip (ordinate P (flat n x).2) from h), integrand T ht hb]
  · rw [indicator_of_notMem h, indicator_of_notMem
      (show (flat n x).1 ∉ strip (ordinate P (flat n x).2) from h), mul_zero]

theorem period_succ [SA.QE] (P : MvPolynomial (Fin (n+1)) ℤ) :
    KZ.IsRealPeriodIn (n+1) (π^n * logMahlerMeasure (P.map (Int.castRingHom ℂ))) := by
  have sa := sa_region P
  have qf := sa.qf_empty (algebraMap KZ.realAlg ℝ)
  have hms : MeasurableSet (flat n ⁻¹' region P) := qf.measurableSet
  have hm : MeasurableSet (region P) := (flat n).measurableSet_preimage.mp hms
  obtain ⟨h,e⟩ := rational_jensen P
  have hw : Measurable (weight (n := n)) := by
    unfold weight
    fun_prop
  obtain ⟨hi,he⟩ := integrate_layer (ordinate P) weight
    (fun x => Polynomial.mahlerMeasure_nonneg _) h hm hw
  obtain ⟨T,hT,ht,hb⟩ := KZ.exists_presentation (s := flat n ⁻¹' region P)
    qf 1 (denominator n)
  have eq := indicator_integrand P T ht hb
  refine ⟨T,⟨by rw [hb]; exact denominator_ne n,?_⟩,?_⟩
  · rw [hT, ← integrable_indicator_iff hms, eq,
      (flat_mp n).integrable_comp_emb (flat n).measurableEmbedding]
    exact hi
  · rw [KZ.Presentation.value,hT, ← integral_indicator hms,eq,e]
    exact ((flat_mp n).integral_comp (flat n).measurableEmbedding _).trans he

/-- The input uses exactly the original Formal Conjectures definition. -/
theorem period_in (hn : 1 ≤ n) (P : MvPolynomial (Fin n) ℤ) :
    KZ.IsRealPeriodIn n (π^(n-1) * logMahlerMeasure (P.map (Int.castRingHom ℂ))) := by
  let _ : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  cases n with
  | zero => omega
  | succ n => exact period_succ P

theorem period_mem (hn : 1 ≤ n) (P : MvPolynomial (Fin n) ℤ) :
    ((π^(n-1) * logMahlerMeasure (P.map (Int.castRingHom ℂ)) : ℝ) : ℂ) ∈ KZ.periodRing :=
  KZ.IsRealPeriod.mem ⟨n,period_in hn P⟩

end Boyd.Low
