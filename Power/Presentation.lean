import Power.Cube

/-!
# A Kontsevich–Zagier presentation with exactly n integration variables
-/

noncomputable section
open OAI.NumberTheory.Transcendence.KZ
open MeasureTheory Set MvPolynomial
namespace Polylog.Cube

def presentation (t : realAlg) (n : ℕ) : Presentation n where
  region := [List.ofFn (fun i : Fin n => (-X i,false)) ++
    List.ofFn (fun i : Fin n => (X i - 1,false))]
  numerator := C t
  denominator := 1-C t * ∏ i : Fin n, X i

theorem domain (t : realAlg) (n : ℕ) : (presentation t n).domain = Box n := by
  ext x
  simp only [Presentation.domain,presentation,Set.mem_ofPred_eq,List.mem_singleton,
    exists_eq_left,List.mem_append,List.mem_ofFn]
  constructor
  · intro h
    constructor
    · intro i
      have e := h _ (Or.inl ⟨i,rfl⟩)
      simpa using e
    · intro i
      have e := h _ (Or.inr ⟨i,rfl⟩)
      simpa [sub_nonpos] using e
  · intro h q hq
    rcases hq with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa using h.1 i
    · simpa [sub_nonpos] using h.2 i

theorem integrand (t : realAlg) (n : ℕ) :
    (presentation t n).integrand = (expression (t:ℝ) (n:=n)) := by
  funext x
  simp only [Presentation.integrand,presentation,aeval_C,map_sub,map_one,map_mul,
    map_prod,aeval_X,expression]
  rfl

theorem valid (t : realAlg) (ht : |(t:ℝ)| < 1) (n : ℕ) :
    (presentation t n).Valid := by
  constructor
  · intro he
    have e := congrArg (aeval (fun _ : Fin n => (1:ℝ))) he
    have h : 1-(t:ℝ) = 0 := by
      simpa only [presentation,map_sub,map_one,map_mul,aeval_C,map_prod,aeval_X,
        Finset.prod_const_one,mul_one,map_zero] using! e
    exact ((le_abs_self _).trans_lt ht).ne' (sub_eq_zero.mp h)
  · rw [integrand,domain]
    exact exp_integrable ht n

theorem presented {t : ℝ} (ha : IsAlgebraic ℚ t) (ht : |t| < 1) (n : ℕ) :
    IsRealPeriodIn n (total t n) := by
  let u : realAlg := ⟨t,mem_algebraicClosure_iff.mpr ha⟩
  refine ⟨presentation u n,valid u ht n,?_⟩
  rw [Presentation.value,domain,integrand]
  rfl

theorem series_presented {t : ℝ} (ha : IsAlgebraic ℚ t) (ht : |t| < 1) (n : ℕ) :
    ∃ u : ℝ, (u:ℂ) = Polylog.series n t ∧ IsRealPeriodIn n u :=
  ⟨total t n,total_series ht n,presented ha ht n⟩

end Polylog.Cube
