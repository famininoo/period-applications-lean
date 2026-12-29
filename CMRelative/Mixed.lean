import CMRelative.Signed
import CMRelative.Wan

/-!
# Joint volume and integration degrees with signed polylogarithms

The exponents can be zero. The constant one has integral dimension
zero and volume degree one. Real polylogarithm arguments can be
positive or negative throughout the open interval.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open ChowlaMilnor.Dimension
open ChowlaMilnor.Hypercube
open Polylog (standard standard_geometric standard_zero)
namespace ChowlaMilnor.Fibers

structure Pure (n : ℕ) (x : ℝ) : Prop where
  presentation : IsRealPeriodIn n x
  graded : Graded n x
  nonzero : x ≠ 0

variable {n k : ℕ} {x y : ℝ}

lemma Pure.one : Pure 0 1 :=
  ⟨Polylog.Power.one_presentation,by rw [Complex.ofReal_one];exact graded_constant isAlgebraic_one,
    one_ne_zero⟩

lemma Pure.mul (hx : Pure n x) (hy : Pure k y) : Pure (n+k) (x*y) :=
  ⟨Polylog.Power.product_presentation hx.presentation hy.presentation,
    by rw [Complex.ofReal_mul];exact hx.graded.mul hy.graded,mul_ne_zero hx.nonzero hy.nonzero⟩

lemma Pure.pow (hx : Pure n x) (p : ℕ) : Pure (p*n) (x^p) :=
  ⟨Polylog.Power.power_presentation hx.presentation p,graded_power hx.graded p,
    pow_ne_zero _ hx.nonzero⟩

lemma pure_prod {I : Type} (s : Finset I) (n : I → ℕ) (x : I → ℝ)
    (h : ∀ i ∈ s, Pure (n i) (x i)) : Pure (∑ i ∈ s, n i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Pure.one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma pure_mzv {s : List ℕ} (hs : Admissible s) : Pure s.sum (mzv s) :=
  ⟨Multiple.mzv_upper hs,Multiple.graded_mzv hs,hs.mzv_pos.ne'⟩

lemma pure_hurwitz {q a : ℕ} [NeZero q] (hn : 2 ≤ n) (ha : 1 ≤ a) (hq : a ≤ q) :
    Pure n (sumReal n q a) := by
  refine ⟨upper hn ha,?_,(sum_pos hn a).ne'⟩
  rw [sum_eq hn hq]
  exact graded_H hn a

lemma pure_polylog {t : ℝ} (ha : IsAlgebraic ℚ t) (ht : |t| < 1) (h0 : t ≠ 0)
    (hn : 1 ≤ n) : Pure n (Polylog.Cube.total t n) := by
  have hne : Polylog.Cube.total t n ≠ 0 := by
    intro e
    have hh := Polylog.Power.signed_cube ht n
    rw [e,mul_zero] at hh
    exact (show 0 < t^2/2 by positivity).not_ge hh
  refine ⟨Polylog.Cube.presented ha ht n,?_,hne⟩
  let x := Units.mk0 (t:ℂ) (Complex.ofReal_ne_zero.mpr h0)
  have hx : ‖(x:ℂ)‖ < 1 := by simpa [x,Complex.norm_real] using ht
  have hq : (x:ℂ) ∈ qbar :=
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algebraMap_iff (R:=ℚ)
      (algebraMap ℝ ℂ).injective).mpr ha)
  let : FreeLine := FreeLine.assembled
  have hgeo := standard_geometric PeriodInputs.paths hq hx.le n
  have hP : (standard x n).P.val (Fin.last n) 0 = Polylog.series n t := by
    rw [standard_zero,Fin.val_last,ite_eq_right (by omega)]
    have hs := Strict.Orbit.open_series hx (n-1)
    rw [Nat.sub_add_cancel hn] at hs
    have eq := (hasSum_nat_add_iff' 1).mpr hs
    simpa [Polylog.series,x,show n ≠ 0 by omega] using eq.tsum_eq.symm
  rw [Polylog.Cube.total_series ht,← hP]
  apply of_period
  exact ⟨.of _,standard x n,hgeo,Fin.last n,by simp,_,MixedTate.TMatrix.col_mem_bet _ 0,rfl⟩

def Exact (n : ℕ) (x : ℝ) : Prop :=
  IsRealPeriodIn n x ∧ (∀ d < n, (x:ℂ) ∉ semiSpan d ∧ ¬IsRealPeriodIn d x) ∧
  CompactVolumeIn (n+1) |x| ∧ Wan x (n+1)

lemma Pure.exact (h : Pure n x) : Exact n x := by
  let : Geo.SA.QE := Geo.SA.QE.assembled
  refine ⟨h.presentation,?_,exact_signed (integral_in h.presentation) h.nonzero h.graded⟩
  intro d hd
  have hh : (x:ℂ) ∉ semiSpan d :=
    fun e => hd.not_ge (semi_lower h.graded (Complex.ofReal_ne_zero.mpr h.nonzero) e)
  exact ⟨hh,fun e => hh (Submodule.subset_span ⟨x,⟨d,le_rfl,integral_in e⟩,rfl⟩)⟩

theorem exact_mixed {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (s : I → List ℕ) (hs : ∀ i, Admissible (s i))
    {m q a : J → ℕ} [∀ j, NeZero (q j)]
    (hm : ∀ j, 2 ≤ m j) (ha : ∀ j, 1 ≤ a j) (hq : ∀ j, a j ≤ q j)
    {l : T → ℕ} (hl : ∀ i, 1 ≤ l i)
    (t : T → ℝ) (ht : ∀ i, IsAlgebraic ℚ (t i))
    (h0 : ∀ i, t i ≠ 0) (h1 : ∀ i, |t i| < 1) (p : T → ℕ) :
    ∃ z : ℝ, (z:ℂ) = (∏ i, (mzv (s i):ℂ)) * (∏ j, H (m j) (q j) (a j)) *
                         (∏ i, (Polylog.series (l i) (t i:ℂ))^(p i)) ∧
      Exact ((∑ i, (s i).sum)+(∑ j, m j)+(∑ i, p i * l i)) z := by
  have e₁ := pure_prod Finset.univ (fun i => (s i).sum) (fun i => mzv (s i))
    (fun i _ => pure_mzv (hs i))
  have e₂ := pure_prod Finset.univ m (fun i => sumReal (m i) (q i) (a i))
    (fun i _ => pure_hurwitz (hm i) (ha i) (hq i))
  have e₃ := pure_prod Finset.univ (fun i => p i * l i)
    (fun i => (Polylog.Cube.total (t i) (l i))^(p i))
    (fun i _ => (pure_polylog (ht i) (h1 i) (h0 i) (hl i)).pow (p i))
  refine ⟨_,?_,((e₁.mul e₂).mul e₃).exact⟩
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_prod,
    Complex.ofReal_prod]
  congr 2
  · exact Finset.prod_congr rfl (fun j _ => sum_eq (hm j) (hq j))
  · funext i
    rw [Complex.ofReal_pow,Polylog.Cube.total_series (h1 i)]

end ChowlaMilnor.Fibers
