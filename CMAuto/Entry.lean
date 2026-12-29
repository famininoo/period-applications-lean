import CMRelative.ComplexVolume
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CellReverse

/-!
# The dimension bound on entries of inverse period matrices

This is a dimensional refinement of the smooth affine case of
OpenAI's MumfordTate.KZ.CellReverse (openai/math 0364b3e06d1c,
Apache 2.0). We use the identity map of a suitable cell. The total
degree is zero, so the simplex degree equals the negative of the
cell degree and is bounded by the original integration dimension.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open ChowlaMilnor.Fibers
namespace ChowlaMilnor.Automorphisms

open Set MeasureTheory Cell AlgebraicGeometry Betti Geo Effective Effective.NForms
open Analytic Simplicial CategoryTheory

local instance : SA.QE := SA.QE.assembled
local instance : Geo.Comparison := Geo.Comparison.assembled
local instance : Cell.HBFinite := Cell.HBFinite.assembled
local instance : Cell.Frames.PeriodBC := Cell.Frames.PeriodBC.assembled

variable {n d : ℕ}

lemma semi_integral {f : Space n → ℂ} (hf : SA ∅ f) (hi : Integrable f) (hn : n ≤ d) :
    (∫ y, f y) ∈ semiSpan d := by
  apply parts_iff.mpr
  constructor
  · exact IntegralIn.mono (n:=n) ⟨_,hf.re,hi.re,integral_re hi⟩ hn
  · exact IntegralIn.mono (n:=n) ⟨_,hf.im,hi.im,integral_im hi⟩ hn

lemma simplex_entry {X : SchFT ℚ} {σ : ℚ →+* ℂ} [IsAffine X.X]
    {s : C(simplex n, X.pt (Sp.pt σ))} (hs : NashSimplex ∅ s) (a : (cx X).E (n : ℤ))
    (hn : n ≤ d) :
    Form.integrate (⟨s, hs.smooth⟩ : (smoothSing (X.pt (Sp.pt σ))) _⦋n⦌)
      (asForm σ a) ∈ semiSpan d := by
  obtain ⟨l, hl, rfl⟩ := NForms.mk_surj X a
  obtain ⟨f, hf, he⟩ := hs
  obtain ⟨hv, he⟩ := he.viaBary_spec
  rw [integrate_asForm_mk σ (viaBary f) l hl _ hv he,
      ← integral_indicator (measurableSet_ordered n)]
  refine semi_integral ?_ ((integrable_indicator_iff (measurableSet_ordered n)).mpr
    (integrableOn_integrand σ _ l hl hv)) hn
  classical
  exact sa_ordered.ite (sa_integrand (hf.comp (SA.pi fun i => (sa_bary.app i).ofReal)) _) SA.zero

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm

theorem entry {s : ℚ →+* ℂ} {X : Cell (SchFT ℚ)} (h : Suitable d X)
    (r : X.Frames s 0 (Fin n)) (a b : Fin n) : r.period⁻¹ a b ∈ semiSpan d := by
  have hs : SA.Const ∅ (Sp.pt s) := SA.sp_pt_const fun q =>
    SA.complex_alg (by simpa using isAlgebraic_ratCast (R:=ℚ) (A:=ℂ) q)
  have ha : ∀ i, IsAffine (X.X i).X := h.affine
  have hm : ∀ i, Smooth (X.X i).π := by
    intro i
    obtain ⟨k,_,_,hk⟩ := h.dimension i
    exact SmoothOfRelativeDimension.smooth k _
  have inj : Function.Injective (pullB (Sp.pt s) ℚ 0 (𝟙 X)) := by
    have eq : ∀ u, pullB (Sp.pt s) ℚ 0 (𝟙 X) u = u :=
      fun u => DFunLike.congr_fun (pullS_id (SFT.anFunctor (Sp.pt s)) ℚ 0) u
    intro u v he
    rwa [eq,eq] at he
  obtain ⟨c,hc⟩ := PeriodFormula.exists_valid hs hm (𝟙 X) inj r.b a
  obtain ⟨w,hw⟩ := (X.fromForms_bijective s hm ha 0).2 (pullD 0 (𝟙 X) (r.d b))
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj w
  rw [Frames.period_inv_apply,Frames.bcBasis,hc.formula hm _ hz hw.symm]
  refine Submodule.sum_mem _ fun g _ => ?_
  have hd : g.q ≤ d := by
    have hdeg := g.h
    have := h.ge g.i
    omega
  let : IsAffine (X.X g.i).X := ha _
  rw [← Rat.smul_def]
  exact ((semiSpan d).restrictScalars ℚ).smul_mem _ (simplex_entry g.s.property _ hd)

end ChowlaMilnor.Automorphisms
