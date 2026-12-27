/- Modified for bounded-memory proof checking. OpenAI math 0364b3e06d1c, Apache-2.0. See PATCHES.md. -/
module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q

private theorem outcome_transport {J : Type*} [Category* J] {I : Integrator J}
    {A A' H H' B B' : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    {l : Cx.NatX A H} {l' : Cx.NatX A' H'}
    {inc : ∀ p, Cx.NatX (F p) A} {inc' : ∀ p, Cx.NatX (F' p) A'}
    {co : Cx.NatX B H} {co' : Cx.NatX B' H'}
    {c : Cx.NatX B B} {c' : Cx.NatX B' B'}
    {t : FilTest B} {t' : FilTest B'}
    (h : Outcome I l inc co c t)
    (eA : A = A') (eH : H = H') (eB : B = B') (eF : ∀ p, F p = F' p)
    (el : HEq l l') (ei : ∀ p, HEq (inc p) (inc' p))
    (eco : HEq co co') (ec : HEq c c') (et : HEq t t') :
    Outcome I l' inc' co' c' t' := by
  have e : F = F' := funext eF
  subst A' H' B' F'
  cases el
  cases eco
  cases ec
  cases et
  have ee : inc = inc' := funext fun p => eq_of_heq (ei p)
  subst inc'
  exact h

private lemma mixed_pre {I J : Type*} [Category* I] [Category* J]
    (T : DiffSpace.SheafTheory) (P : I ⥤ DiffSpace) (G : J ⥤ I) :
    (T.coeffs (G ⋙ P)).Rsections = G.op ⋙ T.hyper.eval P :=
  (T.hyper_eval (G ⋙ P)).symm.trans (T.hyper.eval_reindex P G)

private lemma mixed_nat {J : Type*} [Category* J] (T : DiffSpace.SheafTheory)
    {P Q : J ⥤ DiffSpace} (η : P ⟶ Q) :
    HEq (T.nat η).rg (T.hyper.nat η) :=
  (heq_of_eq (T.hyper_nat η)).symm

private lemma mixed_cut {J : Type*} [Category* J] (T : DiffSpace.SheafTheory)
    (P : J ⥤ DiffSpace) (p : ℤ) :
    ((T.coeffs P).cut p).cx.Rsections = (T.cut p).sh.hyper.eval P :=
  ((T.cut p).sh.hyper_eval P).symm

private lemma mixed_inc {J : Type*} [Category* J] (T : DiffSpace.SheafTheory)
    (P : J ⥤ DiffSpace) (p : ℤ) :
    HEq ((T.coeffs P).cut p).ι.rg ((T.cut p).ι.hyper.eval P) :=
  (heq_of_eq ((T.cut p).ι.hyper_eval P)).symm

private lemma mixed_aug {I J : Type*} [Category* I] [Category* J]
    {X : I ⥤ DiffSpace} (a : DiffSpace.Scalars X ℂ) (G : J ⥤ I) :
    HEq (a.reindex G).over.constMap.single.rg (a.augment.whisker G.op) :=
  (heq_of_eq (a.reindex G).augment_eq).symm.trans
    (heq_of_eq (a.augment_reindex G))

variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

omit [LogPurity] in
private lemma co_rg : HEq (co s).rg (restrictMap (toHol s)) :=
  mixed_aug (holScalars s) (SnPair.openF (Sp K))

omit [LogPurity] in
private lemma c_rg : HEq (c s).rg (restrictMap (conjugate s)) :=
  heq_of_eq (Coeffs.Hom.rg_pre
    (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom))
    (SnPair.openF (Sp K)))

omit [LogPurity] in
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

set_option maxHeartbeats 850000 in
theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) := by
  refine outcome_transport (raw s I) ?_ ?_ ?_ ?_ ?_ ?_ (co_rg s) (c_rg s) ?_
  · exact (deRham.hyper_eval (logHolSpaces s)).symm
  · exact mixed_pre deRham (holSpaces s) (SnPair.openF (Sp K))
  · exact Coeffs.Rsections_pre ((anSites s).constants ℂ) (SnPair.openF (Sp K))
  · exact mixed_cut deRham (logHolSpaces s)
  · exact mixed_nat deRham (spacesOpenHol s)
  · exact mixed_inc deRham (logHolSpaces s)
  · exact heq_of_eq (weight_test s)

end OAI.NumberTheory.Transcendence.Geo.MixedLog
