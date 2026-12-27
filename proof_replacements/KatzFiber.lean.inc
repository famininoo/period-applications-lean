/- Modified for bounded-memory proof checking. OpenAI math 0364b3e06d1c, Apache-2.0. See PATCHES.md. -/
/- The transport is factored through general identities for evaluated diagrams. -/
private lemma coh_apply_heq {A A' B B' : Jᵒᵖ ⥤ Cx} {f : Cx.NatX A B}
    {g : Cx.NatX A' B'} (hA : A = A') (hB : B = B') (h : HEq f g)
    {x : (W.coh A).H i} {y : (W.coh A').H i} (hxy : HEq x y) :
    HEq ((W.cohNat f).H i x) ((W.cohNat g).H i y) := by
  subst A' B'
  cases h
  cases hxy
  rfl

private lemma eq_target {I : Type*} [Category* I] (T : I ⥤ DiffSpace) (Z : J ⥤ I) :
    (Z.op ⋙ DiffSpace.derived.eval T) = (DiffSpace.deRham.coeffs (Z ⋙ T)).Rsections :=
  (DiffSpace.derived.eval_reindex T Z).symm.trans (DiffSpace.deRham.hyper_eval _)

private lemma eq_nat {I : Type*} [Category* I] {P Q : I ⥤ DiffSpace}
    (η : Q ⟶ P) (Z : J ⥤ I) :
    HEq ((DiffSpace.derived.nat η).whisker Z.op)
      ((DiffSpace.deRham.nat (Functor.whiskerLeft Z η)).rg) :=
  (heq_of_eq (DiffSpace.derived.nat_reindex η Z).symm).trans
    (heq_of_eq (DiffSpace.deRham.hyper_nat (Functor.whiskerLeft Z η)))

private lemma eq_betti {I : Type*} [Category* I] {P : I ⥤ DiffSpace}
    (s : DiffSpace.Scalars P ℂ) (Z : J ⥤ I) :
    HEq (s.augment.whisker Z.op)
      ((s.reindex Z).over.constMap.single.rg) :=
  (heq_of_eq (s.augment_reindex Z).symm).trans
    (heq_of_eq ((s.reindex Z).augment_eq))

private lemma eq_analytic :
    Y.op ⋙ Hol κ = (fc κ Y).cx.Rsections :=
  eq_target (holSpaces κ) Y

private lemma eq_algebraic :
    Y.op ⋙ N K = (forms (alg Y)).cx.Rsections :=
  eq_target (naiveSpaces K) Y

private lemma eq_constant :
    Y.op ⋙ ((SFT.anFunctor (Sp.pt κ)).op ⋙ Betti.sheafTheory ℂ) =
    (Coeffs.const (topSites.pre (an κ Y)) (Cx.single 0 ℂ)).Rsections := by
  rfl

private lemma hcoeff_heq {T : LogSch} (F : J ⥤ LogFam T) {R : Type} [CommRing R]
    (α : R →+* T.X.𝒪.Sections) (x : hcell F W i) :
    HEq x (hcoeff F α W i x) := by rfl

private lemma heq_dR :
    HEq ((NtoHol κ).whisker Y.op) (arrow κ Y).cx.rg :=
  eq_nat (compareSpaces κ) Y

private lemma heq_apply_d (x : hcell (alg Y) W i) :
    HEq ((W.cohNat ((NtoHol κ).whisker Y.op)).H i x) (compare κ Y W i x) := by
  refine HEq.trans ?_ (heq_of_eq (compare_apply κ Y W i x).symm)
  apply coh_apply_heq W i (hA:=eq_algebraic Y) (hB:=eq_analytic κ Y)
  · exact heq_dR κ Y
  · exact hcoeff_heq W i (alg Y) (LogSch.spScalars K) x

private lemma heq_apply_b (z : W.HSh (an κ Y) ℂ i) :
    HEq ((W.cohNat ((toHol κ).whisker Y.op)).H i z) (betti κ Y W i z) := by
  refine HEq.trans ?_ (heq_of_eq
    (DFunLike.congr_fun (Coeffs.Hom.hcell_arrow (c κ Y).single W i) z).symm)
  apply coh_apply_heq W i (hA:=eq_constant κ Y) (hB:=eq_analytic κ Y)
  · exact eq_betti (holScalars κ) Y
  · rfl

set_option maxHeartbeats 800000 in
private lemma bridge (x : hcell (alg Y) W i) (z : W.HSh (an κ Y) ℂ i)
    (h : compare κ Y W i x = betti κ Y W i z) :
    (W.cohNat ((NtoHol κ).whisker Y.op)).H i x =
      (W.cohNat ((toHol κ).whisker Y.op)).H i z :=
  eq_of_heq ((heq_apply_d κ Y W i x).trans
    ((heq_of_eq h).trans (heq_apply_b κ Y W i z).symm))
