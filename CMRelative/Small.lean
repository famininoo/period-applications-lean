import CMRelative.Positive

/-!
# Degrees one and two

For degree two, the statement identifies the precise class of definite
integrals over the line. The integrand is a nonnegative semialgebraic
selection of roots of a single nonzero polynomial over the integers.
As usual one may change the value on the finite exceptional fibers.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.KZ
open MeasureTheory
namespace ChowlaMilnor.Fibers

local instance : SA.QE := SA.QE.assembled
variable {n : ℕ} {x : ℝ}

theorem volume_iff_positive : VolumeIn (n+1) x ↔ PositiveIn n x :=
  ⟨slice_nonnegative,PositiveIn.volume⟩

lemma length_algebraic (h : VolumeIn 1 x) : IsAlgebraic ℚ x := by
  obtain ⟨f,hf,_,rfl⟩ := slice (n:=0) h
  have eq : (∫ y, f y) = f 0 := by
    have hz : volume.real (Set.univ : Set (Space 0)) = 1 := by
      rw [Measure.real,volume_pi,Measure.pi_univ]
      simp
    rw [integral_unique,hz,one_smul]
    exact congrArg f (Subsingleton.elim _ _)
  rw [eq]
  exact SA.const_real_empty_iff.mp (hf.comp (by change SA ∅ (fun _ : Unit => (0:Space 0));sadef))

lemma algebraic_length (h : IsAlgebraic ℚ x) : VolumeIn 1 |x| := by
  have hs : SA.Const ∅ x := SA.const_real_empty_iff.mpr h
  have h0 : volume.real (Set.univ : Set (Space 0)) = 1 := by
    rw [Measure.real,volume_pi,Measure.pi_univ]
    simp
  apply (volume_iff_positive (n:=0)).mpr
  have hf : volume (Set.univ : Set (Space 0)) ≠ ⊤ := by rw [volume_pi,Measure.pi_univ];simp
  refine ⟨fun _ => |x|,?_,?_,fun _ => abs_nonneg _,?_⟩
  · have hh : SA ∅ (fun _ : Space 0 => x) := SA.const hs
    sadef
  · exact integrableOn_univ.mp (integrableOn_const hf)
  rw [integral_const,h0,one_smul]

theorem degree_one_iff : VolumeIn 1 |x| ↔ IsAlgebraic ℚ x := by
  refine ⟨fun hx => ?_,algebraic_length⟩
  have h := length_algebraic hx
  rcases le_total 0 x with h'|h'
  · rwa [abs_of_nonneg h'] at h
  rw [abs_of_nonpos h'] at h
  simpa using h.neg

theorem wan_one_iff : Wan x 1 ↔ x ≠ 0 ∧ IsAlgebraic ℚ x := by
  exact ⟨fun h => ⟨h.1,degree_one_iff.mp h.2.2.1⟩,
    fun h => ⟨h.1,le_rfl,degree_one_iff.mpr h.2,fun _ hn _ => hn⟩⟩

/-- Algebraicity in the sense of an equation over the rational function
field. The choices between different roots are semialgebraic. -/
def AlgebraicGraph (f : Space n → ℝ) : Prop :=
  ∃ P : Polynomial (MvPolynomial (Fin n) ℤ), P ≠ 0 ∧
    ∀ y, P.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) (f y) = 0

lemma equation {f : Space n → ℝ} (hf : SA ∅ f) : AlgebraicGraph f := by
  classical
  let D : Set (Space n) := Set.univ
  let g : D → ℝ := fun x => f x.val
  have hg : SA ∅ g := hf.restrict D
  obtain ⟨T,ht⟩ := hg.polynomial_tests (Int.castRingHom ℝ) (fun _ h => h.elim)
  let U := T.filter (fun p => p ≠ 0)
  refine ⟨∏ p ∈ U, p,Finset.prod_ne_zero_iff.mpr (fun p h => (Finset.mem_filter.mp h).2),?_⟩
  intro y
  obtain ⟨p,hp,hne,he⟩ := ht ⟨y,Set.mem_univ _⟩
  have hpn : p ≠ 0 := by intro h;rw [h,Polynomial.map_zero] at hne;exact hne rfl
  change Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) (f y) (∏ p ∈ U, p) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp,hpn⟩) he

theorem wan_two_iff :
    Wan x 2 ↔ Transcendental ℚ x ∧ ∃ f : Space 1 → ℝ, SA ∅ f ∧ AlgebraicGraph f ∧
      Integrable f ∧ (∀ y, 0 ≤ f y) ∧ (∫ y, f y) = |x| := by
  constructor
  · intro h
    obtain ⟨f,hf,hi,hp,he⟩ := slice_nonnegative (n:=1) h.2.2.1
    exact ⟨fun ha => (by decide : ¬2 ≤ (1:ℕ)) (h.2.2.2 1 le_rfl (algebraic_length ha)),
      f,hf,equation hf,hi,hp,he⟩
  rintro ⟨ht,f,hf,_,hi,hp,he⟩
  refine ⟨ht.ne_zero,by decide,(volume_iff_positive (n:=1)).mpr ⟨f,hf,hi,hp,he⟩,?_⟩
  intro d hd h
  by_contra! e
  have : d=1 := by omega
  subst d
  exact ht (degree_one_iff.mp h)

end ChowlaMilnor.Fibers
