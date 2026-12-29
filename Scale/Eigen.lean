import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Multiplying the generalized eigenspaces of a derivation

No global finite-dimensionality assumption is needed.
-/
noncomputable section
namespace PeriodScaling
open Module

variable {K A : Type} [Field K] [Field A] [Algebra K A]

def ProductRule (D : End K A) : Prop :=
  ∀ x y, D (x*y) = D x * y + x * D y

variable {D : End K A} {a b : K} {x y : A}

theorem step (h : ProductRule D) (a b : K) (x y : A) :
    (D - (a+b) • 1 : End K A) (x*y) =
      ((D - a • 1 : End K A) x)*y + x*((D - b • 1 : End K A) y) := by
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,h x y]
  simp only [Algebra.smul_def,map_add]
  ring

theorem multiply (h : ProductRule D)
    (hx : x ∈ D.maxGenEigenspace a) (hy : y ∈ D.maxGenEigenspace b) :
    x*y ∈ D.maxGenEigenspace (a+b) := by
  obtain ⟨i,hi⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨j,hj⟩ := (End.mem_maxGenEigenspace _ _ _).mp hy
  suffices claim : ∀ (n i j : ℕ) (x y : A), i+j ≤ n →
      ((D-a • 1)^i) x = 0 → ((D-b • 1)^j) y = 0 → x*y ∈ D.maxGenEigenspace (a+b) by
    exact claim (i+j) i j x y le_rfl hi hj
  intro n
  induction n with
  | zero =>
    intro i j x y h e _
    rw [show i=0 by omega,pow_zero,End.one_apply] at e
    rw [e,zero_mul];exact Submodule.zero_mem _
  | succ n ih =>
    intro i j x y hb hx hy
    cases i with
    | zero =>
      rw [pow_zero,End.one_apply] at hx
      rw [hx,zero_mul];exact Submodule.zero_mem _
    | succ i =>
      cases j with
      | zero =>
        rw [pow_zero,End.one_apply] at hy
        rw [hy,mul_zero];exact Submodule.zero_mem _
      | succ j =>
        have hx' := hx
        have hy' := hy
        rw [pow_succ,End.mul_apply] at hx' hy'
        have hh : (D-(a+b) • 1 : End K A) (x*y) ∈ D.maxGenEigenspace (a+b) := by
          rw [step h]
          exact Submodule.add_mem _ (ih i (j+1) _ _ (by omega) hx' hy)
            (ih (i+1) j _ _ (by omega) hx hy')
        obtain ⟨l,hl⟩ := (End.mem_maxGenEigenspace _ _ _).mp hh
        exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨l+1,by rw [pow_succ,End.mul_apply];exact hl⟩

/-- Extend independent prescriptions from all generalized eigenspaces to a
linear map. Its action on elements outside their sum will never be used. -/
lemma prescribe (D : End K A) (χ : K → K) :
    ∃ S : End K A, ∀ a, ∀ x ∈ D.maxGenEigenspace a, S x = χ a • x := by
  classical
  let f := DFinsupp.lsum K (fun a => (D.maxGenEigenspace a).subtype)
  let g := DFinsupp.lsum K (fun a => (χ a) • (D.maxGenEigenspace a).subtype)
  have hi : Function.Injective f := D.independent_maxGenEigenspace.dfinsupp_lsum_injective
  obtain ⟨s,hs⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨g.comp s,fun a x hx => ?_⟩
  let y : D.maxGenEigenspace a := ⟨x,hx⟩
  have e : f (DFinsupp.single a y) = x := by unfold f;rw [DFinsupp.lsum_single];rfl
  have m := LinearMap.congr_fun hs (DFinsupp.single a y)
  rw [LinearMap.comp_apply,e,LinearMap.id_apply] at m
  rw [LinearMap.comp_apply,m]
  unfold g
  rw [DFinsupp.lsum_single];rfl

theorem induction_on [IsAlgClosed K] (V : Submodule K A) [Module.Finite K V]
    (hv : ∀ z ∈ V, D z ∈ V) (x : A) (hx : x ∈ V)
    {p : A → Prop} (z : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (eig : ∀ a, ∀ y ∈ D.maxGenEigenspace a, y ∈ V → p y) :
    p x := by
  let T : End K V := D.restrict (fun {z} h => hv z h)
  have he : (⟨x,hx⟩ : V) ∈ ⨆ a, T.maxGenEigenspace a := by
    rw [End.iSup_maxGenEigenspace_eq_top];exact Submodule.mem_top
  refine Submodule.iSup_induction (motive:=fun y : V => p y.val) _ he ?_ z ?_
  · intro a y hy
    apply eig a y.val _ y.property
    have hh : (T.maxGenEigenspace a).map V.subtype ≤ D.maxGenEigenspace a := by
      rw [End.maxGenEigenspace,End.genEigenspace_restrict]
      apply Submodule.map_comap_le
    exact hh ⟨y,hy,rfl⟩
  · intro u v hu hv
    exact add _ _ hu hv

end PeriodScaling
