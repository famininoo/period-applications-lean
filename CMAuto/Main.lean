import CMAuto.Entry
import CMAuto.Velocity
import Strict.Bridge

/-!
# A locally finite derivation respecting every volume level

The inverse entries of a suitable cell are all in the same level.
Their span is stable under a derivation of rational Betti velocity.
We pass to the union of such finite invariant spaces using the
semialgebraic capture result.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Groups
open ChowlaMilnor.Fibers
namespace ChowlaMilnor.Automorphisms

open Cell AlgebraicGeometry Matrix
local instance : Geo.SA.QE := Geo.SA.QE.assembled

/-- The period ring is exactly the union of the semialgebraic filtration. -/
theorem period_iff (z : ℂ) : z ∈ periodRing ↔ ∃ n, z ∈ semiSpan n := by
  rw [Strict.Bridge.description]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨max a b,parts_iff.mpr ⟨(integral_in ha).mono (le_max_left _ _),
      (integral_in hb).mono (le_max_right _ _)⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨hr,hi⟩ := parts h
  have aux {x : ℝ} (hx : IntegralIn n x) : IsRealPeriod x := by
    obtain ⟨f,hf,hi,rfl⟩ := hx
    exact ⟨n+1,isRealPeriodIn_integral hf hi⟩
  exact ⟨aux hr,aux hi⟩

def part (D : CDer) (d : ℕ) : Submodule qbar ℂ where
  carrier := {x | ∃ V : Submodule qbar ℂ, Module.Finite qbar V ∧
    x ∈ V ∧ V ≤ semiSpan d ∧ ∀ z ∈ V, D z ∈ V}
  zero_mem' := ⟨⊥,inferInstance,zero_mem _,bot_le,fun z hz => by
    have he : z=0 := by simpa using hz
    rw [he,map_zero];exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨V,hV,hx,hle,hs⟩ ⟨W,hW,hy,hle',hs'⟩
    refine ⟨V ⊔ W,inferInstance,Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩,
      sup_le hle hle',?_⟩
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hs _ hu,_,hs' _ hv,rfl⟩
  smul_mem' := by
    rintro c x ⟨V,hV,hx,hle,hs⟩
    exact ⟨V,hV,V.smul_mem c hx,hle,hs⟩

variable {D : CDer} {n d : ℕ}

lemma on_matrix (hD : RationalVelocity D) {I : Type} [DecidableEq I] [Fintype I]
    {X : HSys I} (hX : HGeometric X) (hp : ∀ i j, X.P⁻¹ i j ∈ semiSpan d) (a b : I) :
    X.P⁻¹ a b ∈ part D d := by
  let v : I × I → ℂ := fun u => X.P⁻¹ u.1 u.2
  let V := Submodule.span qbar (Set.range v)
  have hv (i j : I) : X.P⁻¹ i j ∈ V := Submodule.subset_span ⟨(i,j),rfl⟩
  have hl : V ≤ semiSpan d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact hp i j
  refine ⟨V,Module.Finite.span_of_finite _ (Set.finite_range v),hv a b,hl,?_⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    change (X.P⁻¹).val.map D i j ∈ V
    rw [← neg_velocity_mul_inv,Matrix.mul_apply]
    refine V.sum_mem fun l _ => ?_
    rw [Matrix.neg_apply]
    exact V.smul_mem (⟨_,qbar.neg_mem (hD hX i l)⟩:qbar) (hv l j)
  | zero => rw [map_zero];exact V.zero_mem
  | add _ _ _ _ h h' => rw [map_add];exact V.add_mem h h'
  | smul c x _ h =>
    change D ((c:ℂ)*x) ∈ V
    rw [D.leibniz,CDer.eq_zero_qbar _ c.property,smul_zero,add_zero]
    exact V.smul_mem c h

lemma on_cell (hD : RationalVelocity D) {s : ℚ →+* ℂ} {X : Cell (SchFT ℚ)}
    (h : Suitable d X) (r : X.Frames s 0 (Fin n)) (a b : Fin n) :
    r.period⁻¹ a b ∈ part D d := by
  have hg : HGeometric r.hsys := (archRule qbar).geometric_rat r
  exact on_matrix hD hg (entry h r) a b

lemma stable (hD : RationalVelocity D) (d : ℕ) : semiSpan d ≤ part D d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨n,hn,hx⟩,rfl⟩
  exact capture_sa (algebraMap ℚ ℂ) (hx.mono hn) ((part D d).restrictScalars ℚ)
    (fun _ h _ r => on_cell hD h r)

theorem exists_derivation :
    ∃ D : CDer, D (Real.pi:ℂ) = Real.pi ∧
      ∀ (n : ℕ) (x : ℂ), x ∈ semiSpan n →
        ∃ V : Submodule qbar ℂ, Module.Finite qbar V ∧ x ∈ V ∧
          V ≤ semiSpan n ∧ ∀ z ∈ V, D z ∈ V := by
  obtain ⟨D,hπ,hD⟩ := rational_velocity
  exact ⟨D,hπ,fun n _ hx => stable hD n hx⟩

end ChowlaMilnor.Automorphisms
