import Power.Coordinate

/-!
# Exact algebraic independence criterion over the field of zero symbols

We adjoin the short field, multiple zeta values and all rational linear
forms whose logarithmic symbol is zero. This last field is specified by
logarithms alone, without reference to the rank of period values.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open Strict.Motion
namespace Polylog.Power

abbrev Test := ℕ × Axes

def graded (m : ℕ) (x : ℂˣ) (t : Test) : ℚ :=
  if m = t.1 then tensor m x t.2 else 0

def zeroForms : Set ℂ :=
  {z | ∃ (ι : Type) (s : Finset ι) (x : ι → ℂˣ) (n : ι → ℕ) (c : ι → ℚ),
    (∀ i, Point (x i)) ∧
    (∑ i ∈ s, c i • graded (n i) (x i)) = 0 ∧
    z = ∑ i ∈ s, c i • series (n i + 2) (x i:ℂ)}

def baseField : IntermediateField qbar ℂ :=
  shortField HGeometric ⊔ mzvField ⊔ IntermediateField.adjoin qbar zeroForms

theorem short_le : shortField HGeometric ≤ baseField :=
  le_sup_left.trans le_sup_left

theorem mzv_le : mzvField ≤ baseField :=
  le_sup_right.trans le_sup_left

theorem F1_le (hs : ShortF1) : F1 ≤ baseField := le_trans hs short_le

theorem zero_mem_base {z : ℂ} (hz : z ∈ zeroForms) : z ∈ baseField :=
  (le_sup_right : IntermediateField.adjoin qbar zeroForms ≤ baseField)
    (IntermediateField.subset_adjoin _ _ hz)

theorem member_of_zero {n : ℕ} {x : ℂˣ} (hx : Point x)
    (h : tensor n x = 0) : series (n+2) (x:ℂ) ∈ baseField := by
  have hg : graded n x = 0 := by
    funext u
    simp [graded,h]
  exact zero_mem_base ⟨Unit,{()},fun _ => x,fun _ => n,fun _ => 1,fun _ => hx,
    by simp [hg],by simp⟩

theorem torsion_mem {x : ℂˣ} (hx : IsOfFinOrder x) (n : ℕ) :
    series (n+2) (x:ℂ) ∈ baseField := by
  apply member_of_zero (Or.inr hx)
  funext u
  simp [tensor,torsion_symbol hx]

theorem Coordinate.read {t : Test} {F : CDer} (hF : Coordinate t.1 t.2 F)
    {x : ℂˣ} (hx : Point x) (n : ℕ) :
    F (series (n+2) (x:ℂ)) = (graded n x t:ℂ) := by
  rw [hF.formula hx,graded]
  split
  · rename_i he
    rw [he]
  · exact Rat.cast_zero.symm

theorem Coordinate.kills {t : Test} {F : CDer} (hF : Coordinate t.1 t.2 F) :
    baseField ≤ F.constField := by
  refine sup_le (sup_le hF.short hF.mzv) (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z ⟨ι,s,x,n,c,hx,hs,rfl⟩
  apply CDer.mem_constField.mpr
  rw [map_sum]
  have hh := congrFun hs t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  have he := congrArg (fun r : ℚ => (r:ℂ)) hh
  push_cast at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [Derivation.map_smul,hF.read (t:=t) (hx i),Rat.smul_def]

variable {ι : Type} {n : ι → ℕ} {x : ι → ℂˣ}

theorem graded_of_independent (hx : ∀ i, Point (x i))
    (ha : AlgebraicIndependent baseField (fun i => series (n i + 2) (x i:ℂ))) :
    LinearIndependent ℚ (fun i => graded (n i) (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  let z := ∑ j ∈ s, c j • series (n j + 2) (x j:ℂ)
  have hz : z ∈ baseField := zero_mem_base ⟨ι,s,x,n,c,hx,h,rfl⟩
  obtain ⟨D,hD⟩ := FieldDerivation.algebraicIndependent_iff_deriv.mp ha
    (fun j => if j=i then 1 else 0)
  have he : D z = 0 := D.map_algebraMap ⟨z,hz⟩
  change ∀ j, D (series (n j + 2) (x j:ℂ)) = if j=i then 1 else 0 at hD
  simp only [z,map_sum,map_rat_smul,hD] at he
  simp [hi,Rat.smul_def] at he
  exact he

theorem rank_criterion [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization) (hx : ∀ i, Point (x i)) :
    AlgebraicIndependent baseField (fun i => series (n i + 2) (x i:ℂ)) ↔
    LinearIndependent ℚ (fun i => graded (n i) (x i)) := by
  refine ⟨graded_of_independent hx,fun hi => ?_⟩
  choose d hd using fun t : Test => choose_coordinate hp hlog hr t.1 t.2
  apply CDer.algebraicIndependent_of_linearIndependent
    (dd:=d) (fun t => (hd t).kills (t:=t))
  convert independent_cast _ hi using 1
  funext i t
  exact (hd t).read (t:=t) (hx i) (n i)

end Polylog.Power
