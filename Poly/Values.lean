import Poly.Descent
import Poly.Path
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer

/-!
# Strong polylogarithm conjecture: reduction to upstream geometric inputs

The branch at weight one is the ordinary logarithm. For all higher
weights, values mean the absolutely convergent series on the closed
unit disk, explicitly starting with the index 1.
-/
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate

noncomputable section
namespace Polylog
variable {ι : Type}

/-- Polylogarithm as the sum with first term z/1^k. -/
def series (k : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, z^(m+1) / ((m:ℂ)+1)^k

def value (k : ℕ) (z : ℂ) : ℂ :=
  if k=1 then -Complex.log (1-z) else series k z

theorem series_eq_path {ξ : ℂˣ} (hξ : ‖(ξ:ℂ)‖ ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    series k (ξ:ℂ) = pathLi (k-1) ξ := by
  have h := series_path hξ hk
  have hp : k≠0 := by omega
  have eq := (hasSum_nat_add_iff' 1).mpr h
  simpa [series, hp] using eq.tsum_eq

theorem series_zero {k : ℕ} : series k 0 = 0 := by simp [series]

theorem series_period [FreeLine] (hp : PathConjugates)
    {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) (ha : IsAlgebraic ℚ z) :
    Period k (series k z) := by
  by_cases ne : z = 0
  · subst z
    obtain ⟨i,hi,_⟩ := li_row (ξ:=1) (by simp) (k-1)
    refine ⟨.of _,liMatrix 1 (k-1+1),li_geometric hp (by simp) _,
      i,?_,0,zero_mem _,?_⟩
    · omega
    · simp [series_zero]
  let ξ := Units.mk0 z ne
  have hξ : ‖(ξ:ℂ)‖ ≤ 1 := hz
  have hq : (ξ:ℂ) ∈ qbar := mem_algebraicClosure_iff.mpr ha
  obtain ⟨i,hi,r,hr⟩ := li_row hξ (k-1)
  refine ⟨.of _,liMatrix ξ (k-1+1),li_geometric hp hq _,i,?_,_,
    (TMatrix.mem_bet_iff_mulVec ..).mpr ⟨r,rfl⟩,?_⟩
  · omega
  · exact hr.trans (series_eq_path hξ hk).symm

theorem log_period [OneKummerTheory] (h : OneGeometric) {z : ℂ}
    (hz : IsAlgebraic ℚ (Complex.exp z)) : Period 1 z := by
  have hl : z ∈ logSpace := mem_algebraicClosure_iff.mpr hz
  have he : HGeometric (TMatrix.step 0 z).toSys := h _ _ _ _ (isOneMotivic_kummer hl)
  exact ⟨.of (Fin 2), TMatrix.step 0 z, he, 0, rfl, _, TMatrix.col_mem_bet _ 1, rfl⟩

theorem value_period [FreeLine] [OneKummerTheory] (hp : PathConjugates) (ho : OneGeometric)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ ≤ 1) (ha : IsAlgebraic ℚ z) :
    Period k (value k z) := by
  unfold value
  split
  · rename_i hk1
    subst k
    rw [Nat.cast_one]
    apply log_period ho
    by_cases e : 1-z=0
    · simp [e,isAlgebraic_one]
    rw [Complex.exp_neg,Complex.exp_log e]
    exact (IsAlgebraic.sub isAlgebraic_one ha).inv
  · exact series_period hp (by omega) hz ha

theorem adjoin_one [GeometricGeneric] {x : ι → ℂ} {r : ℤ}
    (hr : r ≠ 0) (hx : ∀ i, Period r (x i)) (hi : LinearIndependent ℚ x) :
    LinearIndependent qbar (fun i : Option ι => Option.elim i 1 x) := by
  let d : Option ι → ℤ := fun i => i.elim 0 (fun _ => r)
  apply graded_descent (d:=d)
  · rintro (_|i)
    · exact Period.one
    · exact hx i
  intro w
  by_cases hw : w=0
  · subst w
    have eq (a : {i // d i=0}) : a.val = none := by
      rcases a with ⟨_|i,h⟩
      · rfl
      · exact (hr h).elim
    have : Subsingleton {i // d i=0} := ⟨fun a b => Subtype.ext ((eq a).trans (eq b).symm)⟩
    apply (linearIndependent_subsingleton_index_iff _).mpr
    intro a
    rw [eq a]
    exact one_ne_zero
  · have ex (a : {i // d i=w}) : ∃ i, a.val = some i := by
      rcases a with ⟨_|i,h⟩
      · exact (hw h.symm).elim
      · exact ⟨i,rfl⟩
    choose g hg using ex
    have inj : Function.Injective g := fun a b e =>
      Subtype.ext ((hg a).trans ((congrArg some e).trans (hg b).symm))
    convert hi.comp g inj using 1
    funext a
    rw [hg a]
    rfl

/-- The full series case, with no logarithmic premise. -/
theorem strong_series [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    {k : ℕ} (hk : 2 ≤ k) (z : ι → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (z i)) (hn : ∀ i, ‖z i‖ ≤ 1)
    (hi : LinearIndependent ℚ (fun i => series k (z i))) :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ι => i.elim 1 (fun a => series k (z a))) :=
  adjoin_one (r:=(k:ℤ)) (by omega) (fun i => series_period hp hk (hn i) (ha i)) hi

/-- Includes the logarithmic case at weight one. -/
theorem strong_value [FreeLine] [GeometricGeneric] [OneKummerTheory]
    (hp : PathConjugates) (ho : OneGeometric)
    {k : ℕ} (hk : 1 ≤ k) (z : ι → ℂ)
    (ha : ∀ i, IsAlgebraic ℚ (z i)) (hn : ∀ i, ‖z i‖ ≤ 1)
    (hi : LinearIndependent ℚ (fun i => value k (z i))) :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option ι => i.elim 1 (fun a => value k (z a))) :=
  adjoin_one (r:=(k:ℤ)) (by omega) (fun i => value_period hp ho hk (hn i) (ha i)) hi

end Polylog
