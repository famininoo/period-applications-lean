import DiskTower.Separation
import Power.Restrictions

/-!
# Algebraic independence with a separate initial weight at each point

A fixed point only requires a nonzero velocity at one weight. For a
multiplicatively independent family we need one extra weight to separate
the chosen point from all others.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower

theorem single {x : ℂˣ} (ho : ¬IsOfFinOrder x) :
    Multiplicative (fun _ : Unit => x) := by
  intro c s h i hi
  rw [Finset.prod_eq_single_of_mem i hi
    (fun j _ hn => (hn (Subsingleton.elim _ _)).elim)] at h
  apply (injective_zpow_iff_not_isOfFinOrder.mpr ho)
  apply Units.ext
  change (↑(x ^ c i) : ℂ) = ↑(x ^ (0:ℤ))
  rw [Units.val_zpow_eq_zpow_val,zpow_zero]
  exact h

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
  (hp : PathConjugates) (hlog : Exponential.LogAI.{0})
  {x : ℂˣ} {m : ℕ}

include hp in
theorem active_trans (hx : Closed x) (ha : Active x m) :
    Transcendental (basic (m+1)) (series (m+2) (x:ℂ)) := by
  obtain ⟨G,hg,hne,_⟩ := active_coordinate hp hx ha
  have h : AlgebraicIndependent (basic (m+1)) (fun _ : Unit => pathLi (m+1) x) := by
    apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
    exact fun i => ⟨G,hg,hne,fun j hji => (hji (Subsingleton.elim _ _)).elim⟩
  rw [series_eq_path hx.2 (by omega),show m+2-1=m+1 by omega]
  exact h.transcendental ()

include hp hlog in
theorem active_higher (hx : Closed x) (ho : ¬IsOfFinOrder x) (ha : Active x m)
    {l : ℕ} (hl : m ≤ l) : Active x l := by
  rcases hl.eq_or_lt with e|lt
  · rwa [← e]
  obtain ⟨f,hf,_⟩ := log_selector (single ho) ()
  obtain ⟨G,c,hg,hne,hs⟩ := raised_coordinate hp hlog hx ha f (l-m-1)
  have h : AlgebraicIndependent (extended (l-m-1+1+m+1)) (fun _ : Unit => pathLi (l+1) x) := by
    apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
    refine fun i => ⟨G,hg,?_,fun j hji => (hji (Subsingleton.elim _ _)).elim⟩
    rw [hs hx,ite_eq_left (by omega),hf,Rat.cast_one,one_pow,one_mul]
    exact hne
  apply active_of_trans hx
  rw [series_eq_path hx.2 (by omega),show l+2-1=l+1 by omega]
  exact restrict_trans (le_sup_right.trans le_sup_left : logField ≤ extended _) (h.transcendental ())

include hp in
theorem fixed {s : Set ℕ} {r : ℕ} (hx : Closed x)
    (hs : ∀ n ∈ s, 2 ≤ n ∧ r < n ∧ Active x (n-2)) :
    AlgebraicIndependent (basic r) (fun n : s => series n.val (x:ℂ)) := by
  apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
  intro i
  obtain ⟨hi,hr,ha⟩ := hs i.val i.property
  obtain ⟨G,hg,hne,hv⟩ := active_coordinate hp hx ha
  refine ⟨G,(basic_mono (by omega : r ≤ i.val-2+1)).trans hg,?_,?_⟩
  · rwa [series_eq_path hx.2 hi,show i.val-1=i.val-2+1 by omega]
  intro j hj _
  have hn := (hs j.val j.property).1
  rw [series_eq_path hx.2 hn]
  apply hv hx
  intro e
  exact hj (Subtype.ext (by omega))

include hp hlog in
theorem independent {ι : Type} {z : ι → ℂˣ} {d : ι → ℕ}
    (hz : ∀ i, Closed (z i)) (hi : Multiplicative z)
    (ha : ∀ i, Active (z i) (d i)) (r : ℕ) :
    AlgebraicIndependent (extended r)
      (fun u : {u : ι × ℕ // d u.1 + 2 < u.2 ∧ r < u.2} =>
        series u.val.2 (z u.val.1:ℂ)) := by
  apply CDer.algebraicIndependent_of_triangular (fun _ => (0:ℕ))
  intro u
  obtain ⟨hu,hr⟩ := u.property
  obtain ⟨f,hf,hj⟩ := log_selector hi u.val.1
  let k := u.val.2 - d u.val.1 - 3
  obtain ⟨G,c,hg,hne,hs⟩ := raised_coordinate hp hlog (hz u.val.1) (ha u.val.1) f k
  have he : k+1+d u.val.1+1 = u.val.2-1 := by unfold k; omega
  refine ⟨G,(extended_mono (by omega : r ≤ k+1+d u.val.1+1)).trans hg,?_,?_⟩
  · rw [series_eq_path (hz u.val.1).2 (by omega),hs (hz _),he,ite_eq_left rfl,hf,
      Rat.cast_one,one_pow,one_mul]
    exact hne
  intro v hv _
  have h := v.property.1
  rw [series_eq_path (hz v.val.1).2 (by omega),hs (hz _),he]
  split
  · rename_i eq
    have hn : v.val.1 ≠ u.val.1 := fun h1 => hv (Subtype.ext (Prod.ext h1 (by omega)))
    rw [hj _ hn,Rat.cast_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
  · rfl

end Tower
end Polylog.Power
