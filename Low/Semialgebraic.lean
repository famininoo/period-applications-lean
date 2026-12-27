import Low.Cayley
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-!
# The ordinary Mahler measure is semialgebraic in a bounded-degree family

A finite disjunction runs over the possible list lengths. Universal
evaluation equality verifies a complete factorization, allowing repeated
roots. Zero specializations are included by permitting a zero scalar.
-/

noncomputable section
namespace Boyd.Low

open OAI.NumberTheory.Transcendence.Geo
open Polynomial

private lemma enumerate (s : Multiset ℂ) :
    ∃ (d : ℕ) (r : Fin d → ℂ), d = s.card ∧
      (s.map (fun a => X - C a)).prod = ∏ j, (X-C (r j)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,Fin.elim0,rfl,by simp⟩
  | cons a s ih =>
    obtain ⟨d,r,hd,hr⟩ := ih
    exact ⟨d+1,Fin.cons a r,by simp [hd],by simp [Fin.prod_univ_succ,hr]⟩

private lemma factors (p : Polynomial ℂ) {D : ℕ} (hD : p.natDegree ≤ D) :
    ∃ d ∈ Finset.range (D+1), ∃ (c : ℂ) (r : Fin d → ℂ),
      p = C c * ∏ j, (X-C (r j)) := by
  obtain ⟨d,r,hd,h⟩ := enumerate p.roots
  refine ⟨d,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),p.leadingCoeff,r,?_⟩
  · rw [hd]
    exact p.card_roots'.trans hD
  · rw [← h]
    exact (IsAlgClosed.splits p).eq_prod_roots

private lemma factored_measure {d : ℕ} (c : ℂ) (r : Fin d → ℂ) :
    (C c * ∏ j, (X-C (r j))).mahlerMeasure = ‖c‖ * ∏ j, max 1 ‖r j‖ := by
  have aux (s : Finset (Fin d)) :
      (∏ j ∈ s, (X-C (r j))).mahlerMeasure = ∏ j ∈ s, max 1 ‖r j‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, mahlerMeasure_mul,
        mahlerMeasure_X_sub_C, ih]
  rw [mahlerMeasure_mul,mahlerMeasure_const,aux]

lemma graph_measure (p : Polynomial ℂ) {D : ℕ} (hD : p.natDegree ≤ D) (y : ℝ) :
    p.mahlerMeasure = y ↔
      ∃ d ∈ Finset.range (D+1), ∃ (c : ℂ) (r : Fin d → ℂ),
        (∀ z : ℂ, p.eval z = c * ∏ j, (z-r j)) ∧ y = ‖c‖ * ∏ j, max 1 ‖r j‖ := by
  constructor
  · rintro rfl
    obtain ⟨d,hd,c,r,h⟩ := factors p hD
    refine ⟨d,hd,c,r,?_,h.symm ▸ factored_measure c r⟩
    intro z
    simp [h,eval_prod]
  · rintro ⟨d,_,c,r,h,rfl⟩
    have hp : p = C c * ∏ j, (X-C (r j)) := by
      apply Polynomial.funext
      intro z
      simp only [h,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    rw [hp,factored_measure]

lemma sa_mahler {T : Type*} [SACoord T] (p : T → Polynomial ℂ)
    (D : ℕ) (hD : ∀ t, (p t).natDegree ≤ D)
    (he : SA ∅ (fun t : T × ℂ => (p t.1).eval t.2)) :
    SA ∅ (fun t => (p t).mahlerMeasure) := by
  apply SA.of_iff (fun t y =>
    ∃ d ∈ Finset.range (D+1), ∃ (c : ℂ) (r : Fin d → ℂ),
      (∀ z : ℂ, (p t).eval z = c * ∏ j, (z-r j)) ∧ y = ‖c‖ * ∏ j, max 1 ‖r j‖)
  · apply SA.exists_mem_finset
    intro d _
    sadef
  · exact fun t y => graph_measure (p t) (hD t) y

variable {n : ℕ}

lemma sa_slice (P : MvPolynomial (Fin (n+1)) ℤ) :
    SA ∅ (fun t : Space n × ℂ =>
      (slice P (fun i => rationalCircle (t.1 i))).eval t.2) := by
  simp only [slice_eval, MvPolynomial.eval_map]
  apply SA.mv_eval₂ P
  · unfold rationalCircle
    sadef
  · intro d
    simp only [Int.coe_castRingHom]
    sadef

lemma sa_ordinate (P : MvPolynomial (Fin (n+1)) ℤ) : SA ∅ (ordinate P) :=
  sa_mahler (fun t : Space n => slice P (fun i => rationalCircle (t i)))
    (MvPolynomial.finSuccEquiv ℤ n P).natDegree (fun _ => slice_degree P _) (sa_slice P)

lemma sa_weight (n : ℕ) : SA ∅ (weight (n := n)) := by
  unfold weight
  sadef

end Boyd.Low
