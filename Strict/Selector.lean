import Strict.Directions

/-!
# One derivation for each parameter and degree

The commutator handles a family, including the exceptional first step
where there is no spare power of the selected coordinate.  The final Hodge
projection keeps the value of that commutator at the top row.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion

lemma coord_algebraic {D : CDer}
    (hd : ∀ z : ℂ, z ∈ logSpace → ∃ r : ℚ, D z = r) (q : Point) :
    -D (coord q) ∈ qbar := by
  obtain ⟨r,hr⟩ := hd _ (coord_mem q)
  rw [hr]
  apply qbar.neg_mem
  simp

variable [FreeLine] [GeometricGeneric] (hp : PathConjugates) {ι : Type} {f : ι → Point}

include hp in
lemma coord_bracket (hlog : Exponential.LogAI.{0}) (m : ℕ) (hf : FreeCoords f) (i : ι) :
    ∃ H : CDer, H tatePeriod = 0 ∧
      (∀ q : Point, H (Complex.log (endpoint (m+1) q)) = 0) ∧
      (∀ q : Point, H (Complex.log ((-(endpoint (m+1) q):ℂˣ):ℂ)) = 0) ∧
      H (diff (m+1) (f i) (m+1)) ≠ 0 ∧
      ∀ j, j ≠ i → H (diff (m+1) (f j) (m+1)) = 0 := by
  obtain ⟨D,E,hd0,he0,hd,he,hdp,hdq,hep,he1,heq⟩ := directions hlog hf (m+1) i
  obtain ⟨A,ha⟩ := choose_part 1 D
  obtain ⟨B,hb⟩ := choose_part 1 E
  let H := raise A B (m+1)
  have calcH (q : Point) :
      H (diff (m+1) q (m+1)) = (-D (coord q))^m *
        (-D (coord q)*E (ratio (m+1) q) - -E (coord q)*D (ratio (m+1) q)) := by
    rw [show H (diff (m+1) q (m+1)) = _ from
      bracket (coord_algebraic hd q) (coord_algebraic he q)
        (ha.adjacent hp hd0 (m+1) q) (hb.adjacent hp he0 (m+1) q) m,
      ha.initial hp hd0, hb.initial hp he0]
  refine ⟨H,raise_zero (ha.tau (geo hp (m+1) (f i) 1))
    (hb.tau (geo hp (m+1) (f i) 1)) (m+1),?_,?_,?_,?_⟩
  · intro q
    apply raise_constants
    · rw [ha.logarithm hd0 (geo hp (m+1) q),deriv_plus hd0]
      exact coord_algebraic hd q
    · rw [hb.logarithm he0 (geo hp (m+1) q),deriv_plus he0]
      exact coord_algebraic he q
  · intro q
    apply raise_constants
    · rw [ha.logarithm hd0 (geo_neg hp (m+1) q),deriv_minus hd0]
      exact coord_algebraic hd q
    · rw [hb.logarithm he0 (geo_neg hp (m+1) q),deriv_minus he0]
      exact coord_algebraic he q
  · rw [calcH,hdp,hep,he1,neg_zero,zero_mul,sub_zero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) one_ne_zero)
  · intro q hq
    rw [calcH,hdq q hq,neg_zero]
    by_cases hm : m = 0
    · rw [heq (by rw [hm]; exact odd_one),neg_zero,zero_mul,zero_mul,sub_zero,mul_zero]
    · rw [zero_pow hm,zero_mul]

include hp in
theorem select_component (hlog : Exponential.LogAI.{0}) {n : ℕ} (hn : 1 ≤ n)
    (hf : FreeCoords f) (i : ι) :
    ∃ H F : CDer, Part (n+1) H F ∧ F tatePeriod = 0 ∧
      F (diff n (f i) n) ≠ 0 ∧ ∀ j, j ≠ i → F (diff n (f j) n) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨H,hτ,hpos,hneg,hp1,hp2⟩ := coord_bracket hp hlog m hf i
  obtain ⟨F,hF⟩ := choose_part (m+1+1) H
  have h (q : Point) : F (diff (m+1) q (m+1)) = H (diff (m+1) q (m+1)) := by
    rw [diff,map_sub,map_sub,hF.high hτ (Or.inr (hpos q)) (geo hp (m+1) q _),
      hF.high hτ (Or.inr (hneg q)) (geo_neg hp (m+1) q _)]
  exact ⟨H,F,hF,hF.tau (geo hp (m+1) (f i) 1),by rw [h]; exact hp1,
    fun q hq => (h (f q)).trans (hp2 q hq)⟩

end Strict.Motion
