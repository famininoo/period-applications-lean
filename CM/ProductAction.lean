import CM.NumberField
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open ZMod Finset

noncomputable section
namespace ChowlaMilnor
namespace Products
variable {ι : Type} [Fintype ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

abbrev Tuple (q : ι → ℕ) := ∀ i, (ZMod (q i))ˣ

theorem unit_lift (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (t : Tuple q) :
    ∃ m : ℕ, Nat.Coprime m (∏ i, q i) ∧ ∀ i, (m:ZMod (q i)) = (t i:ZMod (q i)) := by
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset (fun i => (t i:ZMod (q i)).val) q
    Finset.univ (fun _ _ => NeZero.ne _) (fun _ _ _ _ hij => hco hij)
  refine ⟨m,Nat.coprime_prod_right_iff.mpr ?_,?_⟩
  · intro i hi
    exact (hm i hi).gcd_eq.trans (ZMod.val_coe_unit_coprime (t i))
  · intro i
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm i (mem_univ i))).trans
      (ZMod.natCast_zmod_val _)

omit [Fintype ι] [∀ i, NeZero (q i)] in
theorem on_divisors {b N : ℕ} [NeZero b] [NeZero N] (hb : b ∣ N)
    (σ : ℂ ≃+* ℂ) (m : ℕ)
    (hs : σ (stdAddChar (1:ZMod N)) = stdAddChar (1:ZMod N)^m) (j : ZMod b) :
    σ (stdAddChar j) = stdAddChar (j * (m:ZMod b)) := by
  have hp := root_primitive (1:(ZMod N)ˣ)
  rw [Units.val_one] at hp
  have hn : stdAddChar j ^ N = 1 := by
    obtain ⟨r,rfl⟩ := hb
    rw [pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp
  obtain ⟨a,_,ha⟩ := hp.eq_pow_of_pow_eq_one hn
  have eq : stdAddChar j ^ m = stdAddChar (j * (m:ZMod b)) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rw [← eq,← ha,map_pow,hs,← pow_mul,Nat.mul_comm,pow_mul]

theorem simultaneous_action (K : IntermediateField ℚ ℂ)
    (hir : Irreducible (Polynomial.cyclotomic (∏ i, q i) K))
    (hco : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (t : Tuple q) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ i (j : ZMod (q i)),
      σ (stdAddChar j) = stdAddChar (j * (t i:ZMod (q i))) := by
  let N := ∏ i, q i
  let : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr (fun _ _ => NeZero.ne _)⟩
  obtain ⟨m,hm,ht⟩ := unit_lift hco t
  obtain ⟨σ,hσ⟩ := action_of_irreducible K hir (ZMod.unitOfCoprime m hm)
  have hs : σ (stdAddChar (1:ZMod N)) = stdAddChar (1:ZMod N)^m := by
    rw [hσ, ZMod.coe_unitOfCoprime, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  refine ⟨σ, fun i j => ?_⟩
  rw [← ht i]
  exact on_divisors (Finset.dvd_prod_of_mem q (mem_univ i)) σ.toRingEquiv m hs j

end Products
end ChowlaMilnor
