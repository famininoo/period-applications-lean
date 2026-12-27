import CM.Characters

/-!
# A translation identity from a weight-selective polylogarithm derivation

The input below is isolated to make explicit precisely what is needed from
the upstream theorem. Neither a Dirichlet character of primitive conductor
nor a formula for a critical L-value is required in this part.
-/

noncomputable section
namespace ChowlaMilnor
open ZMod Finset

variable {q : ℕ} [NeZero q]

structure Velocity (k : ℕ) (t : (ZMod q)ˣ) where
  D : ℂ →+ ℂ
  kill : ∀ z : ℂ, IsAlgebraic ℚ z → D z=0
  scalar : ∀ a b : ℂ, IsAlgebraic ℚ a → D (a*b) = a*D b
  chosen (j : ZMod q) :
    D (expo k j) = 2*(k:ℂ) * (expo k (((t⁻¹ : (ZMod q)ˣ) : ZMod q)*j) -
      (-1:ℂ)^k * expo k ((((-t)⁻¹ : (ZMod q)ˣ) : ZMod q)*j))
  other {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (ne : m≠k) (j : ZMod r) : D (expo m j)=0

def VelocityFamily : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (q : ℕ) [NeZero q] (t : (ZMod q)ˣ), Nonempty (Velocity k t)

private def shiftEquiv (u : (ZMod q)ˣ) : Equiv.Perm (ZMod q) where
  toFun x := (u:ZMod q) * x
  invFun x := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x
  left_inv x := by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul]

theorem Fourier_shift {n : ℕ} (hn : 2≤n) (a : ZMod q) (t : (ZMod q)ˣ) :
    (q:ℂ)⁻¹ * (∑ j : ZMod q, stdAddChar (a*j) * expo n (((t⁻¹ : (ZMod q)ˣ) : ZMod q)*j)) =
      residue n (a*(t:ZMod q)) := by
  rw [residue_fourier hn]
  congr 1
  symm
  apply Fintype.sum_equiv (shiftEquiv t)
  intro j
  rw [show shiftEquiv t j = (t:ZMod q)*j from rfl, ← mul_assoc ((t⁻¹ : (ZMod q)ˣ) : ZMod q), Units.inv_mul,
    one_mul,mul_assoc]

namespace Velocity
variable {k : ℕ} {t : (ZMod q)ˣ} (v : Velocity k t)

theorem residue_self (hk : 2 ≤ k) (a : ZMod q) :
    v.D (residue k a) = 2*(k:ℂ) * (residue k (a*(t:ZMod q)) -
      (-1:ℂ)^k * residue k (a*((-t:(ZMod q)ˣ):ZMod q))) := by
  rw [residue_fourier hk, v.scalar _ _ (IsAlgebraic.inv (isAlgebraic_natCast _)), map_sum,
    ← Fourier_shift hk a t, ← Fourier_shift hk a (-t)]
  simp only [Finset.mul_sum, mul_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [v.scalar _ _ (root_algebraic _),v.chosen]
  ring

theorem residue_other {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (ne : m≠k) (a : ZMod r) :
    v.D (residue m a) = 0 := by
  rw [residue_fourier hm,v.scalar _ _ (IsAlgebraic.inv (isAlgebraic_natCast _)), map_sum]
  suffices e : (∑ j : ZMod r, v.D (stdAddChar (a*j) * expo m j)) = 0 by rw [e,mul_zero]
  exact Finset.sum_eq_zero fun j _ => by
    rw [v.scalar _ _ (root_algebraic _),v.other hm ne,mul_zero]

theorem packet_self (hk : 2 ≤ k) (f : (ZMod q)ˣ → ℚ) :
    v.D (packet k f 1) = 2*(k:ℂ) * (packet k f t - (-1:ℂ)^k * packet k f (-t)) := by
  unfold packet
  rw [map_sum, Finset.mul_sum _ _ ((-1:ℂ)^k), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [v.scalar _ _ (isAlgebraic_ratCast _ _), Units.val_one, mul_one, v.residue_self hk]
  ring

theorem packet_other {m r : ℕ} [NeZero r] (hm : 2 ≤ m) (ne : m≠k)
    (f : (ZMod r)ˣ → ℚ) : v.D (packet m f 1) = 0 := by
  rw [packet,map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [v.scalar _ _ (isAlgebraic_ratCast _ _),v.residue_other hm ne,mul_zero]

end Velocity

theorem skew {S : Finset ℕ} (hs : ∀ n ∈ S, 2 ≤ n)
    {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (f : ∀ n, (ZMod (Q n))ˣ → ℚ)
    (family : VelocityFamily) (h : IsAlgebraic ℚ (∑ n ∈ S, packet n (f n) 1))
    {k : ℕ} (hk : k∈S) (t : (ZMod (Q k))ˣ) :
    packet k (f k) t = (-1:ℂ)^k * packet k (f k) (-t) := by
  obtain ⟨v⟩ := family k (hs _ hk) _ t
  have h0 := v.kill _ h
  rw [map_sum, Finset.sum_eq_single_of_mem k hk, v.packet_self (hs _ hk)] at h0
  · have hne : 2*(k:ℂ)≠0 := mul_ne_zero (by norm_num)
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (show 1<k from hs _ hk)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  · exact fun m hm ne => v.packet_other (hs _ hm) ne (f m)

end ChowlaMilnor
