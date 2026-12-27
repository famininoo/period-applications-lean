import CM.Series
import CM.Bundle
import Poly.Transport
import Poly.Values

/-!
# Extracting each weight in a relation of Hurwitz values

On applying the automorphism to the Fourier coefficients only, multiplication
by a unit translates the residue coordinate while keeping the exponential
Dirichlet values in their original complex embedding.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate
open ZMod Finset

noncomputable section
namespace ChowlaMilnor
variable {q n : ℕ} [NeZero q]

lemma expo_period [FreeLine] (hp : PathConjugates) (hn : 2 ≤ n) (j : ZMod q) :
    Polylog.Period n (expo n j) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (expo_series hn j)
  have he : Polylog.series n (stdAddChar (-j)) = expo n j := by
    simpa [Polylog.series,show n≠0 by omega] using hs.tsum_eq
  rw [← he]
  exact Polylog.series_period hp hn (by simp) (root_algebraic _)

def fourierCoeff (f : (ZMod q)ˣ → ℂ) (b : (ZMod q)ˣ × ZMod q) : ℂ :=
  f b.1 * ((q:ℂ)⁻¹ * stdAddChar ((b.1 : ZMod q)*b.2))

lemma algebraic_fourierCoeff (f : (ZMod q)ˣ → ℂ) (hf : ∀ i, IsAlgebraic ℚ (f i))
    (b : (ZMod q)ˣ × ZMod q) : IsAlgebraic ℚ (fourierCoeff f b) :=
  (hf _).mul ((IsAlgebraic.inv (isAlgebraic_natCast _)).mul (root_algebraic _))

lemma bundle_fourier (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℂ) :
    bundle n f 1 = ∑ b, fourierCoeff f b * expo n b.2 := by
  rw [bundle,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.val_one,mul_one,residue_fourier hn,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [fourierCoeff,mul_assoc]

lemma translated_bundle (hn : 2 ≤ n) (f : (ZMod q)ˣ → ℂ)
    (σ : GalC) (fixed : ∀ i, σ (f i) = f i) (t : (ZMod q)ˣ)
    (action : ∀ j : ZMod q, σ (stdAddChar j) = stdAddChar (j*(t:ZMod q))) :
    ∑ b, σ (fourierCoeff f b) * expo n b.2 = bundle n f t := by
  rw [bundle,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [residue_fourier hn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fourierCoeff,map_mul,map_inv₀,map_natCast,fixed,action]
  rw [mul_right_comm (a:ZMod q) j (t:ZMod q)]
  ring

variable {S : Finset ℕ} {Q : ℕ → ℕ} [∀ n, NeZero (Q n)]

abbrev Idx (S : Finset ℕ) (Q : ℕ → ℕ) :=
  Σ n : S, (ZMod (Q n.val))ˣ × ZMod (Q n.val)

theorem transfer [FreeLine] [GeometricGeneric] (hp : PathConjugates)
    (hs : ∀ m ∈ S, 2 ≤ m)
    (f : ∀ m, (ZMod (Q m))ˣ → ℂ)
    (halg : ∀ m ∈ S, ∀ i, IsAlgebraic ℚ (f m i))
    (h : IsAlgebraic ℚ (∑ m ∈ S, bundle m (f m) 1))
    (hn : n ∈ S) (σ : GalC) (t : (ZMod (Q n))ˣ)
    (fixed : ∀ i, σ (f n i) = f n i)
    (action : ∀ j : ZMod (Q n), σ (stdAddChar j) = stdAddChar (j*(t:ZMod (Q n)))) :
    bundle n (f n) t = 0 := by
  classical
  let d : Idx S Q → ℤ := fun i => (i.1.val:ℤ)
  let v : Idx S Q → ℂ := fun i => expo i.1.val i.2.2
  let c : Idx S Q → ℂ := fun i => fourierCoeff (f i.1.val) i.2
  have hpv (i : Idx S Q) (_ : i ∈ univ) : Polylog.Period (d i) (v i) :=
    expo_period hp (hs _ i.1.property) _
  have hpc (i : Idx S Q) : IsAlgebraic ℚ (c i) :=
    algebraic_fourierCoeff _ (halg _ i.1.property) _
  have ht : IsAlgebraic ℚ (∑ i, c i * v i) := by
    rw [Fintype.sum_sigma]
    have he : ∑ m ∈ S, bundle m (f m) 1 =
        ∑ m : S, ∑ b : (ZMod (Q m))ˣ × ZMod (Q m), fourierCoeff (f m) b * expo m.val b.2 := by
      rw [← Finset.sum_coe_sort S (fun m => bundle m (f m) 1)]
      exact Finset.sum_congr rfl fun m _ => bundle_fourier (hs _ m.property) _
    rw [he] at h
    exact h
  have hk := hs n hn
  have he := Polylog.coefficient_transport hpv c hpc ht σ (show (n:ℤ) ≠ 0 by omega)
  rw [Fintype.sum_sigma,Fintype.sum_eq_single (⟨n,hn⟩:S)] at he
  · simpa only [d,ite_true,c,v,translated_bundle hk _ σ fixed t action] using he
  · intro m hm
    have hne : (m.val:ℤ) ≠ (n:ℤ) := by
      intro ht'
      apply hm
      exact Subtype.ext (show m.val = n by exact_mod_cast ht')
    exact Finset.sum_eq_zero fun b _ => ite_eq_right hne

end ChowlaMilnor
