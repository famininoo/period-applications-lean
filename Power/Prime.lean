import Power.OddRatio

/-!
# Simultaneous independence for odd fractions and prime powers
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

open OAI.NumberTheory.Transcendence.KZ

abbrev OddPrime := {p : Nat.Primes // p.val ≠ 2}
abbrev Above (r : ℕ) := {n : ℕ // r < n+2}

variable [FreeLine] [GeometricGeneric] [FrameMixed] [Geo.LogComparison] [CellCapture]
    (hp : PathConjugates) (hlog : Exponential.LogAI.{0}) (hr : Hoffman.Realization)

include hp hlog hr

theorem odd_ratio_tower {ι : Type} {p : ι → Nat.Primes} (hi : Function.Injective p)
    {a b : ι → ℕ} (h : ∀ i, OddRatio (a i) (b i) (p i)) (r : ℕ) :
    AlgebraicIndependent (ground r) (fun z : ι × Above r =>
      series (z.2.val+2) ((a z.1:ℂ)/(b z.1:ℂ))) := by
  have hn (i : ι) : (a i:ℂ)/(b i:ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (h i).pos.ne')
      (by exact_mod_cast ((h i).pos.trans (h i).lt).ne')
  let x := fun i => Units.mk0 _ (hn i)
  have he (i : ι) : (x i:ℂ) = (a i:ℂ)/(b i:ℂ) := rfl
  exact relative_tower hp hlog hr
    (fun i => fraction_point (he i) (h i).pos (h i).lt) (odd_symbols hi h he) r

theorem odd_prime_power_tower (a d : OddPrime → ℕ)
    (ha : ∀ p, Odd (a p)) (hlt : ∀ p, a p < p.val.val) (hd : ∀ p, 0 < d p) (r : ℕ) :
    AlgebraicIndependent (ground r) (fun z : OddPrime × Above r =>
      series (z.2.val+2) ((a z.1:ℂ)/(z.1.val.val:ℂ)^d z.1)) := by
  have h := odd_ratio_tower hp hlog hr (p:=fun p : OddPrime => p.val)
    Subtype.val_injective (a:=a) (b:=fun p => p.val.val^d p)
    (fun p => OddRatio.prime_power p.val p.property (ha p) (hlt p) (d p) (hd p)) r
  simpa only [Nat.cast_pow] using h

theorem prime_tower (r : ℕ) :
    AlgebraicIndependent (ground r) (fun z : OddPrime × Above r =>
      series (z.2.val+2) (z.1.val.val:ℂ)⁻¹) := by
  have h := odd_prime_power_tower hp hlog hr (fun _ => 1) (fun _ => 1)
    (fun _ => odd_one) (fun p => p.val.prop.one_lt) (fun _ => Nat.zero_lt_one) r
  simpa only [Nat.cast_one,pow_one,one_div] using h

end Polylog.Power
