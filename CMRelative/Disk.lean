import CMRelative.Standard
import CMRelative.ClosedIntegral
import DiskTower.Joint

/-! # Effective-period tests in polylogarithm coordinates -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Groups
open Strict.Motion (base pi_mem)
open Polylog Polylog.Power Polylog.Power.Tower
open MvPolynomial
namespace ChowlaMilnor.Transport

variable {I : Type} [Finite I]

theorem series_cover {K : IntermediateField qbar ℂ} (hK : logField ≤ K)
    {k : I → ℕ} (hk : ∀ i, 2 ≤ k i) {x : I → ℂˣ} (hx : ∀ i, Closed (x i))
    (ha : AlgebraicIndependent K (fun i => series (k i) (x i:ℂ))) :
    Covers (withPi (fun i => series (k i) (x i:ℂ))) := by
  have ht : tatePeriod ∈ K := hK (mem_logField ((mem_logSpace _).mp two_pi_I_mem_logSpace))
  refine reaches_over ((tatePeriod_mem_iff_pi K).mp ht) k
    (fun i => lt_trans zero_lt_one (show 1 < k i from hk i)) ha ?_
  intro i σ t
  have hl : Complex.log (x i:ℂ) ∈ K :=
    hK (mem_logField ((mem_logSpace _).mp (hx i).log_mem))
  exact series_shift (σ:=σ.toRingEquiv) (ξ:=x i) (σ.commutes ⟨_,ht⟩)
    (σ.commutes ⟨_,hl⟩) (hx i).1 (hx i).2 (hk i)

theorem series_quotient {K : IntermediateField qbar ℂ} (hK : logField ≤ K)
    {k : I → ℕ} (hk : ∀ i, 2 ≤ k i) {x : I → ℂˣ} (hx : ∀ i, Closed (x i))
    (ha : AlgebraicIndependent K (fun i => series (k i) (x i:ℂ)))
    (P Q : MvPolynomial (Option I) qbar)
    (hne : aeval (withPi (fun i => series (k i) (x i:ℂ))) Q ≠ 0) :
    aeval (withPi (fun i => series (k i) (x i:ℂ))) P /
      aeval (withPi (fun i => series (k i) (x i:ℂ))) Q ∈ periodRing ↔ Q ∣ P := by
  refine (series_cover hK hk hx ha).quotient_iff ?_ P Q hne
  rintro (_|i)
  · exact Strict.Bridge.pi_mem
  exact series_effective (hk i) (hx i).2 (hx i).1

theorem disk_quotient {z : ℂ} (ha : IsAlgebraic ℚ z) (hz : ‖z‖ ≤ 1)
    {s : Set ℕ} [Finite s] (hs : ∀ n ∈ s, 2 ≤ n)
    (he : ∀ n ∈ s, ¬Exceptional z n)
    (P Q : MvPolynomial (Option s) qbar)
    (hne : aeval (withPi (fun n : s => series n.val z)) Q ≠ 0) :
    aeval (withPi (fun n : s => series n.val z)) P /
      aeval (withPi (fun n : s => series n.val z)) Q ∈ periodRing ↔ Q ∣ P := by
  have h := (joint_iff ha hz (s:=s) (r:=0)
    (fun n hn => ⟨hs n hn,lt_trans zero_lt_one (show 1<n from hs n hn)⟩)).mpr he
  let x (i : s) : ℂˣ := Units.mk0 z (fun e => he i.val i.property (Or.inl e))
  have hx (i : s) : Closed (x i) := ⟨mem_algebraicClosure_iff.mpr ha,hz⟩
  exact series_quotient (includes_logs 0 s) (k:=fun i : s => i.val)
    (fun i => hs i.val i.property) hx h P Q hne

/-- Mixed arguments at independent multiplicative directions,
with different weights at the same point allowed. -/
theorem family_quotient {J : Type} {x : J → ℂˣ} (hx : ∀ j, Closed (x j))
    (hi : Multiplicative x) (a : I → J) (k : I → ℕ) (hk : ∀ i, 3 ≤ k i)
    (he : ∀ i, k i = 3 → (x (a i):ℂ) ∉ Dilog.exceptional)
    (hidx : Function.Injective (fun i => (a i,k i)))
    (P Q : MvPolynomial (Option I) qbar)
    (hne : aeval (withPi (fun i => series (k i) (x (a i):ℂ))) Q ≠ 0) :
    aeval (withPi (fun i => series (k i) (x (a i):ℂ))) P /
      aeval (withPi (fun i => series (k i) (x (a i):ℂ))) Q ∈ periodRing ↔ Q ∣ P := by
  let E := {u : J × ℕ // 3 ≤ u.2 ∧ 0 < u.2 ∧
    (u.2 = 3 → (x u.1:ℂ) ∉ Dilog.exceptional)}
  let f (i : I) : E := ⟨(a i,k i),hk i,lt_of_lt_of_le (by decide : 0 < 3) (hk i),he i⟩
  have hf : Function.Injective f := fun _ _ h => hidx (congrArg Subtype.val h)
  have ha := (Tower.family hx hi 0).comp f hf
  have hK : logField ≤ extended 0 := le_sup_right.trans le_sup_left
  exact series_quotient hK (k:=k) (fun i => le_trans (by decide : 2 ≤ 3) (hk i))
    (x:=fun i => x (a i)) (fun i => hx (a i)) ha P Q hne

end ChowlaMilnor.Transport
