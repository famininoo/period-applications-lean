import Power.Base
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity

/-!
# Weight three at a positive real algebraic point

The (3,0) velocity obtained from conjugation is twelve times the
real single-valued trilogarithm. We compute directly with a four-row
period matrix and its conjugate, without choosing an inverse formula.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
namespace Polylog.Power

open Matrix
open scoped ComplexConjugate

namespace Cubic
abbrev M := Matrix (Fin 4) (Fin 4) ℂ

def block (t l a b c : ℂ) : M :=
  !![1,0,0,0;
     a,t,0,0;
     b,t*l,t^2,0;
     c,t*l^2/2,t^2*l,t^3]

def swap (l a b c : ℂ) : M :=
  !![1,0,0,0;
     2*a,-1,0,0;
     2*l*a,-2*l,1,0;
     2*c-2*l*b+2*l^2*a,-2*l^2,2*l,-1]

set_option maxHeartbeats 650000 in
theorem swap_mul (t l a b c : ℂ) :
    swap l a b c * block t l a b c = block (-t) l a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,swap,block] <;> ring

theorem swap_inv (t l a b c : ℂ) :
    swap l a b c * block (-t) l a b c = block t l a b c := by
  rw [swap_mul,neg_neg]

def weight : M := Matrix.diagonal (fun i : Fin 4 => -2 * (i.val:ℂ))

theorem central (l a b c : ℂ) :
    (swap l a b c * weight * swap l a b c) 3 0 =
      12*c - 12*l*b + 4*l^2*a := by
  rw [Matrix.mul_apply]
  simp only [weight,Matrix.mul_diagonal]
  norm_num [Fin.sum_univ_succ,swap]
  ring

theorem standard_block (x : ℂˣ) :
    (standard x 3).P.val =
      block tatePeriod (leftLog x) (pathLi 0 x) (pathLi 1 x) (pathLi 2 x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [standard_P,entry,block,leftLog,Nat.factorial]

theorem conjugate_block {l a b c : ℂ}
    (hl : conj l = l) (ha : conj a = a) (hb : conj b = b) (hc : conj c = c) :
    (block tatePeriod l a b c).map conj = block (-tatePeriod) l a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,map_ofNat,hl,ha,hb,hc]

theorem transition (p : TMatrix (Fin 4)) (D : CDer)
    (hd : p.toSys.velocity D = (p.toSys.wtInf id).map conj)
    (hg : ∀ i, p.deg i = (i.val:ℤ))
    (Q : M) (h1 : Q * p.P.val = p.P.val.map conj)
    (h2 : Q * p.P.val.map conj = p.P.val) :
    p.toSys.velocityR D = Q * weight * Q := by
  have hw : p.toSys.wtInf id = (p.P⁻¹).val * weight * p.P.val := by
    rw [p.wtInf_eq]
    simp only [weight,hg,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast]
  have hw' : weight.map conj = weight := by
    ext i j
    by_cases h : i=j <;> simp [weight,h,map_ofNat]
  have he : p.P.val * (p.P⁻¹).val.map conj = Q := by
    rw [← h2,mul_assoc,← Matrix.map_mul,Units.mul_inv]
    simp
  rw [← RSys.dR_velocity,hd,hw,Matrix.map_mul,Matrix.map_mul,hw',
    RSys.dR,TMatrix.toSys_P,← mul_assoc,← mul_assoc,he,← h1]
  simp [mul_assoc]

theorem formula (x : ℂˣ) (D : CDer)
    (hd : (standard x 3).toSys.velocity D = ((standard x 3).toSys.wtInf id).map conj)
    (hl : conj (leftLog x) = leftLog x)
    (hv : ∀ j, conj (pathLi j x) = pathLi j x) :
    (standard x 3).toSys.velocityR D 3 0 =
      12 * pathLi 2 x - 12 * leftLog x * pathLi 1 x + 4 * leftLog x ^ 2 * pathLi 0 x := by
  rw [transition _ D hd (standard_deg x 3)
    (swap (leftLog x) (pathLi 0 x) (pathLi 1 x) (pathLi 2 x)),central]
  · rw [standard_block,conjugate_block hl (hv 0) (hv 1) (hv 2),swap_mul]
  · rw [standard_block,conjugate_block hl (hv 0) (hv 1) (hv 2),swap_inv]

end Cubic
end Polylog.Power
