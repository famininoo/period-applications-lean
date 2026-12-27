import Poly.Quotient
import OAI.NumberTheory.Transcendence.MixedTate.ArchVelocity

/-!
# The conjugate velocity of the dilogarithm matrix
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Filter Topology
open scoped ComplexConjugate

namespace Polylog.Dilog

open Matrix
namespace Three
abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def block (t l a b : ℂ) : M := !![1,0,0; a,t,0; b,t*l,t^2]

def cross (l a b A B : ℂ) : M :=
  !![1,0,0; a+A,-1,0; b-B+l*A,-l,1]

def weight : M := Matrix.diagonal (fun i : Fin 3 => -2 * (i.val:ℂ))

theorem cross_mul (t l L a b A B : ℂ) :
    cross (l+L) a b A B * block t L A B = block (-t) l a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,cross,block] <;> ring

theorem central (l a b : ℂ) :
    ((cross (l+conj l) a b (conj a) (conj b) * weight *
      cross (conj l+l) (conj a) (conj b) a b) 2 0).im =
      8*(b.im-l.re*a.im) := by
  rw [Matrix.mul_apply]
  simp only [weight,Matrix.mul_diagonal]
  norm_num [Fin.sum_univ_succ,cross,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.mul_re,Complex.add_re]
  ring

theorem standard_block (x : ℂˣ) :
    (standard x 2).P.val =
      block tatePeriod (Complex.log (x:ℂ)) (pathLi 0 x) (pathLi 1 x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [standard_P,entry,block,Nat.factorial]

theorem conjugate_block (l a b : ℂ) :
    (block tatePeriod l a b).map conj =
      block (-tatePeriod) (conj l) (conj a) (conj b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block]

theorem transition (p : TMatrix (Fin 3)) (D : CDer)
    (hd : p.toSys.velocity D = (p.toSys.wtInf id).map conj)
    (hg : ∀ i, p.deg i = (i.val:ℤ))
    (Q R : M) (h1 : R * p.P.val = p.P.val.map conj)
    (h2 : Q * p.P.val.map conj = p.P.val) :
    p.toSys.velocityR D = Q * weight * R := by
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
    (hd : (standard x 2).toSys.velocity D = ((standard x 2).toSys.wtInf id).map conj) :
    ((standard x 2).toSys.velocityR D 2 0).im =
      8*((pathLi 1 x).im-(Complex.log (x:ℂ)).re*(pathLi 0 x).im) := by
  let l := Complex.log (x:ℂ)
  let a := pathLi 0 x
  let b := pathLi 1 x
  rw [transition _ D hd (standard_deg x 2)
    (cross (l+conj l) a b (conj a) (conj b)) (cross (conj l+l) (conj a) (conj b) a b),
    central]
  · unfold l a b
    rw [standard_block,conjugate_block,cross_mul]
  · unfold l a b
    rw [standard_block,conjugate_block,cross_mul,neg_neg]

end Three

theorem standard_pair [FreeLine] (hp : PathConjugates)
    {σ : GalC} {x y : ℂˣ} (he : σ x = y) (h : (x:ℂ) ∈ qbar)
    (hx : Tangent.Clear (liPole x)) (hy : Tangent.Clear (liPole y)) (n : ℕ) :
    HConjugate σ (standard x n).toSys (standard y n).toSys := by
  have hc := TMatrix.correspondence_matches HConjugateBase.closed σ
  exact hc.epi (OrdinaryPairs.liMatrix (K:=qbar) (@hp σ) hc he h n)
    (Frame.path_hom_clear hx n) (Frame.path_hom_clear hy n) (Frame.proj_surjective n)

end Polylog.Dilog
