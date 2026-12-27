import Poly.Rows

/-!
# Descent of linear relations of periods with rational Betti coordinates

Each number is read from a single homogeneous de Rham row. Transporting
the equation to all conjugates of a degree cocharacter and then taking its
highest coefficient leaves a simultaneous equation for all field
automorphisms of the numbers involved. Galois descent now applies.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix Finset

noncomputable section
namespace Polylog

variable {ι n : Type} [DecidableEq n] [Fintype n]
variable [GeometricGeneric]

theorem transported (p : TMatrix n) (hp : HGeometric p.toSys)
    (s : Finset ι) (a : ι → n) (v : ι → n → ℚ) (c : ι → qbar)
    (h : ∑ i ∈ s, (c i : ℂ) * readCoord (a i) (v i) p.P = 0)
    (σ : GalC) (t : ℂˣ) :
    ∑ i ∈ s, (c i : ℂ) * readCoord (a i) (v i) (move p σ t) = 0 := by
  let F (M : GL n ℂ) := ∑ i ∈ s, (c i : ℂ) * readCoord (a i) (v i) M
  have reg : Regular F := by unfold F readCoord; fun_prop
  have equiv : EquivariantOver qbar F := by
    intro τ hτ M
    dsimp only [F,readCoord]
    rw [twist_complex,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,show τ (c i) = (c i:ℂ) from hτ (c i),map_sum]
    exact congrArg ((c i:ℂ) * ·) (Finset.sum_congr rfl fun j _ => by
      rw [map_mul,map_ratCast]
      rfl)
  exact reg.eq_zero_of_mem_zClosureOver equiv (by rintro _ rfl;exact h)
    (move_closure p σ hp t)

theorem maximal_relation {s : Finset ι} {d : ι → ℤ} {x : ι → ℂ}
    (hx : ∀ i∈s, Period (d i) (x i)) (c : ι → qbar)
    (h : ∑ i ∈ s, (c i : ℂ) * x i = 0)
    {r : ℤ} (hr : ∀ i∈s, d i ≤ r) (σ : GalC) :
    ∑ i ∈ s, (if d i=r then σ (x i) * (c i:ℂ) else 0) = 0 := by
  classical
  obtain ⟨n,p,hp,hn,mem⟩ := together hx
  choose! a v hv using fun i hi => (mem i hi).witness
  have zero : ∑ i ∈ s, (c i:ℂ) * readCoord (a i) (v i) p.P = 0 :=
    (Finset.sum_congr rfl fun i hi => by rw [(hv i hi).2]).trans h
  have eq : (fun t => ∑ i ∈ s, (c i:ℂ) * readCoord (a i) (v i) (move p σ t)) = 0 :=
    funext (transported p hp s a v c zero σ)
  have ht := congrArg (wtCoeff r) eq
  rw [map_zero,coeff_sum s (fun i => (c i:ℂ))
    (fun i t => readCoord (a i) (v i) (move p σ t))] at ht
  have hnz : tatePeriod * σ (tatePeriod⁻¹) ≠ 0 :=
    mul_ne_zero tatePeriod_ne_zero ((map_ne_zero_iff σ σ.injective).mpr
      (inv_ne_zero tatePeriod_ne_zero))
  apply (mul_right_inj' (zpow_ne_zero r hnz)).mp
  rw [Finset.mul_sum,mul_zero]
  conv_rhs => rw [← ht]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hdeg,hval⟩ := hv i hi
  rcases (hr i hi).eq_or_lt with he|hlt
  · rw [ite_eq_left he, ← hdeg.trans he,read_top,hval]
    ring
  · rw [ite_eq_right hlt.ne,read_above p σ _ _ (hdeg.trans_lt hlt),mul_zero,mul_zero]

/-- Rational independence inside each degree gives algebraic-coefficient
linear independence even when all degrees are taken together. -/
theorem graded_descent {d : ι → ℤ} {x : ι → ℂ}
    (hx : ∀ i, Period (d i) (x i))
    (li : ∀ r, LinearIndependent ℚ (fun i : {i // d i=r} => x i.val)) :
    LinearIndependent qbar x := by
  classical
  rw [linearIndependent_iff']
  intro s c e j hj
  by_contra ne
  let S := s.filter (fun i => c i≠0)
  have hne : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,ne⟩⟩
  have ez : ∑ i ∈ S, (c i:ℂ) * x i=0 := by
    calc
      _ = ∑ i ∈ s, c i • x i := by
        exact Finset.sum_filter_of_ne (s:=s) (f:=fun i => c i • x i)
          (p:=fun i => c i≠0) (fun i _ hi he => hi (by rw [he,zero_smul]))
      _ = 0 := e
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image d hne
  let I := S.subtype (fun i => d i=d a)
  have zero : ∀ σ : GalC, Fixes σ ℚ →
      ∑ i ∈ I, σ (x i.val) * (c i.val:ℂ) = 0 := by
    intro σ _
    have h := maximal_relation (s:=S) (fun i _ => hx i) c ez hmax σ
    rw [← Finset.sum_filter] at h
    exact (Finset.sum_subtype_eq_sum_filter (s:=S)
      (fun i => σ (x i) * (c i:ℂ)) (p:=fun i => d i=d a)).trans h
  have za := eq_zero_of_conjugates (li (d a)) (a:=fun i => (c i.val:ℂ)) zero
    ⟨a,rfl⟩ (by simpa [I] using ha)
  exact (mem_filter.mp ha).2 (Subtype.ext za)

end Polylog
