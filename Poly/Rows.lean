import Poly.Orbit
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Tensor

/-!
# Simultaneous row coordinates on the comparison torsor
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open Matrix

noncomputable section
namespace Polylog

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def Reads (p : TMatrix n) (d : ℤ) (z : ℂ) : Prop :=
  ∃ i : n, p.deg i=d ∧ ∃ v ∈ p.bet, v i=z

def Period (d : ℤ) (z : ℂ) : Prop :=
  ∃ n : FI, ∃ p : TMatrix n, HGeometric p.toSys ∧ Reads p d z

theorem Reads.left {d : ℤ} {z : ℂ} {p : TMatrix n} (h : Reads p d z) (q : TMatrix m) :
    Reads (p.sum q) d z := by
  obtain ⟨i,hi,v,hv,hz⟩ := h
  refine ⟨.inl i,hi,Sum.elim v 0,?_,hz⟩
  rw [TMatrix.mem_sum_bet]
  exact ⟨hv,zero_mem _⟩

theorem Reads.right {d : ℤ} {z : ℂ} {q : TMatrix m} (h : Reads q d z) (p : TMatrix n) :
    Reads (p.sum q) d z := by
  obtain ⟨i,hi,v,hv,hz⟩ := h
  refine ⟨.inr i,hi,Sum.elim 0 v,?_,hz⟩
  rw [TMatrix.mem_sum_bet]
  exact ⟨zero_mem _,hv⟩

theorem Period.one : Period 0 1 := by
  refine ⟨.of Unit,TMatrix.tate 0,?_,(),rfl,_,TMatrix.col_mem_bet _ (),?_⟩
  · rw [TMatrix.tate_zero_toSys]
    exact .unit
  · change (TMatrix.tate 0).P () () = 1
    rw [TMatrix.tate_P_apply,zpow_zero]

variable {ι : Type}

theorem together {s : Finset ι} {d : ι → ℤ} {x : ι → ℂ}
    (h : ∀ i∈s, Period (d i) (x i)) :
    ∃ n : FI, ∃ p : TMatrix n, HGeometric p.toSys ∧ Nonempty n ∧
      ∀ i∈s, Reads p (d i) (x i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨.of Unit,TMatrix.tate 0,?_,⟨()⟩,by simp⟩
    rw [TMatrix.tate_zero_toSys]
    exact .unit
  | @insert i s hi ih =>
    obtain ⟨n,p,hp,⟨j⟩,hs⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    obtain ⟨m,q,hq,hr⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨.of (n ⊕ m),p.sum q,?_,⟨.inl j⟩,?_⟩
    · rw [TMatrix.sum_toSys]
      exact (archRule qbar).closed.sum hp hq
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hr.right p
      · exact (hs a ha).left q

def readCoord (i : n) (c : n → ℚ) (M : GL n ℂ) : ℂ :=
  ∑ j, M i j * (c j:ℂ)

theorem Reads.witness {d : ℤ} {z : ℂ} {p : TMatrix n} (h : Reads p d z) :
    ∃ i : n, ∃ c : n → ℚ, p.deg i=d ∧ readCoord i c p.P=z := by
  obtain ⟨i,hi,v,hv,hz⟩ := h
  obtain ⟨c, rfl⟩ := (TMatrix.mem_bet_iff_mulVec ..).mp hv
  exact ⟨i,c,hi,hz⟩

theorem coeff_sum {r : ℤ} {α : Type} (s : Finset α)
    (a : α → ℂ) (f : α → ℂˣ → ℂ) :
    wtCoeff r (fun t => ∑ j ∈ s, a j * f j t) =
      ∑ j ∈ s, a j * wtCoeff r (f j) := by
  have h : (fun t => ∑ j ∈ s, a j * f j t) = ∑ j ∈ s, a j • f j := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem read_top (p : TMatrix n) (σ : GalC) (i : n) (c : n → ℚ) :
    wtCoeff (p.deg i) (fun t => readCoord i c (move p σ t)) =
      (tatePeriod * σ (tatePeriod⁻¹)) ^ p.deg i * σ (readCoord i c p.P) := by
  unfold readCoord
  simp_rw [mul_comm _ ((c _):ℂ)]
  rw [coeff_sum (f:=fun j t => move p σ t i j),map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [move_top,map_mul,map_ratCast]
  ring

theorem read_above (p : TMatrix n) (σ : GalC) (i : n) (c : n → ℚ) {r : ℤ}
    (hr : p.deg i < r) :
    wtCoeff r (fun t => readCoord i c (move p σ t)) = 0 := by
  unfold readCoord
  simp_rw [mul_comm _ ((c _):ℂ)]
  rw [coeff_sum (f:=fun j t => move p σ t i j)]
  exact Finset.sum_eq_zero fun j _ => by rw [move_above p σ _ _ hr,mul_zero]

end Polylog
