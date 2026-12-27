import Power.Valuation
import Power.Dimension

/-!
# Triangular families of odd rational arguments

The common logarithmic coordinate at 2 vanishes on odd/odd fractions
and detects their complements. Distinct largest valuation coordinates
then separate the members, even when smaller prime divisors overlap.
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

structure OddRatio (a b : ℕ) (p : Nat.Primes) : Prop where
  pos : 0 < a
  lt : a < b
  num : Odd a
  den : Odd b
  tag : padicValNat p.val a ≠ padicValNat p.val b
  larger : ∀ q : Nat.Primes, p.val < q.val → padicValNat q.val a = padicValNat q.val b

variable {a b : ℕ} {p : Nat.Primes} {x : ℂˣ}

theorem odd_val {a : ℕ} (ha : Odd a) : padicValNat 2 a = 0 :=
  padicValNat.eq_zero_of_not_dvd (by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr ha)

theorem OddRatio.test (h : OddRatio a b p) (hx : (x:ℂ) = (a:ℂ)/b) (q : Nat.Primes) :
    symbol x (valuation q,valuation twoPrime) =
      ((padicValNat q.val a:ℚ) - (padicValNat q.val b:ℚ)) *
        -(padicValNat 2 (b-a):ℚ) := by
  have hb := h.pos.trans h.lt
  have left (r : Nat.Primes) : (valuation r).val (leftLog x) =
      (padicValNat r.val a:ℚ)-(padicValNat r.val b:ℚ) := by
    rw [leftLog,hx,valuation_log r h.pos.ne' hb.ne']
  simp only [symbol,left,valuation_right twoPrime hx h.lt,show twoPrime.val=2 from rfl,
    odd_val h.num,odd_val h.den,Nat.cast_zero,sub_zero,zero_sub,zero_mul]

theorem OddRatio.detect (h : OddRatio a b p) (hx : (x:ℂ) = (a:ℂ)/b) :
    symbol x (valuation p,valuation twoPrime) ≠ 0 := by
  have hd : 2 ∣ b-a := (h.den.tsub_odd h.num).two_dvd
  have hn : padicValNat 2 (b-a) ≠ 0 := by
    rw [Ne,padicValNat.eq_zero_iff]
    exact not_or.mpr ⟨by decide,not_or.mpr ⟨(Nat.sub_pos_of_lt h.lt).ne',not_not.mpr hd⟩⟩
  rw [h.test hx p]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.tag))
    (neg_ne_zero.mpr (by exact_mod_cast hn))

theorem OddRatio.zero (h : OddRatio a b p) (hx : (x:ℂ) = (a:ℂ)/b)
    (q : Nat.Primes) (hq : p.val < q.val) :
    symbol x (valuation q,valuation twoPrime) = 0 := by
  rw [h.test hx q,h.larger q hq,sub_self,zero_mul]

theorem fraction_point (hx : (x:ℂ) = (a:ℂ)/b) (ha : 0 < a) (hb : a < b) : Point x := by
  apply point_iff_closed.mpr
  constructor
  · rw [hx]
    exact qbar.div_mem (qbar.natCast_mem _) (qbar.natCast_mem _)
  · rw [hx,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast ha.trans hb)).mpr (by exact_mod_cast hb.le)

theorem odd_symbols {ι : Type} {p : ι → Nat.Primes} (hi : Function.Injective p)
    {a b : ι → ℕ} {x : ι → ℂˣ} (h : ∀ i, OddRatio (a i) (b i) (p i))
    (hx : ∀ i, (x i:ℂ) = (a i:ℂ)/b i) :
    LinearIndependent ℚ (fun i => symbol (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  by_contra hn
  obtain ⟨i,hi',hm⟩ := Finset.exists_max_image (s.filter (fun i => c i ≠ 0))
    (fun i => (p i).val) ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
  obtain ⟨his,hci⟩ := Finset.mem_filter.mp hi'
  have he := congrFun hc (valuation (p i),valuation twoPrime)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i his] at he
  · exact mul_ne_zero hci ((h i).detect (hx i)) he
  intro k hk hki
  by_cases e : c k = 0
  · simp [e]
  have hl : (p k).val < (p i).val :=
    lt_of_le_of_ne (hm k (Finset.mem_filter.mpr ⟨hk,e⟩))
      (fun eq => hki (hi (Subtype.ext eq)))
  rw [Pi.smul_apply,(h k).zero (hx k) _ hl,smul_zero]

theorem OddRatio.prime_power (p : Nat.Primes) (hp : p.val ≠ 2)
    (ha : Odd a) (ha' : a < p.val) (d : ℕ) (hd : 0 < d) : OddRatio a (p.val^d) p := by
  have hpos : 0 < a := by have := Nat.odd_iff.mp ha; omega
  refine ⟨hpos,ha'.trans_le (Nat.le_self_pow hd.ne' _),ha,
    (p.prop.odd_of_ne_two hp).pow,?_,?_⟩
  · have h1 : padicValNat p.val a = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hpos ha')
    rw [h1,ne_comm,Ne,padicValNat.eq_zero_iff]
    exact not_or.mpr ⟨p.prop.one_lt.ne',not_or.mpr
      ⟨pow_ne_zero _ p.prop.ne_zero,not_not.mpr (dvd_pow_self _ hd.ne')⟩⟩
  · intro q hq
    have h1 : ¬ q.val ∣ a := Nat.not_dvd_of_pos_of_lt hpos (ha'.trans hq)
    have h2 : ¬ q.val ∣ p.val ^ d := fun he =>
      (Nat.not_dvd_of_pos_of_lt p.prop.pos hq) (q.prop.dvd_of_dvd_pow he)
    rw [padicValNat.eq_zero_of_not_dvd h1,padicValNat.eq_zero_of_not_dvd h2]

end Polylog.Power
