import DiskTower.Family

/-! # Elementary nonvanishing tests for odd and even weights on the unit circle -/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower
open Filter Topology

lemma tail_bound {f : ℕ → ℝ} {L : ℝ} (h : HasSum f L) (k : ℕ)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hf : ∀ j, |f (j+k)| ≤ b j - b (j+1)) :
    |L - ∑ i ∈ Finset.range k, f i| ≤ b 0 := by
  apply le_of_tendsto' ((hasSum_nat_add_iff' k).mpr h).tendsto_sum_nat.abs
  intro n
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (hb n)

lemma cubic_bound {t : ℝ} (ht : 1 ≤ t) :
    1 / (t+1)^3 ≤ 1 / (4*t) - 1 / (4*(t+1)) := by
  have h0 : 0 < t := by linarith
  have h : 1 / (4*t) - 1 / (4*(t+1)) = 1 / (4*t*(t+1)) := by field_simp;ring
  rw [h]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t-1)]) (by positivity)

lemma cubic_tail {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    1 / ((j:ℝ)+2)^n ≤ 1 / (4*(j+1:ℝ)) - 1 / (4*((j:ℝ)+1+1)) := by
  rw [show (j:ℝ)+2=j+1+1 by ring]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) j)] : (1:ℝ) ≤ j+1+1)
      hn)).trans (cubic_bound (by simp))

lemma cubic_tail_four {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (2 / ((j:ℝ)+4))^n ≤ 2 / (j+3:ℝ) - 2 / ((j:ℝ)+1+3) := by
  have h := cubic_bound (show (1:ℝ) ≤ j+3 by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have h0 : (2:ℝ) / ((j:ℝ)+4) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  refine (pow_le_pow_of_le_one (by positivity) h0 hn).trans ?_
  rw [div_pow,show (j:ℝ)+4=j+3+1 by ring,show (j:ℝ)+1+3=j+3+1 by ring]
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8) using 1
  · ring
  · rw [mul_sub];congr 1 <;> field_simp <;> norm_num

lemma imaginary_pow {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    |(z^k).im| ≤ (k:ℝ) * |z.im| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Complex.mul_im,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 := (Complex.abs_re_le_norm (z^k)).trans (by rw [norm_pow,hz,one_pow])
    have h2 := (Complex.abs_re_le_norm z).trans hz.le
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1)
      ((mul_le_of_le_one_right (abs_nonneg _) h2).trans ih)

variable {x : ℂˣ} {m : ℕ}

lemma path_re_sum (hx : ‖(x:ℂ)‖ = 1) :
    HasSum (fun k : ℕ => ((x:ℂ)^k).re / (k:ℝ)^(m+2)) (pathLi (m+1) x).re := by
  simpa only [Complex.reCLM_apply,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.div_ofReal_re] using Complex.reCLM.hasSum
      (hasSum_pathLi hx.le (m+1) (by omega))

lemma path_im_sum (hx : ‖(x:ℂ)‖ = 1) :
    HasSum (fun k : ℕ => ((x:ℂ)^k).im / (k:ℝ)^(m+2)) (pathLi (m+1) x).im := by
  simpa only [Complex.imCLM_apply,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.div_ofReal_im] using Complex.imCLM.hasSum
      (hasSum_pathLi hx.le (m+1) (by omega))

lemma abs_re_pow {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) : |(z^k).re| ≤ 1 :=
  (Complex.abs_re_le_norm (z^k)).trans (by rw [norm_pow,hz,one_pow])

lemma real_main (hx : ‖(x:ℂ)‖ = 1) (hb : 1/2 ≤ |(x:ℂ).re|) (hm : 1 ≤ m) :
    (pathLi (m+1) x).re ≠ 0 := by
  have h := tail_bound (path_re_sum (m:=m) hx) 2
    (fun j => 1/(4*(j+1:ℝ))) (fun _ => by positivity) (by
      intro j
      rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((↑(j+2:ℕ)):ℝ)^(m+2))]
      have h := div_le_div_of_nonneg_right (abs_re_pow hx (j+2))
        (show (0:ℝ) ≤ ((↑(j+2:ℕ)):ℝ)^(m+2) by positivity)
      refine h.trans ?_
      push_cast
      exact cubic_tail (n:=m+2) (by omega) j)
  intro he
  norm_num [he,Finset.sum_range_succ] at h
  linarith

lemma imaginary_main (hx : ‖(x:ℂ)‖ = 1) (hb : (x:ℂ).im ≠ 0) (hm : 2 ≤ m) :
    (pathLi (m+1) x).im ≠ 0 := by
  have h := tail_bound (path_im_sum (m:=m) hx) 2
    (fun j => |(x:ℂ).im| * (1/(4*(j+1:ℝ)))) (fun _ => by positivity) (by
      intro j
      rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((↑(j+2:ℕ)):ℝ)^(m+2)),← mul_sub]
      refine (div_le_div_of_nonneg_right (imaginary_pow hx (j+2)) (by positivity)).trans ?_
      push_cast
      rw [show ((j:ℝ)+2) * |(x:ℂ).im| / ((j:ℝ)+2)^(m+2) =
        |(x:ℂ).im| * (1/((j:ℝ)+2)^(m+1)) by rw [pow_succ _ (m+1)];field_simp]
      exact mul_le_mul_of_nonneg_left (cubic_tail (n:=m+1) (by omega) j) (abs_nonneg _))
  intro he
  norm_num [he,Finset.sum_range_succ] at h
  linarith [abs_pos.mpr hb]

lemma real_quarter (hx : ‖(x:ℂ)‖ = 1) (hb : (x:ℂ).re = 0) (hm : 1 ≤ m) :
    (pathLi (m+1) x).re ≠ 0 := by
  have hh : (x:ℂ)⁻¹ = -(x:ℂ) := by
    rw [Complex.inv_eq_conj hx]
    apply Complex.ext <;> simp [hb]
  have h2 : (x:ℂ)^2 = -1 := by
    have e := inv_mul_cancel₀ x.ne_zero
    rw [hh,neg_mul,← sq] at e
    exact neg_eq_iff_eq_neg.mp e
  have h3 : ((x:ℂ)^3).re = 0 := by rw [pow_succ,h2,neg_one_mul,Complex.neg_re,hb,neg_zero]
  have h := tail_bound (path_re_sum (m:=m) hx) 4
    (fun j => (2 / (j+3:ℝ)) / 2^(m+2)) (fun _ => by positivity) (by
      intro j
      rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((↑(j+4:ℕ)):ℝ)^(m+2)),← sub_div]
      refine (div_le_div_of_nonneg_right (abs_re_pow hx (j+4)) (by positivity)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      push_cast
      rw [one_div,inv_mul_eq_div,← div_pow]
      exact cubic_tail_four (n:=m+2) (by omega) j)
  intro he
  norm_num [he,Finset.sum_range_succ,h2,h3,hb,abs_div] at h
  have hn : (0:ℝ)<2^(m+2) := by positivity
  field_simp at h
  linarith

end Tower
end Polylog.Power
