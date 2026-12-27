import Witness.Main

/-!
# Quantitative growth of the hierarchy witnesses

The bound holds for every N ≥ 2, including outside the range of the
Fourier sign argument. It follows from the pointwise Jensen maximum.
-/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n N M : ℕ}

private lemma factor_bound (hN : 1 < N) (x : Space n)
    (z : Signs n → ℂ) (hz : ∀ e, ‖z e‖ = (N:ℝ)⁻¹) :
    (N - 1 : ℝ)^(2^n : ℕ) ≤ ‖∏ e : Signs n, head N x * (1 + z e)‖ ∧
    ‖∏ e : Signs n, head N x * (1 + z e)‖ ≤ (N + 1 : ℝ)^(2^n : ℕ) := by
  have hp : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hne : (N:ℝ) ≠ 0 := by linarith
  have pair (e : Signs n) :
      (N - 1 : ℝ) ≤ ‖head N x * (1 + z e)‖ ∧ ‖head N x * (1 + z e)‖ ≤ (N + 1 : ℝ) := by
    rw [mul_add, mul_one]
    have hu : ‖head N x * z e‖ = 1 := by
      rw [norm_mul, head_norm, hz, mul_inv_cancel₀ hne]
    have hlow := norm_sub_norm_le (head N x) (-(head N x * z e))
    have hhi := norm_add_le (head N x) (head N x * z e)
    rw [head_norm, norm_neg, hu, sub_neg_eq_add] at hlow
    rw [head_norm, hu] at hhi
    exact ⟨hlow,hhi⟩
  rw [norm_prod]
  have hpw (c : ℝ) : (∏ _ : Signs n, c) = c^(2^n : ℕ) := by
    simp [Signs]
  rw [← hpw, ← hpw]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hp.le) (fun e _ => (pair e).1),
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => (pair e).2)⟩

lemma inner_bounds (hN : 1 < N) (x : Space n) :
    (2:ℝ)^n * log (N - 1 : ℝ) ≤ inner (P n N) x ∧
      inner (P n N) x ≤ (2:ℝ)^n * log (N + 1 : ℝ) := by
  have ha := factor_bound hN x (phase ((N:ℝ)⁻¹) x) (phase_norm (by positivity) x)
  have hb := factor_bound hN x (fun e => -phase ((N:ℝ)⁻¹) x e)
    (fun e => by rw [norm_neg, phase_norm (by positivity)])
  rw [← eval_A hN x] at ha
  simp only [← sub_eq_add_neg] at hb
  rw [← eval_B hN x] at hb
  unfold Boyd.Low.inner
  rw [slice_P, Polynomial.mahlerMeasure_C_mul_X_add_C (B_ne hN x)]
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : 0 < (N - 1 : ℝ)^(2^n : ℕ) := pow_pos (sub_pos.mpr hn) _
  have hlow := log_le_log hp (ha.1.trans (le_max_right ‖pointValue (B n N) x‖ ‖pointValue (A n N) x‖))
  have hhigh := log_le_log (hp.trans_le (ha.1.trans (le_max_right _ _))) (max_le hb.2 ha.2)
  rw [Real.log_pow] at hlow hhigh
  push_cast at hlow hhigh
  exact ⟨hlow,hhigh⟩

private lemma integral_constant (n : ℕ) (c : ℝ) : (∫ _ : Space n, c ∂box n) = c := by
  have h01 : (0 : Fin n → ℝ) ≤ 1 := fun _ => zero_le_one
  simp [box,Cube,Measure.real,Real.volume_Icc_pi_toReal h01]

theorem bounds (n : ℕ) (hN : 1 < N) :
    (2:ℝ)^n * log (N - 1 : ℝ) ≤ logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) ∧
    logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) ≤ (2:ℝ)^n * log (N + 1 : ℝ) := by
  let _ : IsFiniteMeasure (box n) := by rw [box_pi]; infer_instance
  obtain ⟨hi,he⟩ := Boyd.Low.jensen (P n N)
  rw [he]
  constructor
  · refine (integral_constant n _).symm.le.trans ?_
    exact integral_mono (integrable_const _) hi (fun x => (inner_bounds hN x).1)
  · refine le_trans ?_ (integral_constant n _).le
    exact integral_mono hi (integrable_const _) (fun x => (inner_bounds hN x).2)

/-- Steps of length at least three give distinct, strictly increasing values. -/
theorem step_three (n : ℕ) (hN : 1 < N) (hM : N + 3 ≤ M) :
    logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) <
      logMahlerMeasure ((P n M).map (Int.castRingHom ℂ)) := by
  have hm : (N : ℝ) + 3 ≤ M := by exact_mod_cast hM
  refine lt_of_le_of_lt (bounds n hN).2 (lt_of_lt_of_le ?_ (bounds n (N := M) (by omega)).1)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) (by linarith)) (by positivity)

/-- The witnesses are unbounded above, with the threshold for the exact formula included. -/
theorem unbounded (n : ℕ) (b : ℝ) :
    ∃ N : ℕ, 2^(n+1) ≤ N ∧ b < logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (b / 2^n) + 1)
  let N := max m (2^(n+1))
  have hN : 2^(n+1) ≤ N := le_max_right _ _
  have h : (m:ℝ) ≤ N := by exact_mod_cast (le_max_left m (2^(n+1)))
  refine ⟨N,hN,lt_of_lt_of_le ?_ (bounds n (N_gt_one hN)).1⟩
  rw [mul_comm, ← div_lt_iff₀ (by positivity : (0:ℝ) < 2^n),
      ← Real.exp_lt_exp, Real.exp_log (by linarith [Real.exp_pos (b / 2^n)] : (0:ℝ) < N-1)]
  linarith

/-! Each signed factor is a monomial times N plus a single character.
After fixing all coordinates except one, Jensen gives log N exactly. -/

private lemma fac_norm (hN : 1 < N) (x : Space n) (e : Signs n) (s : ℂ) :
    ‖head N x * (1 + s * phase ((N:ℝ)⁻¹) x e)‖ =
      ‖(N:ℂ) + s * word x e‖ := by
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [norm_mul, head_norm]
  nth_rw 1 [← Complex.norm_natCast]
  rw [← norm_mul]
  congr 1
  rw [phase,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp

lemma norm_A (hN : 1 < N) (x : Space n) :
    ‖pointValue (A n N) x‖ = ∏ e : Signs n, ‖(N:ℂ) + 1 * word x e‖ := by
  rw [eval_A hN x,norm_prod]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simpa only [one_mul] using fac_norm hN x e 1

lemma norm_B (hN : 1 < N) (x : Space n) :
    ‖pointValue (B n N) x‖ = ∏ e : Signs n, ‖(N:ℂ) + (-1) * word x e‖ := by
  rw [eval_B hN x,norm_prod]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simpa only [neg_one_mul,sub_eq_add_neg] using fac_norm hN x e (-1)

private lemma word_succ (y : ℝ) (x : Space n) (e : Signs (n+1)) :
    word (separate n (y,x)) e =
      flip (Boyd.Low.arc y) (e 0) * word x (e ∘ Fin.succ) := by
  have h : torusPoint (separate n (y,x)) = Fin.cons (Boyd.Low.arc y) (torusPoint x) := by
    funext i
    cases i using Fin.cases <;>
      simp [separate,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        torusPoint, Boyd.Low.arc]
  unfold word
  rw [h,Fin.prod_univ_succ]
  simp

private lemma log_character (hN : 1 < N) (z : ℂ) (hz : ‖z‖ = 1) (b : Bool) :
    let f := fun y => Real.log ‖(N:ℂ)+z*flip (Boyd.Low.arc y) b‖
    Integrable f segment ∧ (∫ y, f y ∂segment) = Real.log N := by
  let p : Polynomial ℂ := if b then Polynomial.C z * Polynomial.X + Polynomial.C (N:ℂ)
    else Polynomial.C (N:ℂ) * Polynomial.X + Polynomial.C z
  have hma : p.mahlerMeasure = (N:ℝ) := by
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
    have hN' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN.le
    unfold p
    cases b
    · simp only [Bool.false_eq_true, ite_false, Polynomial.mahlerMeasure_C_mul_X_add_C hn,
        Complex.norm_natCast,hz,max_eq_left hN']
    · simp only [ite_true, Polynomial.mahlerMeasure_C_mul_X_add_C hz', Complex.norm_natCast,
        hz,max_eq_right hN']
  have he (y : ℝ) : ‖(N:ℂ)+z*flip (Boyd.Low.arc y) b‖ = ‖p.eval (Boyd.Low.arc y)‖ := by
    have hu : ‖Boyd.Low.arc y‖ = 1 := by
      simpa only [Boyd.Low.arc,Complex.ofReal_mul,Complex.ofReal_ofNat] using
        Complex.norm_exp_ofReal_mul_I (2*π*y)
    have hc : conj (Boyd.Low.arc y) * Boyd.Low.arc y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
    cases b
    · simp only [p,flip,Bool.false_eq_true,ite_false,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_X]
      calc
        _ = ‖((N:ℂ) + z * conj (Boyd.Low.arc y))*Boyd.Low.arc y‖ := by
          rw [norm_mul,hu,mul_one]
        _ = _ := by rw [add_mul,mul_assoc,hc,mul_one]
    · simp [p,flip,add_comm]
  dsimp only
  simp_rw [he]
  rw [unit_integral,Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,hma]
  exact ⟨unit_integrable _,rfl⟩

private lemma products_measure (hN : 1 < N) (s : ℂ) (hs : ‖s‖ = 1)
    (Z : Poly (n+1)) (hZ : ∀ x, ‖pointValue Z x‖ = ∏ e : Signs (n+1), ‖(N:ℂ) + s*word x e‖) :
    logMahlerMeasure (Z.map (Int.castRingHom ℂ)) = (2:ℝ)^(n+1) * log N := by
  have he (x : Space n) : inner Z x = (2:ℝ)^(n+1) * log N := by
    let f (e : Signs (n+1)) (y : ℝ) :=
      log ‖(N:ℂ) + (s * word x (e ∘ Fin.succ)) * flip (Boyd.Low.arc y) (e 0)‖
    have hterm (e : Signs (n+1)) :
        Integrable (f e) segment ∧ (∫ y, f e y ∂segment) = log N :=
      log_character hN _ (by rw [norm_mul,hs,word_norm,one_mul]) _
    have hrow (y : ℝ) : sample Z (separate n (y,x)) = ∑ e, f e y := by
      unfold sample
      rw [hZ,Real.log_prod]
      · apply Finset.sum_congr rfl
        intro e _
        rw [word_succ]
        unfold f
        congr 2
        ring
      · intro e _
        apply norm_ne_zero_iff.mpr
        intro eq
        have ep := congrArg norm (eq_neg_of_add_eq_zero_left eq)
        rw [Complex.norm_natCast,norm_neg,norm_mul,hs,word_norm,one_mul] at ep
        exact (show (1:ℝ) < N by exact_mod_cast hN).ne ep.symm
    rw [← inner_eq]
    simp_rw [hrow]
    rw [integral_finsetSum Finset.univ (fun e _ => (hterm e).1)]
    simp_rw [fun e => (hterm e).2]
    simp [Signs]
  rw [(Boyd.Low.jensen Z).2]
  simp_rw [he]
  exact integral_constant _ _

theorem exact_Q (hn : 1 ≤ n) (hN : 1 < N) :
    logMahlerMeasure ((Q n N).map (Int.castRingHom ℂ)) = (2:ℝ)^(n+1) * log N := by
  cases n with
  | zero => omega
  | succ n =>
    have hq (x : Space (n+1)) : sample (Q (n+1) N) x =
        sample (A (n+1) N) x + sample (B (n+1) N) x := by
      unfold sample
      rw [eval_Q,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (A_ne hN x))
        (norm_ne_zero_iff.mpr (B_ne hN x))]
    have ha := products_measure (n:=n) hN 1 norm_one _ (norm_A hN)
    have hb := products_measure (n:=n) hN (-1) (by simp) _ (norm_B hN)
    change (∫ x, sample (Q (n+1) N) x ∂box (n+1)) = _
    simp_rw [hq]
    rw [integral_add (Boyd.Low.integrable _) (Boyd.Low.integrable _)]
    change logMahlerMeasure ((A (n+1) N).map (Int.castRingHom ℂ)) +
      logMahlerMeasure ((B (n+1) N).map (Int.castRingHom ℂ)) = _
    rw [ha,hb,pow_succ (2:ℝ) (n+1)]
    ring

theorem exact_P (hn : 1 ≤ n) (hN : 2^(n+1) ≤ N) :
    logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) =
      (2:ℝ)^n * log N + (2:ℝ)^(2*n)/π^n *
         ∑' j : ℕ, (-1:ℝ)^(j*n)*((N:ℝ)⁻¹)^(2*j+1)/(2*(j:ℝ)+1)^(n+1) := by
  have eq := (explicit n N hN).2.2
  rw [exact_Q hn (N_gt_one hN),pow_succ (2:ℝ) n,pow_succ (2:ℝ) (2*n)] at eq
  linear_combination eq / 2

/-! Sharp multiplicative bounds under changing the integer parameter. -/

private lemma transfer_factor (hN : 1 < N) (hM : N ≤ M) (z : ℂ) (hz : ‖z‖ = 1) :
    (M + 1 : ℝ)/(N + 1 : ℝ) * ‖(N:ℂ) + z‖ ≤ ‖(M:ℂ) + z‖ := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hm : (N:ℝ) ≤ M := by exact_mod_cast hM
  have ht : 0 ≤ (M - N : ℝ) * (M * N - 1 : ℝ) * (1 - z.re) := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (hn.le.trans hm) hn.le)))
      (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz.le))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (N + 1:ℝ))).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,
    Complex.normSq_add,← Complex.sq_norm z,hz,one_pow,← Complex.sq_norm (M:ℂ),
    ← Complex.sq_norm (N:ℂ),Complex.norm_natCast,Complex.norm_natCast,
    Complex.mul_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_re,
    Complex.natCast_im,Complex.natCast_im, Complex.conj_re]
  linarith only [ht]

private lemma prod_transfer (hN : 1 < N) (hM : N ≤ M) (x : Space n)
    (s : ℂ) (hs : ‖s‖ = 1) :
    ((M + 1 : ℝ)/(N + 1 : ℝ))^(2^n : ℕ) *
      (∏ e : Signs n, ‖(N:ℂ) + s*word x e‖) ≤
      ∏ e : Signs n, ‖(M:ℂ) + s*word x e‖ := by
  have hw (c : ℝ) : ∏ _ : Signs n, c = c^(2^n : ℕ) := by simp [Signs]
  rw [← hw, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ => by positivity) fun e _ => ?_
  exact transfer_factor hN hM _ (by rw [norm_mul, hs, word_norm, one_mul])

lemma difference_lower (n : ℕ) (hN : 1 < N) (hM : N ≤ M) :
    (2:ℝ)^n * log ((M + 1 : ℝ)/(N + 1 : ℝ)) ≤
       logMahlerMeasure ((P n M).map (Int.castRingHom ℂ)) -
       logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) := by
  have hm : 1 < M := hN.trans_le hM
  have h (x : Space n) : (2:ℝ)^n * log ((M + 1 : ℝ)/(N + 1 : ℝ)) ≤
      inner (P n M) x - inner (P n N) x := by
    unfold Boyd.Low.inner
    rw [slice_P,slice_P,Polynomial.mahlerMeasure_C_mul_X_add_C (B_ne hm x),
      Polynomial.mahlerMeasure_C_mul_X_add_C (B_ne hN x)]
    rw [le_sub_iff_add_le]
    have hp : 0 < max ‖pointValue (B n N) x‖ ‖pointValue (A n N) x‖ :=
      (norm_pos_iff.mpr (B_ne hN x)).trans_le (le_max_left _ _)
    have hr : 0 < ((M + 1 : ℝ)/(N + 1 : ℝ))^(2^n : ℕ) := by positivity
    have e : log (((M + 1 : ℝ)/(N + 1 : ℝ))^(2^n : ℕ)) =
        (2:ℝ)^n * log ((M + 1 : ℝ)/(N + 1 : ℝ)) := by rw [log_pow]; norm_num
    rw [← e, ← log_mul hr.ne' hp.ne']
    apply log_le_log (mul_pos hr hp)
    rw [mul_max_of_nonneg _ _ hr.le,norm_A hN,norm_B hN,norm_A hm,norm_B hm]
    exact max_le_max (prod_transfer hN hM x _ (by simp)) (prod_transfer hN hM x _ norm_one)
  let _ : IsFiniteMeasure (box n) := by rw [box_pi]; infer_instance
  obtain ⟨hmi,hmj⟩ := Boyd.Low.jensen (P n M)
  obtain ⟨hni,hnj⟩ := Boyd.Low.jensen (P n N)
  rw [hmj,hnj,←integral_sub hmi hni]
  refine (integral_constant n _).symm.le.trans ?_
  exact integral_mono (integrable_const _) (hmi.sub hni) h

theorem strict (n : ℕ) (hN : 1 < N) (hM : N < M) :
    logMahlerMeasure ((P n N).map (Int.castRingHom ℂ)) <
    logMahlerMeasure ((P n M).map (Int.castRingHom ℂ)) := by
  have hi : (1:ℝ) < (M + 1 : ℝ)/(N + 1 : ℝ) := by
    rw [one_lt_div (by positivity : (0:ℝ) < N+1)]
    exact add_lt_add_left (by exact_mod_cast hM : (N:ℝ) < M) _
  exact sub_pos.mp ((mul_pos (by positivity) (log_pos hi)).trans_le
    (difference_lower n hN hM.le))

end Witness
