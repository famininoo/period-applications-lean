import Dilog.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A totally real unequal-power solution is golden
-/

noncomputable section
namespace Polylog.Dilog

variable {a b : ℕ} {x y : ℝ}

private theorem pos_bound (hb : 0 < b) (hab : b < a) (hx : 0 < x)
    (he : x^a = (1-x)^b) : x < 1 := by
  by_contra! h
  have h' := congrArg abs he
  rw [abs_pow,abs_pow,abs_of_pos hx,abs_of_nonpos (by linarith : 1-x≤0),neg_sub] at h'
  have hl := pow_lt_pow_left₀ (show x-1<x by linarith) (by linarith) hb.ne'
  exact (hl.trans_le (pow_le_pow_right₀ h hab.le)).ne h'.symm

private theorem pos_exclude (hb : 0 < b) (hab : b < a) (hx : 0 < x) (hxy : x < y)
    (he : x^a = (1-x)^b) (hf : y^a = (1-y)^b) : False := by
  have hy := pos_bound hb hab (hx.trans hxy) hf
  have h1 := pow_lt_pow_left₀ hxy hx.le (hb.trans hab).ne'
  have h2 := pow_lt_pow_left₀ (show 1-y<1-x by linarith) (by linarith) hb.ne'
  exact h1.not_ge (by rw [he,hf]; exact h2.le)

private theorem other_negative (hb : 0 < b) (hab : b < a) (hx : 0 < x)
    (he : x^a = (1-x)^b) (hf : y^a = (1-y)^b) (hne : y≠x) : y < 0 := by
  rcases lt_trichotomy y 0 with hy|hy|hy
  · exact hy
  · rw [hy,zero_pow (hb.trans hab).ne',sub_zero,one_pow] at hf
    exact (zero_ne_one hf).elim
  · rcases lt_or_gt_of_ne hne with h|h
    · exact (pos_exclude hb hab hy h hf he).elim
    · exact (pos_exclude hb hab hx h he hf).elim

private theorem neg_condition (hab : b < a) (hx : x < 0) (he : x^a = (1-x)^b) :
    (-x)^(a-b) * ((-x)/(1+(-x)))^b = 1 := by
  have h := congrArg abs he
  rw [abs_pow,abs_pow,abs_of_neg hx,abs_of_pos (by linarith : 0<1-x)] at h
  rw [← sub_eq_add_neg,div_pow,← mul_div_assoc,← pow_add,Nat.sub_add_cancel hab.le,h,
    div_self (pow_ne_zero _ (by linarith))]

private theorem neg_exclude (hb : 0 < b) (hab : b < a) (hx : x < 0) (hy : y < 0)
    (hxy : x < y) (he : x^a = (1-x)^b) (hf : y^a = (1-y)^b) : False := by
  have hp : -y/(1+ -y) < -x/(1+ -x) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h1 := pow_lt_pow_left₀ (neg_lt_neg hxy) (neg_nonneg.mpr hy.le)
    (Nat.sub_pos_of_lt hab).ne'
  have h2 := pow_lt_pow_left₀ hp
    (div_nonneg (by linarith) (by linarith)) hb.ne'
  have hs := (mul_lt_mul_of_pos_right h1
    (pow_pos (show 0 < -y/(1+ -y) from div_pos (by linarith) (by linarith)) b)).trans_le
      (mul_le_mul_of_nonneg_left h2.le (pow_pos (neg_pos.mpr hx) (a-b)).le)
  rw [neg_condition hab hx he,neg_condition hab hy hf] at hs
  exact lt_irrefl _ hs

private theorem neg_unique (hb : 0 < b) (hab : b < a) (hx : x < 0) (hy : y < 0)
    (he : x^a = (1-x)^b) (hf : y^a = (1-y)^b) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (neg_exclude hb hab hx hy h he hf).elim
  · exact h
  · exact (neg_exclude hb hab hy hx h hf he).elim

theorem real_power_golden (hb : 0 < b) (hab : b < a) (hx : 0 < x) (hx1 : x < 1)
    (he : x^a = (1-x)^b) (hr : RealOrbit (x:ℂ)) : x^2+x=1 := by
  have hcx : (x:ℂ)^a = (1-(x:ℂ))^b := by exact_mod_cast he
  obtain ⟨hu,hu'⟩ := complement_units hb hab hcx
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ex : ∃ σ : Auto, σ (x:ℂ) ≠ (x:ℂ) := by
    by_contra! h
    rcases fixed_unit hu hn h with h|h
    · exact hx1.ne (by exact_mod_cast h)
    · have : x = -1 := by exact_mod_cast h
      linarith
  obtain ⟨τ,hτ⟩ := ex
  let r (σ : Auto) := (σ (x:ℂ)).re
  have er (σ : Auto) : σ (x:ℂ) = (r σ:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [hr,Complex.ofReal_im]
  have eq (σ : Auto) : r σ ^ a = (1-r σ)^b := by
    have hh := congrArg σ hcx
    rw [map_pow,map_pow,map_sub,map_one,er] at hh
    exact_mod_cast hh
  let y := r τ
  have hy : y < 0 := other_negative hb hab hx he (eq τ)
    (fun e => hτ ((er τ).trans (congrArg Complex.ofReal e)))
  have eo (σ : Auto) : σ (x:ℂ) = x ∨ σ (x:ℂ) = y := by
    rw [er]
    by_cases h : r σ = x
    · exact Or.inl (congrArg Complex.ofReal h)
    exact Or.inr (congrArg Complex.ofReal
      (neg_unique hb hab (other_negative hb hab hx he (eq σ) h) hy (eq σ) (eq τ)))
  have pair (σ : Auto) :
      (σ (x:ℂ) = x ∧ σ (y:ℂ) = y) ∨ (σ (x:ℂ) = y ∧ σ (y:ℂ) = x) := by
    have hey : σ (y:ℂ) = x ∨ σ (y:ℂ) = y := by
      have hh : σ (τ x) = x ∨ σ (τ x) = y := eo (τ.trans σ)
      rwa [show τ x = (y:ℂ) from er τ] at hh
    have hne : σ (x:ℂ) ≠ σ (y:ℂ) := σ.injective.ne (by exact_mod_cast (hy.trans hx).ne')
    rcases eo σ with h|h <;> rcases hey with e|e
    · exact (hne (h.trans e.symm)).elim
    · exact Or.inl ⟨h,e⟩
    · exact Or.inr ⟨h,e⟩
    · exact (hne (h.trans e.symm)).elim
  obtain ⟨hv,hv'⟩ := complement_units hb hab (x:=(y:ℂ)) (by exact_mod_cast eq τ)
  have e1 : x*y = -1 := by
    have hne : (x:ℂ)*(y:ℂ) ≠ 0 := mul_ne_zero hn (by exact_mod_cast hy.ne)
    have hh := fixed_unit (hu.mul hv) hne (fun σ => by
      rw [map_mul]
      rcases pair σ with ⟨h,e⟩|⟨h,e⟩ <;> rw [h,e]
      ring)
    have : x*y = 1 ∨ x*y = -1 := by exact_mod_cast hh
    exact this.resolve_left (ne_of_lt (lt_trans (mul_neg_of_pos_of_neg hx hy) zero_lt_one))
  have e2 : (1-x)*(1-y) = 1 := by
    have hn' : 0 < (1-x)*(1-y) := mul_pos (by linarith) (by linarith)
    have hne : (1-(x:ℂ))*(1-(y:ℂ)) ≠ 0 := by exact_mod_cast hn'.ne'
    have hh := fixed_unit (hu'.mul hv') hne (fun σ => by
      rw [map_mul,map_sub,map_sub,map_one]
      rcases pair σ with ⟨h,e⟩|⟨h,e⟩ <;> rw [h,e]
      ring)
    have : (1-x)*(1-y) = 1 ∨ (1-x)*(1-y) = -1 := by exact_mod_cast hh
    exact this.resolve_right (ne_of_gt (lt_trans (by norm_num) hn'))
  have hsum : x+y = -1 := by linarith
  nlinarith [congrArg (x * ·) hsum]

end Polylog.Dilog
