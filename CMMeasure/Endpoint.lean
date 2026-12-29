import CMRelative.Standard
import Strict.Endpoint
import Strict.Ground

/-! # Integer logarithms and the fourth-root phases in the one-variable base -/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Groups
open Strict.Motion
open ChowlaMilnor.Transport
open Real
namespace ChowlaMilnor.Witnesses

lemma log_mem (p : Point) : coord p ∈ base 1 := by
  have e : Strict.Orbit.measurement (Witness.Q 1 p.val) = 2^(1+1)*Real.log p.val :=
    Witness.exact_Q (by decide) p.property
  have h := low_mem (by decide : 1 ≤ 1) (Witness.Q 1 p.val)
  rw [e,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] at h
  have hu := (base 1).div_mem h (pow_mem (by simp : (2:ℂ) ∈ base 1) (1+1))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))] at hu
  exact hu

lemma phase_log (p : Point) (z : ℂˣ) (h : ((z:ℂ)*p.val)^4 = 1) :
    Complex.log z ∈ base 1 := by
  have hf : Complex.exp ((↑(4:ℕ):ℂ) * (Complex.log z + coord p)) = 1 := by
    rw [Complex.exp_nat_mul,Complex.exp_add,Complex.exp_log z.ne_zero,coord_exp,h]
  obtain ⟨a,ha⟩ := Complex.exp_eq_one_iff.mp hf
  change (↑(4:ℕ):ℂ) * (Complex.log z + coord p) = (a:ℂ) * tatePeriod at ha
  have ht := (tatePeriod_mem_iff_pi (base 1)).mpr (pi_mem 1)
  have hm := (base 1).mul_mem ((base 1).intCast_mem a) ht
  rw [← ha] at hm
  have hn := (base 1).div_mem hm ((base 1).natCast_mem 4)
  rw [mul_div_cancel_left₀ _ (by norm_num)] at hn
  simpa using (base 1).sub_mem hn (log_mem p)

lemma endpoints (n : ℕ) (p : Point) :
    Complex.log (endpoint n p) ∈ base 1 ∧ Complex.log ((-(endpoint n p):ℂˣ):ℂ) ∈ base 1 := by
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans p.property).ne'
  have he : (((endpoint n p):ℂ)*p.val)^4=1 := by
    rw [val_endpoint,div_mul_cancel₀ _ hn,← pow_mul,Nat.mul_comm,pow_mul,
        show Complex.I^4 = 1 by rw [show 4=2*2 by norm_num,pow_mul,Complex.I_sq];norm_num,
        one_pow]
  refine ⟨phase_log p _ he,phase_log p _ ?_⟩
  rw [Units.val_neg,neg_mul,Even.neg_pow (by decide : Even 4),he]

lemma height_point (p : Point) :
    ∃ z : ℂˣ, (z:ℂ) ∈ qbar ∧ ‖(z:ℂ)‖ < 1 ∧ pathLi 0 z = coord p := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property
  have h : 0 < 1 - (p.val:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  let z : ℂˣ := Units.mk0 ((1 - (p.val:ℝ)⁻¹:ℝ):ℂ) (Complex.ofReal_ne_zero.mpr h.ne')
  have he : (z:ℂ) = 1 - (p.val:ℂ)⁻¹ := by simp [z]
  have hz : ‖(z:ℂ)‖ < 1 := by
    rw [show (z:ℂ) = ((1 - (p.val:ℝ)⁻¹:ℝ):ℂ) from rfl,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos h]
    exact sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hp))
  refine ⟨z,?_,hz,?_⟩
  · rw [he]
    exact qbar.sub_mem qbar.one_mem (qbar.inv_mem (qbar.natCast_mem _))
  rw [Strict.Orbit.path_first hz,he,sub_sub_cancel]
  change -Complex.log ((p.val:ℂ)⁻¹) = (Real.log (p.val:ℝ):ℂ)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_nonneg.mpr (zero_lt_one.trans hp).le),
      Real.log_inv,Complex.ofReal_neg,neg_neg]

lemma log_motion {σ : GalC} {t : ℂ} (hτ : σ tatePeriod = tatePeriod)
    (p : Point) (hf : σ (coord p) = coord p) : At σ t (coord p) (t*coord p) := by
  obtain ⟨z,hz,hn,he⟩ := height_point p
  let : FreeLine := FreeLine.assembled
  refine ⟨.of _,(Polylog.standard z 1).toSys,
    Polylog.standard_geometric PeriodInputs.paths hz hn.le 1,
    Strict.Orbit.get (Fin.last 1) 0,?_,Polynomial.X * Polynomial.C (coord p),?_,?_⟩
  · rw [Strict.Orbit.read_get,TMatrix.toSys_P,inv_one,mul_one,Polylog.standard_zero,
        Fin.val_last,ite_eq_right (by decide)]
    exact he
  · intro u
    rw [Strict.Orbit.read_get,TMatrix.toSys_P,column_value hτ (.inl rfl) u le_rfl,
      Nat.sub_self,he,hf,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    ring
  · rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]

end ChowlaMilnor.Witnesses
