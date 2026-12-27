import Witness.Polynomials
import Witness.Sign

/-!
# Summing the signed monomials

For each factor the difference of the two Taylor series vanishes at
even indices. The remaining series are summed over all sign choices
before taking real parts.
-/

noncomputable section
namespace Witness

open MeasureTheory Real MvPolynomial Boyd.Low
open scoped ComplexConjugate

variable {n : ℕ} {r : ℝ}

private def logTerm (z : ℂ) (m : ℕ) : ℂ :=
  (-1:ℂ)^(m+1) * z^m / m - (-1:ℂ)^(m+1) * (-z)^m / m

private lemma logTerm_even (z : ℂ) (j : ℕ) : logTerm z (2*j) = 0 := by
  unfold logTerm
  rw [pow_mul (-z),neg_sq,← pow_mul]
  exact sub_self _

private lemma logTerm_odd (z : ℂ) (j : ℕ) :
    logTerm z (odd j) = 2*z^(odd j) / (odd j:ℂ) := by
  have h₁ : (-1:ℂ)^(odd j+1) = 1 := by
    rw [show odd j + 1 = 2*(j+1) by unfold odd; omega, pow_mul]
    norm_num
  have h₂ : (-z)^(odd j) = -z^(odd j) := by
    rw [odd,pow_succ,pow_mul,neg_sq,← pow_mul, pow_succ z]
    ring
  rw [logTerm,h₁,h₂]
  ring

lemma log_pair {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => 2*z^(odd j) / (odd j:ℂ))
      (Complex.log (1+z) - Complex.log (1-z)) := by
  have h : HasSum (logTerm z) (Complex.log (1+z) - Complex.log (1-z)) := by
    rw [sub_eq_add_neg (1:ℂ) z]
    exact (Complex.hasSum_taylorSeries_log hz).sub
      (Complex.hasSum_taylorSeries_log (by rw [norm_neg]; exact hz))
  have hj : Function.Injective odd := by
    intro i j hij
    unfold odd at hij
    omega
  have hzero (m : ℕ) (hm : m ∉ Set.range odd) : logTerm z m = 0 := by
    have he : m = 2*(m/2) := by
      by_contra hne
      exact hm ⟨m/2,by unfold odd; omega⟩
    exact he.symm ▸ logTerm_even z (m/2)
  have ho := (hj.hasSum_iff hzero).mpr h
  simpa only [Function.comp_def,logTerm_odd] using ho

lemma torus_power (x : Space n) (i : Fin n) (m : ℕ) :
    (torusPoint x i)^m = Strict.arc (m*angle (x i)) := by
  unfold torusPoint Strict.arc angle
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma flip_sum (x : Space n) (i : Fin n) (j : ℕ) :
    (∑ e : Bool, flip (torusPoint x i) e ^ (odd j)) =
      ((2 * mode j (x i) : ℝ):ℂ) := by
  rw [Fintype.sum_bool]
  change (torusPoint x i)^odd j + (conj (torusPoint x i))^odd j = _
  rw [← map_pow, Complex.add_conj, torus_power, Strict.arc_re]
  rfl

lemma words_sum (x : Space n) (j : ℕ) :
    (∑ e : Signs n, word x e ^ odd j) =
      ((2^n * ∏ i, mode j (x i) : ℝ):ℂ) := by
  let f := fun (i : Fin n) (e : Bool) => flip (torusPoint x i) e ^ odd j
  unfold word
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum f]
  have he (i : Fin n) : (∑ e : Bool, f i e) =
      ((2 * mode j (x i) : ℝ):ℂ) := flip_sum x i j
  simp_rw [he]
  push_cast
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma harmonic_sum (r : ℝ) (x : Space n) (j : ℕ) :
    (∑ e : Signs n, 2 * (phase r x e) ^ odd j / (odd j:ℂ)) =
      (term r j x:ℂ) := by
  unfold phase term
  simp_rw [mul_pow]
  rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,words_sum]
  push_cast
  ring

theorem expansion {N : ℕ} (hN : 1 < N) (x : Space n) :
    HasSum (fun j => term ((N:ℝ)⁻¹) j x) (gap N x) := by
  let r := (N:ℝ)⁻¹
  have ht : HasSum (fun j => ∑ e : Signs n, 2*(phase r x e)^odd j / (odd j:ℂ))
      (∑ e : Signs n, (Complex.log (1+phase r x e) - Complex.log (1-phase r x e))) :=
    hasSum_sum (fun e _ => log_pair (phase_lt hN x e))
  have hs := Complex.hasSum_re ht
  simp_rw [harmonic_sum, Complex.ofReal_re, Complex.re_sum, Complex.sub_re, Complex.log_re] at hs
  rw [gap_eq hN]
  exact hs

end Witness
