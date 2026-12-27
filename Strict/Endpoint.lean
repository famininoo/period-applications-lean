import Strict.Bracket
import Poly.PrimeDerivCore
/-!
# Integer endpoints for the odd polylogarithm difference

Choosing the phase i^n treats even and odd n uniformly. All branch
ambiguities of the logarithm disappear under a derivation killing 2πi.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Curves
open Polylog Matrix
open scoped ComplexConjugate
namespace Strict.Motion

open Complex (I)

abbrev Point := {N : ℕ // 1 < N}

def ofPrime (p : Nat.Primes) : Point := ⟨p.val,p.property.one_lt⟩

def coord (p : Point) : ℂ := integerLog p.val

lemma coord_exp (p : Point) : Complex.exp (coord p) = p.val :=
  exp_integerLog p.property

lemma coord_mem (p : Point) : coord p ∈ logSpace :=
  integerLog_mem_logSpace p.property

lemma inversePos (p : Point) : 0 < (p.val:ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (zero_lt_one.trans p.property))

def endpoint (n : ℕ) (p : Point) : ℂˣ :=
  Strict.Orbit.argU n (p.val:ℝ)⁻¹ (inversePos p)

def diff (n : ℕ) (p : Point) (j : ℕ) : ℂ :=
  pathLi j (endpoint n p) - pathLi j (-(endpoint n p))

def ratio (n : ℕ) (p : Point) : ℂ :=
  Complex.log (((p.val : ℂ) + I^n) / ((p.val : ℂ) - I^n))

lemma val_endpoint (n : ℕ) (p : Point) :
    (endpoint n p : ℂ) = I^n / (p.val:ℂ) := by
  simp [endpoint,Orbit.argU,div_eq_mul_inv]

lemma endpoint_lt (n : ℕ) (p : Point) : ‖(endpoint n p : ℂ)‖ < 1 := by
  unfold endpoint
  rw [Orbit.norm_argU]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property)

lemma neg_lt (n : ℕ) (p : Point) : ‖((-(endpoint n p):ℂˣ) : ℂ)‖ < 1 := by
  rw [Units.val_neg,norm_neg]
  exact endpoint_lt n p

lemma algebraic (n : ℕ) (p : Point) : (endpoint n p : ℂ) ∈ qbar := by
  rw [val_endpoint]
  exact qbar.div_mem (pow_mem (show I ∈ qbar from Complex.isIntegral_I ℚ) n)
    (qbar.natCast_mem _)

lemma geo [FreeLine] (hp : PathConjugates) (n : ℕ) (p : Point) (j : ℕ) :
    HGeometric (standard (endpoint n p) j).toSys :=
  standard_geometric hp (algebraic n p) (endpoint_lt n p).le j

lemma geo_neg [FreeLine] (hp : PathConjugates) (n : ℕ) (p : Point) (j : ℕ) :
    HGeometric (standard (-(endpoint n p)) j).toSys :=
  standard_geometric hp (qbar.neg_mem (algebraic n p)) (neg_lt n p).le j

variable {A D : CDer}

lemma kill_branch (hD : D tatePeriod = 0) {z : ℂ} (hz : Complex.exp z = 1) :
    D z = 0 := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hz
  change z = (k : ℂ) * tatePeriod at hk
  rw [hk,constant_mul D (qbar.intCast_mem k),hD,mul_zero]

lemma deriv_log_unit (hD : D tatePeriod = 0) (p : Point)
    (z : ℂˣ) (h : ((z:ℂ) * p.val)^4 = 1) :
    D (Complex.log z) = - D (coord p) := by
  have hf : Complex.exp ((↑(4:ℕ):ℂ) * (Complex.log z + coord p)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_log z.ne_zero,coord_exp,h]
  have hd := kill_branch hD hf
  rw [constant_mul D (qbar.natCast_mem 4),map_add] at hd
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hd).resolve_left (by norm_num))

lemma deriv_plus (hD : D tatePeriod = 0) (n : ℕ) (p : Point) :
    D (Complex.log (endpoint n p)) = - D (coord p) := by
  apply deriv_log_unit hD
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans p.property).ne'
  rw [val_endpoint, div_mul_cancel₀ _ hn,← pow_mul,Nat.mul_comm, pow_mul,
    show I^4 = 1 by rw [show 4=2*2 by norm_num,pow_mul,Complex.I_sq]; norm_num,one_pow]

lemma deriv_minus (hD : D tatePeriod = 0) (n : ℕ) (p : Point) :
    D (Complex.log ((-(endpoint n p):ℂˣ):ℂ)) = - D (coord p) := by
  apply deriv_log_unit hD
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans p.property).ne'
  rw [Units.val_neg,neg_mul,show (-((endpoint n p:ℂ) * p.val))^4 =
      ((endpoint n p:ℂ) * p.val)^4 by ring,
    val_endpoint, div_mul_cancel₀ _ hn,← pow_mul, Nat.mul_comm,pow_mul,
    show I^4 = 1 by rw [show 4=2*2 by norm_num,pow_mul,Complex.I_sq]; norm_num,one_pow]

lemma exp_diff_zero (n : ℕ) (p : Point) :
    Complex.exp (diff n p 0) = ((p.val : ℂ) + I^n) / ((p.val : ℂ) - I^n) := by
  let z := (endpoint n p : ℂ)
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans p.property).ne'
  have h1 : 1-z ≠ 0 := sub_ne_zero.mpr (by
    intro e; have ht : ‖z‖ < 1 := endpoint_lt n p
    rw [← e,norm_one] at ht; exact lt_irrefl _ ht)
  have h2 : 1+z ≠ 0 := by
    intro e; have ht : ‖z‖ < 1 := endpoint_lt n p
    rw [eq_neg_of_add_eq_zero_right e,norm_neg,norm_one] at ht
    exact lt_irrefl _ ht
  rw [diff,Orbit.path_first (endpoint_lt n p),Orbit.path_first (neg_lt n p),
      Units.val_neg, neg_sub_neg, sub_neg_eq_add,
      Complex.exp_sub,Complex.exp_log h2,Complex.exp_log h1]
  change (1+z)/(1-z) = _
  rw [← mul_div_mul_right (1+z) (1-z) hn,add_mul,sub_mul,one_mul]
  unfold z
  rw [val_endpoint,div_mul_cancel₀ _ hn]

lemma deriv_delta (hD : D tatePeriod = 0) (n : ℕ) (p : Point) :
    D (diff n p 0) = D (ratio n p) := by
  have h : Complex.exp (diff n p 0 - ratio n p) = 1 := by
    unfold ratio
    rw [← exp_diff_zero, Complex.exp_sub,Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  exact sub_eq_zero.mp ((map_sub D _ _).symm.trans (kill_branch hD h))

variable [FreeLine] (hp : PathConjugates)
include hp in
lemma Part.adjacent (h : Part 1 D A) (hD : D tatePeriod = 0) (n : ℕ)
    (p : Point) (j : ℕ) :
    A (diff n p (j+1)) = -D (coord p) * diff n p j := by
  unfold diff
  rw [map_sub, h.lower hD (geo hp n p),h.lower hD (geo_neg hp n p),
    deriv_plus hD,deriv_minus hD,mul_sub]

include hp in
lemma Part.initial (h : Part 1 D A) (hD : D tatePeriod = 0) (n : ℕ)
    (p : Point) : A (diff n p 0) = D (ratio n p) := by
  rw [← deriv_delta hD n p,diff,map_sub,map_sub,
    h.high hD (Or.inl rfl) (geo hp n p 1),h.high hD (Or.inl rfl) (geo_neg hp n p 1)]

end Strict.Motion
