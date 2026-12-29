import CMRelative.Alphabet
import CMRelative.Fourier
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index

/-!
# Removing the common level for primitive Dirichlet coordinates

A finite set of primitive characters embeds into a single large level.
The nonzero Euler multipliers belong to the ground field. This yields a
relative result for the full primitive index type used in OpenAI's paper.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open DirichletCharacter
open Strict.Motion (base)
namespace ChowlaMilnor.Relative

variable {d N : ℕ} [NeZero N]

lemma parity (i : DLIndex) : i.χ (-1) ≠ (-1:ℂ)^i.n := by
  intro e
  have hn : i.n - 1 + 1 = i.n := Nat.sub_add_cancel (Nat.le_of_lt i.two_le)
  have ht : (-1:ℂ)^i.n = -((-1:ℂ)^(i.n-1)) := by
    conv_lhs => rw [← hn,pow_succ,mul_neg_one]
  rw [i.parity,ht] at e
  apply pow_ne_zero (i.n-1) (by norm_num : (-1:ℂ) ≠ 0)
  linear_combination e / 2

omit [NeZero N] in
lemma parity_up (i : DLIndex) (h : i.N ∣ N) :
    changeLevel h i.χ (-1) ≠ (-1:ℂ)^i.n := by
  have he := changeLevel_eq_cast_of_dvd i.χ h (-1)
  simp only [Units.val_neg,Units.val_one] at he
  have hx : ZMod.cast (-1:ZMod N) = (-1:ZMod i.N) := by
    change ZMod.castHom h (ZMod i.N) (-1) = _
    rw [map_neg,map_one]
  rw [hx] at he
  rw [he]
  exact parity i

lemma same_source (i j : DLIndex) (hi : i.N ∣ N) (hj : j.N ∣ N)
    (hw : i.n = j.n) (hχ : changeLevel hi i.χ = changeLevel hj j.χ) : i=j := by
  have hc : i.χ.conductor = j.χ.conductor := by
    simpa only [conductor_changeLevel] using congrArg conductor hχ
  have hn := i.prim.symm.trans (hc.trans j.prim)
  rcases i with ⟨n,q,χ,_,hq,_⟩
  rcases j with ⟨m,r,ψ,_,hr,_⟩
  dsimp only at hw hn hχ
  subst m r
  have he : χ = ψ := changeLevel_injective hi hχ
  subst ψ
  rfl

abbrev Primitive (d : ℕ) := {i : DLIndex // d < i.n}

def toIndex (i : Primitive d) (h : i.val.N ∣ N) : Index d N :=
  ⟨⟨i.val.n,i.val.two_le,i.property⟩, changeLevel h i.val.χ, parity_up i.val h⟩

lemma toIndex_inj {i j : Primitive d} {hi : i.val.N ∣ N} {hj : j.val.N ∣ N}
    (e : toIndex i hi = toIndex j hj) : i=j := by
  refine Subtype.ext (same_source i.val j.val hi hj ?_ ?_)
  · exact congrArg (fun u : Index d N => u.1.val) e
  · exact congrArg (fun u : Index d N => u.2.val) e

lemma remove_factors {J : Type} {K : IntermediateField qbar ℂ} {x y : J → ℂ}
    (hy : AlgebraicIndependent K y) (c : J → K) (hn : ∀ i, (c i:ℂ) ≠ 0)
    (h : ∀ i, y i = x i * (c i:ℂ)) :
    AlgebraicIndependent K x := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro v
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent hy (fun i => v i * (c i:ℂ))
  refine ⟨D,fun i => ?_⟩
  specialize hD i
  rw [h,D.leibniz,show D (c i:ℂ) = 0 from D.map_algebraMap _,smul_zero,
    zero_add,smul_eq_mul,mul_comm (c i:ℂ)] at hD
  exact mul_right_cancel₀ (hn i) hD

theorem primitive_values (d : ℕ) :
    AlgebraicIndependent (base d) (fun i : Primitive d => i.val.val) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  let n (i : t) := i.val.val.N
  let M := ∏ i : t, n i
  have hm : 0 < M := Finset.prod_pos (fun i _ => i.val.val.positive)
  let : NeZero M := ⟨hm.ne'⟩
  have h (i : t) : i.val.val.N ∣ M := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  let u (i : t) := toIndex i.val (h i)
  have hi : Function.Injective u := fun _ _ e => Subtype.ext (toIndex_inj e)
  exact remove_factors ((coordinates d M).comp u hi)
    (fun i : t => euler (base d) i.val.val.n M i.val.val.χ)
    (fun i => euler_ne (base d) i.val.val.two_le (h i) i.val.val.χ)
    (fun i => euler_product (base d) i.val.val.two_le (h i) i.val.val.χ)

end ChowlaMilnor.Relative
