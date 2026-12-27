import Poly.Path

/-!
# A Betti frame at an arbitrary endpoint

We adapt OpenAI's LiFrame construction (Curves/Integrals/LiStep.lean,
commit 0364b3e06d1c, Apache-2.0). The crossing to the second pole now
starts with a genuine change of tangent. The first-order correction of
the inertia generator is necessary at a non-torsion endpoint.
-/
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open OAI.NumberTheory.Transcendence.Curves.Series
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open Matrix

noncomputable section
namespace Polylog.Frame
variable {ξ : ℂˣ}

local notation "src" => ((0,1) : Endpoint ℂ)

def cross (ξ : ℂˣ) : Words ℂ Bool :=
  straight (liPole 1) * exp ((-Complex.log (ξ:ℂ)) • X false)

theorem crossing (ξ : ℂˣ) :
    IsTraverse (liPole ξ) src ((ξ:ℂ)⁻¹,-ξ⁻¹) (cross ξ) := by
  have h := (traverse_straight LiFrame.clear_one).affine (q:=liPole ξ) id ξ⁻¹ 0
    (by intro b; cases b <;> simp)
  simp [poleAffine] at h
  have turn := IsTraverse.change_direction (liPole ξ) src (0,ξ⁻¹)
    rfl (-Complex.log (ξ:ℂ)) (by
      rw [Complex.exp_neg,Complex.exp_log ξ.ne_zero]
      simp)
  rw [residue_eq_X (liPole ξ) src.1 false rfl] at turn
  exact h.mul turn

theorem log_letter (ξ : ℂˣ) : antipode (cross ξ) [false] = Complex.log (ξ:ℂ) := by
  rw [antipode_apply,cross]
  simp only [List.length_singleton, List.reverse_singleton, pow_one, Series.mul_singleton,
    (traverse_straight LiFrame.clear_one).aug, aug_exp, exp_apply_singleton,
    straight_letter LiFrame.clear_one false (.inl rfl)]
  simp

theorem log_coefficient (ξ : ℂˣ) (k : ℕ) :
    antipode (cross ξ) (List.replicate k false) =
      Complex.log (ξ:ℂ)^k / (k.factorial:ℂ) := by
  have h := (crossing ξ).antipode.shuffle.factorial_mul_replicate false k
  rw [log_letter] at h
  apply (eq_div_iff (show (k.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero k)).mpr
  rw [mul_comm]
  exact h

def generator (ξ : ℂˣ) : Bool → Words ℂ Bool
  | false => X false
  | true => antipode (cross ξ) * X true * cross ξ

def column (ξ : ℂˣ) (l : List Bool) : Words ℂ Bool :=
  straight (liPole ξ) * (l.map (generator ξ)).prod

lemma gen_mem (ξ : ℂˣ) (n : ℕ) (b : Bool) :
    tatePeriod • trunc (Bound.le_top _) (generator ξ b) ∈ PathRat (liPole ξ) src src n := by
  cases b
  · rw [generator,trunc_X]
    exact PathRat.inertia_mem _ _ _ _ rfl
  · rw [generator,map_mul,map_mul,trunc_X,← smul_mul_assoc,← mul_smul_comm]
    exact PathRat.mul_mem
      (PathRat.mul_mem ((crossing ξ).antipode.mem n)
        (PathRat.inertia_mem _ _ _ _ rfl)) ((crossing ξ).mem n)

lemma column_mem (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) (l : List Bool) :
    tatePeriod ^ l.length • trunc (Bound.le_top _) (column ξ l) ∈
      PathRat (liPole ξ) src (1,-1) n := by
  rw [column,map_mul,← mul_smul_comm]
  refine PathRat.mul_mem ((traverse_straight hξ).mem _) ?_
  induction l with
  | nil => simpa using PathRat.one_mem (liPole ξ) src n
  | cons b l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,List.length_cons,pow_succ']
    rw [← smul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact PathRat.mul_mem (gen_mem ξ n b) ih

lemma gen_order (ξ : ℂˣ) (b) : (generator ξ b - X b).OrderGE 2 := by
  cases b
  · simp [generator]
  · have h : (antipode (cross ξ)-1).OrderGE 1 := by
      rw [orderGE_one,map_sub,(crossing ξ).antipode.aug,map_one,sub_self]
    have k : (cross ξ-1).OrderGE 1 := by
      rw [orderGE_one,map_sub,(crossing ξ).aug,map_one,sub_self]
    rw [generator, show antipode (cross ξ) * X true * cross ξ - X true =
        (antipode (cross ξ)-1) * X true * cross ξ + X true * (cross ξ-1)
        from by noncomm_ring]
    exact ((h.mul (orderGE_X _)).mul_right _).add ((orderGE_X _).mul k)

lemma aug_generator (ξ : ℂˣ) (b) : aug (generator ξ b) = 0 := by
  cases b <;> simp [generator]

lemma aug_prod (ξ : ℂˣ) (l : List Bool) :
    aug (l.map (generator ξ)).prod = if l=[] then 1 else 0 := by
  cases l <;> simp [aug_generator]

lemma prod_order (ξ : ℂˣ) (l : List Bool) :
    ((l.map (generator ξ)).prod - W l).OrderGE (l.length + 1) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, W_cons, List.length_cons,
        show generator ξ b * (l.map (generator ξ)).prod - X b * W l =
          (generator ξ b - X b) * (l.map (generator ξ)).prod +
            X b * ((l.map (generator ξ)).prod - W l) from by
            rw [sub_mul,mul_sub]; abel]
    exact (((gen_order ξ b).mul (orderGE_prod (aug_generator ξ) l)).mono (by omega)).add
      (((orderGE_X b).mul ih).mono (by omega))

lemma column_order (hξ : Tangent.Clear (liPole ξ)) (l : List Bool) :
    (column ξ l - W l).OrderGE (l.length+1) := by
  have h : (straight (liPole ξ) - 1).OrderGE 1 := by
    rw [orderGE_one, map_sub, (traverse_straight hξ).aug,map_one,sub_self]
  rw [column, show straight (liPole ξ) * (l.map (generator ξ)).prod - W l =
    (straight (liPole ξ) - 1) * (l.map (generator ξ)).prod +
      ((l.map (generator ξ)).prod - W l) from by rw [sub_mul,one_mul]; abel]
  exact ((h.mul (orderGE_prod (aug_generator ξ) l)).mono (by omega)).add (prod_order ξ l)

def matrix (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) : TMatrix (Word Bool n) :=
  .ofMatrix (fun i => i.val.length)
    (Matrix.of fun i j => tatePeriod ^ j.val.length * column ξ j i)
    (by
      intro i j hij
      dsimp only at hij
      have he := column_order hξ j.val i.val (by omega)
      rw [Series.sub_apply,W_apply,sub_eq_zero] at he
      rw [Matrix.of_apply,he]
      simp only [← BWord.ext_iff, iff_true_intro (show Bound.top.Allows i.val.length from trivial),
        and_true, eq_comm (a:=j) (b:=i)]
      split
      · subst j; simp
      · simp)

lemma matrix_col (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) (j : Word Bool n) :
    (matrix hξ n).P.val.col j =
      (tatePeriod ^ j.val.length • trunc (Bound.le_top _) (column ξ j)).coeff := by
  funext i
  rw [coeff_eq,Series.smul_apply,trunc_apply _ _ i.isLe]
  rfl

lemma bet_eq [FreeLine] (hξ : Tangent.Clear (liPole ξ)) (n : ℕ) :
    (matrix hξ n).bet = (liMatrix ξ n).bet := by
  apply TMatrix.bet_eq_of_col
  intro j
  rw [matrix_col,liMatrix,pathMatrix_mem_bet]
  exact column_mem hξ n _

end Polylog.Frame
