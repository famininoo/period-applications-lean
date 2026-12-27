import CM.Strong

/-!
# Series normalizations and a direct natural-number formulation
-/

noncomputable section
namespace ChowlaMilnor
open ZMod Complex HurwitzZeta
open scoped ComplexConjugate Real

variable {q n : ℕ} [NeZero q]

theorem expo_series (hn : 2≤n) (j : ZMod q) :
    HasSum (fun m : ℕ => stdAddChar (-j)^m / (m:ℂ)^n) (expo n j) := by
  have hr : 1 < (n:ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1<n from hn)
  rw [expo,toAddCircle_apply]
  refine (hasSum_expZeta_of_one_lt_re _ hr).congr_fun (fun m => ?_)
  rw [Complex.cpow_natCast,ofReal_div,ofReal_natCast,ofReal_natCast,
    stdAddChar_apply,toCircle_apply,← Complex.exp_nat_mul]
  congr 2
  ring

theorem conjugate_expo (hn : 2≤n) (j : ZMod q) :
    conj (expo n j) = expo n (-j) := by
  exact (expo_series hn j).star.unique
    ((expo_series hn (-j)).congr_fun (fun m => by simp [AddChar.map_neg_eq_conj]))

theorem value_hasSum (hn : 2≤n) (a : (ZMod q)ˣ) :
    HasSum (fun m : ℕ => 1 / ((m:ℂ) + (a:ZMod q).val / (q:ℂ))^n) (value n a) := by
  have hr : 1 < (n:ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1<n from hn)
  have ha : ((a:ZMod q).val:ℝ)/q ∈ Set.Icc 0 1 :=
    ⟨by positivity,
     (div_le_one (by exact_mod_cast NeZero.pos q)).mpr (by exact_mod_cast (a:ZMod q).val_lt.le)⟩
  refine (hasSum_hurwitzZeta_of_one_lt_re ha hr).congr_fun fun m => ?_
  rw [Complex.cpow_natCast,ofReal_div,ofReal_natCast,ofReal_natCast]

abbrev Reduced (q : ℕ) := {a : ℕ // 1 ≤ a ∧ a < q ∧ a.Coprime q}

def toUnit (a : Reduced q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime a.val a.property.2.2

omit [NeZero q] in
lemma val_unit (a : Reduced q) : (toUnit a : ZMod q).val = a.val := by
  change (a.val : ZMod q).val = _
  exact ZMod.val_natCast_of_lt a.property.2.1

lemma unit_injective (q : ℕ) : Function.Injective (@toUnit q) := by
  intro a b h
  apply Subtype.ext
  rw [← val_unit a, ← val_unit b,h]

theorem strong_reduced (hπ : Transcendental ℚ (π:ℂ)) (family : VelocityFamily)
    (q : ℕ) [NeZero q] (hn : 2≤n) :
    LinearIndependent ℚ (fun i : Option (Reduced q) => Option.elim i (1:ℂ)
      (fun a => hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) n)) := by
  have h := (strong (q:=q) hπ family hn).comp (Option.map toUnit)
    (Option.map_injective (unit_injective q))
  convert h using 1
  funext a
  cases a with
  | none => rfl
  | some a =>
    change hurwitzZeta (((a.val:ℝ)/q:ℝ) : UnitAddCircle) n = value n (toUnit a)
    rw [value,val_unit]

end ChowlaMilnor
