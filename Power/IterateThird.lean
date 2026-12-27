import Power.Adjacent

/-!
# Repeatedly raising a pure cubic direction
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
variable {A B F G : CDer} {f : Direction} {x : ℂˣ}

theorem Lower.higher (ha : Lower f A) (hb : Third B) (hx : Closed x)
    (m j : ℕ) (hj : m+2 < j) : raise A B m (pathLi j x) = 0 := by
  induction m generalizing j with
  | zero => exact hb.off hx j (by omega)
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [raise,Derivation.commutator_apply,ha.lower hx,
      constant_mul _ (SubfieldClass.ratCast_mem qbar _),ih k (by omega),
      ih (k+1) (by omega),map_zero,mul_zero,sub_zero]

theorem Lower.cubic (ha : Lower f A) (hb : Third B) (hx : Closed x) (m : ℕ) :
    raise A B m (pathLi (m+2) x) =
      (f.val (leftLog x):ℂ)^m * B (pathLi 2 x) := by
  induction m with
  | zero => rw [raise,pow_zero,one_mul]
  | succ m ih =>
    rw [show m+1+2=m+2+1 by omega,raise,Derivation.commutator_apply,
      ha.lower hx,constant_mul _ (SubfieldClass.ratCast_mem qbar _),
      ha.higher hb hx m (m+2+1) (by omega),map_zero,sub_zero,ih,pow_succ',mul_assoc]

theorem Lower.log_zero (ha : Lower f A) (hb : Third B) (hx : Closed x) (m : ℕ) :
    raise A B (m+1) (leftLog x) = 0 := by
  apply raise_constants
  · rw [ha.log hx]
    exact SubfieldClass.ratCast_mem qbar _
  · rw [hb.log hx]
    exact qbar.zero_mem

theorem project_adjacent {w : ℤ} {D : CDer} {m : ℕ}
    (hF : WeightVelocity HGeometric w D F) (hG : Part m F G)
    (hd : adjacentField ≤ D.constField) : adjacentField ≤ G.constField := by
  rw [adjacent_le_iff] at hd ⊢
  intro ι _ _ p hp
  have h := preserve_zero _ hp.1 hF (hd p hp)
  rw [← TMatrix.toSys_P,← RSys.velocityR_zero_iff] at h ⊢
  ext i j
  rw [hG.entry hp.1,h,Matrix.zero_apply,ite_self]

def cutoff (r : ℕ) : IntermediateField qbar ℂ :=
  shortField HGeometric ⊔ Strict.Motion.base r ⊔ IntermediateField.adjoin qbar
    {z | ∃ (n : ℕ) (x : ℂˣ), n+2 ≤ r ∧ Closed x ∧ z = series (n+2) (x:ℂ)}

def cubicField (r : ℕ) : IntermediateField qbar ℂ := cutoff r ⊔ adjacentField

theorem cutoff_le {r : ℕ} (hs : shortField HGeometric ≤ G.constField)
    (hd : Strict.Motion.base r ≤ G.constField)
    (hl : ∀ (y : ℂˣ), Closed y → ∀ n, n+2 ≤ r → G (pathLi (n+1) y) = 0) :
    cutoff r ≤ G.constField := by
  refine sup_le (sup_le hs hd) (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨n,y,hn,hy,rfl⟩
  rw [series_eq_path hy.2 (by omega),show n+2-1=n+1 by omega]
  exact hl y hy n hn

theorem cutoff_mono : Monotone cutoff := by
  intro r s h
  apply sup_le_sup (sup_le_sup_left (base_mono h) _)
  apply IntermediateField.adjoin.mono
  rintro _ ⟨n,x,hn,hx,rfl⟩
  exact ⟨n,x,hn.trans h,hx,rfl⟩

theorem cubicField_mono : Monotone cubicField :=
  fun _ _ h => sup_le_sup_right (cutoff_mono h) _

theorem cubicField_dim (r : ℕ) : Strict.Motion.base r ≤ cubicField r :=
  le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem cubicField_mzv [FreeLine] (hp : PathConjugates) (hr : Hoffman.Realization) (r : ℕ) :
    mzvField ≤ cubicField r := (adjacent_mzv hp hr).trans le_sup_right

theorem cubicField_short (r : ℕ) : shortField HGeometric ≤ cubicField r :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem cubicField_root [FreeLine] (hp : PathConjugates) {x : ℂˣ}
    (hx : IsOfFinOrder x) (n r : ℕ) : series (n+2) (x:ℂ) ∈ cubicField r :=
  (le_sup_right : adjacentField ≤ cubicField r) (adjacent_root hp hx n)

end Polylog.Power
