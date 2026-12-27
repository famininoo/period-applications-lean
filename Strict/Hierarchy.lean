import Strict.LalinTwo
import Strict.One

/-!
# Boyd's first strict inclusion, reduced to separation from logarithms

The value set is the explicit definition used in FormalConjectures at
commit 9097e2f90e66. Only its Mahler measure API is imported.
-/

noncomputable section
namespace Strict

open MeasureTheory Real MvPolynomial

def intLogMahlerSet (n : ℕ) : Set ℝ :=
  {m : ℝ | ∃ P : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ m = logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)}

theorem measure_rename {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (i : Fin (n+1)) : logMahlerMeasure (rename i.succAbove P) = logMahlerMeasure P := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have hp : (e ⁻¹' Set.Icc 0 1) =
      Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:Fin n → ℝ) 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Set.Icc_prod_eq _ _)
  have ht (z : ℝ × (Fin n → ℝ)) : torusPoint (e z) ∘ i.succAbove = torusPoint z.2 := by
    funext j
    simp [e, torusPoint, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
  unfold logMahlerMeasure
  rw [← hem.map_eq, setIntegral_map_equiv, hp, Measure.volume_eq_prod]
  simp_rw [eval_rename, ht]
  rw [← Measure.prod_restrict, integral_fun_snd (fun x => log ‖eval (torusPoint x) P‖)]
  simp [Measure.real]

theorem step (n : ℕ) : intLogMahlerSet n ⊆ intLogMahlerSet (n+1) := by
  rintro _ ⟨P,hP,rfl⟩
  let i : Fin (n+1) := 0
  refine ⟨rename i.succAbove P, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective i.succAbove Fin.succAbove_right_injective)).mpr hP
  · rw [map_rename, measure_rename]

private theorem map_unique (P : MvPolynomial (Fin 1) ℤ) :
    uniqueAlgEquiv ℂ (Fin 1) (map (Int.castRingHom ℂ) P) =
      (uniqueAlgEquiv ℤ (Fin 1) P).map (Int.castRingHom ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, Polynomial.map_mul]
    simp

theorem one_real {x : ℝ} (hx : x ∈ intLogMahlerSet 1) :
    ∃ a : ℝ, 0 < a ∧ IsAlgebraic ℚ a ∧ x = log a := by
  obtain ⟨P,_,rfl⟩ := hx
  rw [logMahlerMeasure_fin_one, map_unique]
  exact one _

theorem two_mem : 2 * G / π ∈ intLogMahlerSet 2 :=
  ⟨P2, P2_ne, lalin_two.symm⟩

theorem strict_of_separation
    (h : ∀ a : ℝ, 0 < a → IsAlgebraic ℚ a → 2 * G / π ≠ log a) :
    intLogMahlerSet 1 ⊂ intLogMahlerSet 2 := by
  refine ⟨step 1,fun hsub => ?_⟩
  obtain ⟨a,ha,hAlg,eq⟩ := one_real (hsub two_mem)
  exact h a ha hAlg eq

end Strict
