import DiskTower.Trace
import DiskTower.Bounds
import CMRelative.Orbit

/-!
# Cyclotomic arguments, including both real endpoints

At a root of unity the selected two-step velocity reads the imaginary
part in even weights and the real part in odd weights. In odd weights the
automorphism is chosen before evaluating the series.
-/
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Groups.RSys
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.KZ
open Strict.Motion
open scoped ComplexConjugate
namespace Polylog.Power

namespace Tower

variable {x y : ℂˣ} {m : ℕ}
variable [FreeLine] [GeometricGeneric] [HComparisonTheorem] [FrameMixed]
    [Geo.LogComparison] [CellCapture] (hp : PathConjugates)

include hp in
theorem active_root (ho : IsOfFinOrder x) {σ : GalC} (he : σ (x:ℂ) = (y:ℂ))
    (hv : pathLi (m+1) y - (-1:ℂ)^(m+2) * conj (pathLi (m+1) y) ≠ 0) :
    Active x m := by
  obtain ⟨D,hd,hf⟩ := ChowlaMilnor.Relative.projected hp (by omega : 2 ≤ m+2) σ
  have ht : D tatePeriod = 0 := CDer.mem_constField.mp
    ((tatePeriod_mem_iff_pi _).mpr (hd (pi_mem _)))
  have hl : D (leftLog x) = 0 := by
    obtain ⟨r,hr⟩ := log_rat_of_fin_order x ho
    rw [leftLog,hr,Rat.smul_def,constant_mul _ (SubfieldClass.ratCast_mem qbar _),ht,mul_zero]
  have hne : D (pathLi (m+1) x) ≠ 0 := by
    rw [hf _ he (closed_of_torsion ho).1 ho,ite_eq_left rfl]
    exact mul_ne_zero (by norm_cast) hv
  refine ⟨D,?_⟩
  rw [velocity_column ht hl,ite_eq_left rfl,standard_zero]
  simpa using hne

include hp in
theorem root_odd (ho : IsOfFinOrder x) (hm : Odd (m+2)) : Active x m := by
  obtain ⟨σ,y,he,hy,hb⟩ := conjugate_trace ho
  have hm' : 1 ≤ m := by obtain ⟨a,ha⟩ := hm;omega
  have hh : (pathLi (m+1) y).re ≠ 0 :=
    hb.elim (fun h => real_quarter hy h hm') (fun h => real_main hy h hm')
  apply active_root hp ho he
  rw [hm.neg_one_pow,neg_one_mul,sub_neg_eq_add,Complex.add_conj,Ne,
    Complex.ofReal_eq_zero]
  exact mul_ne_zero (by norm_num) hh

include hp in
theorem root_even (ho : IsOfFinOrder x) (hn : (x:ℂ).im ≠ 0)
    (hm : Even (m+2)) (h : 2 ≤ m) : Active x m := by
  have hne := imaginary_main (Units.isOfFinOrder_val.mpr ho).norm_eq_one hn h
  apply active_root hp ho (σ:=1) (y:=x) rfl
  rw [hm.neg_one_pow,one_mul,Ne,sub_eq_zero]
  intro he
  have e := congrArg Complex.im he
  rw [Complex.conj_im] at e
  exact hne (by linarith)

end Tower
end Polylog.Power
