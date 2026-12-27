import OAI.NumberTheory.Transcendence.Basic

noncomputable section
open OAI.NumberTheory.Transcendence
namespace Polylog.Power

theorem restrict_trans {K L : IntermediateField qbar ℂ} (h : K ≤ L)
    {z : ℂ} (hz : Transcendental L z) : Transcendental K z := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.restrictScalars (algebraMap K L).injective

end Polylog.Power
