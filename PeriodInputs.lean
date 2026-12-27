/-
Selected assembly terms adapted from OpenAI, openai/math,
0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Sources in OAI.NumberTheory.Transcendence.Proofs are CommonPeriodFields,
ComparisonAndExponentials and PeriodComparison.

This module imports each implementation directly. It avoids compiling
unrelated end results packaged with those seven assembly terms.
-/
module
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Volume
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexPeriod
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexCompare
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeProof
public import OAI.NumberTheory.Transcendence.MixedTate.ArchVelocity
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation

public section
open OAI.NumberTheory.Transcendence
namespace PeriodInputs

theorem simplexClasses : Curves.Cobar.LogSimplexClasses :=
  @Curves.Cobar.assemblyStepLogSimplexClasses Geo.Comparison.assembled
    Curves.IteratedComparison.assembled Geo.LogGammaInj.assembled

theorem realization : Curves.ArchPathRealization :=
  @Curves.ArchPathRealization.assemblyStep MumfordTate.ArchTheory.assembled
    Geo.Mixed.assembled Curves.CurveTopo.assembled Curves.IteratedComparison.assembled
    Curves.FreeLine.assembled Curves.CurveVanish.assembled Cell.KunB.assembled simplexClasses

theorem paths : Curves.PathConjugates :=
  @Curves.PathConjugates.assemblyStep MumfordTate.ArchTheory.assembled
    Curves.FreeLine.assembled realization

theorem simplex : Rect.SimplexPeriod :=
  @Rect.assemblyStepSimplexPeriod Geo.Comparison.assembled

theorem capture : KZ.CellCapture :=
  @Rect.assemblyStepCellCapture simplex Cell.HBFinite.assembled
    Cell.Frames.PeriodBC.assembled Cell.Frames.Existence.assembled Geo.SA.QE.assembled

theorem bound : KZ.DegreeBound :=
  @KZ.DegreeBound.assemblyStep MumfordTate.ArchTateTheory.assembled
    Geo.LogComparison.assembled MumfordTate.HComparisonTheorem.assembled capture

theorem generic : MixedTate.GeometricGeneric :=
  @MixedTate.GeometricGeneric.assemblyStep MumfordTate.ArchTheorem.assembled

end PeriodInputs
