/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

Standalone statement extracted from google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53
FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean.
Imports the original integral definitions only, no open theorem.
-/
import FormalConjecturesForMathlib.Analysis.MvPolynomial.MahlerMeasure

namespace MultivariableMahlerMeasure
open MeasureTheory MvPolynomial

def intLogMahlerSet (n : ℕ) : Set ℝ :=
  {m : ℝ | ∃ P : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ m = logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)}

def StrictHierarchy : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → intLogMahlerSet n ⊂ intLogMahlerSet (n + 1)

end MultivariableMahlerMeasure
