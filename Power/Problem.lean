import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# An explicit negative-argument statement for MathOverflow 173492

Source https://mathoverflow.net/questions/173492/dilogarithm-of-1-2

Only Mathlib is required to parse the statement. It permits all field
operations on algebraic numbers and all branches of logarithms of
nonzero algebraic numbers, followed by arbitrary algebraic extensions.
-/

namespace NegativeHalf

def Statement : Prop :=
  Transcendental (IntermediateField.adjoin (algebraicClosure ℚ ℂ)
    {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ})
    ((∑' k : ℕ, ((-1:ℝ)/2)^(k+1) / ((k:ℝ)+1)^2 : ℝ) : ℂ)

end NegativeHalf
