import Strict.PeriodDegree
import Dilog.Small
import Dilog.Eight
import Poly.Direct
import CM.Direct
import CM.Hamahata
import CM.Varying
import Power.Integers
import Power.Exact

/-!
# Input audit

These statements exhibit exactly which geometric and logarithmic theorems
are needed for each application. Several analytic and arithmetic results,
including the explicit measure and the real evaluations, need no such input.
-/

#check Strict.Motion.joint_mul
#check Strict.Motion.transcendental_measure
#check Strict.Motion.independent
#check Strict.Motion.mahler_trdeg
#check Strict.Motion.mixed_trdeg
#check Strict.Motion.period_trdeg
#check Strict.Motion.gap_sequence
#check Strict.Bridge.target
#check Strict.Bridge.threshold
#check Witness.explicit
#check Boyd.Low.period_in
#check Witness.strict
#check Witness.unbounded
#check Polylog.Dilog.all_eight
#check Polylog.Dilog.Compact.classification
#check Polylog.Dilog.Compact.eight
#check Polylog.Dilog.Compact.negative_half
#check Polylog.direct_value
#check ChowlaMilnor.rational_direct
#check ChowlaMilnor.simultaneous_direct
#check ChowlaMilnor.strong_K_reduced
#check ChowlaMilnor.Products.hamahata_reduction
#check ChowlaMilnor.Products.varying_blocks
#check Polylog.Power.all_prime_powers
#check Polylog.Power.positive_tower
#check Polylog.Power.exact_dimension
