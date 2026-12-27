import Reductions
import Mahler
import Dilog.Final
import Dilog.RealFinal
import Poly.Selected
import CM.Selected
import Power.Selected
import Power.IntegralDegree
/-!
# Entry points for all the period applications

The six imported files supply every upstream input. The dependency auditor
can inspect all the targets in one run using the names in theorems.txt.
-/
#check MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture
#check MultivariableMahlerMeasure.hierarchy_by_independence
#check MultivariableMahlerMeasure.explicit_witness
#check MultivariableMahlerMeasure.exact_period_order
#check MultivariableMahlerMeasure.transcendental_over_lower_periods
#check MultivariableMahlerMeasure.prime_family_independent
#check MultivariableMahlerMeasure.joint_independence
#check MultivariableMahlerMeasure.independent_gap_sequence
#check MultivariableMahlerMeasure.mahler_field_gap
#check MultivariableMahlerMeasure.period_field_gap
#check MultivariableMahlerMeasure.mixed_field_gap
#check Dilogarithm.classification
#check Dilogarithm.classification_explicit
#check Dilogarithm.outside_seven
#check Dilogarithm.negative_half
#check Dilogarithm.eight
#check Dilogarithm.eight_explicit
#check Dilogarithm.outside_eight
#check Polylog.Selected.strong_polylog_series
#check Polylog.Selected.strong_polylog
#check ChowlaMilnor.Selected.strong_chowla_milnor
#check ChowlaMilnor.Selected.simultaneous_weights
#check ChowlaMilnor.Selected.varying_number_fields
#check ChowlaMilnor.Selected.strong_chowla_milnor_number_field
#check ChowlaMilnor.Selected.strong_hamahata
#check ChowlaMilnor.Selected.hamahata
#check ChowlaMilnor.Selected.varying_product_fields
#check Polylog.Power.Selected.positive_points_above
#check Polylog.Power.Selected.all_prime_powers_above
#check Polylog.Power.Selected.binary_above
#check Polylog.Power.Selected.positive_trilog_above
#check Polylog.Power.Selected.exact_positive_dimension
#check Polylog.Power.Selected.cyclotomic_mem_cubic

#check Polylog.Power.exact_real_dimension
#check Polylog.Power.product_presentation
#check Polylog.Power.polynomial_span_degree
#check Polylog.Power.exact_power_dimension

#print axioms MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture
#print axioms MultivariableMahlerMeasure.joint_independence
#print axioms Dilogarithm.classification_explicit
#print axioms Dilogarithm.eight_explicit
#print axioms Polylog.Selected.strong_polylog
#print axioms ChowlaMilnor.Selected.strong_chowla_milnor
#print axioms ChowlaMilnor.Selected.hamahata
#print axioms Polylog.Power.Selected.exact_positive_dimension
#print axioms Polylog.Power.polynomial_span_degree
#print axioms Polylog.Power.exact_power_dimension
