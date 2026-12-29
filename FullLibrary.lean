import Applications
import DiskTower.Joint
import CMRelative.Primitive
import CMRelative.Test
import CMRelative.Pi
import CMRelative.Mixed
import CMRelative.ComplexVolume
import CMRelative.Dirichlet
import CMRelative.Disk
import Scale.Shear
import CMMeasure.Infinite

/- Complete types and logical dependencies of the selected statements. -/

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
#check Polylog.Power.Tower.joint_iff
#check Polylog.Power.Tower.log_criterion
#check Polylog.Power.Tower.family
#check ChowlaMilnor.Relative.rows_iff
#check ChowlaMilnor.Relative.noncritical_values
#check ChowlaMilnor.Relative.primitive_values
#check ChowlaMilnor.Relative.polynomial_iff
#check ChowlaMilnor.Relative.product_rank
#check ChowlaMilnor.Relative.product_independent_iff
#check ChowlaMilnor.Dimension.product
#check ChowlaMilnor.Dimension.polynomial_product
#check ChowlaMilnor.Dimension.products_test
#check ChowlaMilnor.Transport.dirichlet_quotient
#check ChowlaMilnor.Transport.disk_quotient
#check ChowlaMilnor.Transport.family_quotient
#check ChowlaMilnor.Multiple.exact_mzv
#check ChowlaMilnor.Multiple.exact_power_mzv
#check ChowlaMilnor.Multiple.exact_mzv_space
#check ChowlaMilnor.Fibers.wan_mixed
#check ChowlaMilnor.Fibers.wan_mzv
#check ChowlaMilnor.Fibers.wan_hurwitz
#check ChowlaMilnor.Fibers.viu_sos
#check ChowlaMilnor.Fibers.wan_problem_two
#check ChowlaMilnor.Fibers.compact_iff
#check ChowlaMilnor.Fibers.wan_two_roof
#check ChowlaMilnor.Fibers.signed_iff
#check ChowlaMilnor.Fibers.volume_filtration
#check ChowlaMilnor.Fibers.compact_filtration
#check ChowlaMilnor.Fibers.volume_product
#check ChowlaMilnor.Fibers.complex_wan_two
#check ChowlaMilnor.Fibers.exact_mixed
#check ChowlaMilnor.Contraction.mahler_quotient
#check ChowlaMilnor.Contraction.mahler_intersection
#check ChowlaMilnor.Contraction.measure_field
#check ChowlaMilnor.Contraction.prime_field
#check ChowlaMilnor.Automorphisms.entry
#check ChowlaMilnor.Automorphisms.exists_derivation
#check ChowlaMilnor.Automorphisms.period_iff
#check PeriodScaling.action
#check PeriodScaling.arbitrary_scale
#check PeriodScaling.wan_automorphism
#check PeriodScaling.bound_carrier
#check PeriodScaling.bound_automorphism
#check PeriodScaling.other
#check PeriodScaling.not_only_identity_and_conjugation
#check PeriodScaling.translates
#check PeriodScaling.simultaneous

#print axioms MultivariableMahlerMeasure.boyd_mahler_measure_strict_hierarchy_conjecture
#print axioms MultivariableMahlerMeasure.hierarchy_by_independence
#print axioms MultivariableMahlerMeasure.explicit_witness
#print axioms MultivariableMahlerMeasure.exact_period_order
#print axioms MultivariableMahlerMeasure.transcendental_over_lower_periods
#print axioms MultivariableMahlerMeasure.prime_family_independent
#print axioms MultivariableMahlerMeasure.joint_independence
#print axioms MultivariableMahlerMeasure.independent_gap_sequence
#print axioms MultivariableMahlerMeasure.mahler_field_gap
#print axioms MultivariableMahlerMeasure.period_field_gap
#print axioms MultivariableMahlerMeasure.mixed_field_gap
#print axioms Dilogarithm.classification
#print axioms Dilogarithm.classification_explicit
#print axioms Dilogarithm.outside_seven
#print axioms Dilogarithm.negative_half
#print axioms Dilogarithm.eight
#print axioms Dilogarithm.eight_explicit
#print axioms Dilogarithm.outside_eight
#print axioms Polylog.Selected.strong_polylog_series
#print axioms Polylog.Selected.strong_polylog
#print axioms ChowlaMilnor.Selected.strong_chowla_milnor
#print axioms ChowlaMilnor.Selected.simultaneous_weights
#print axioms ChowlaMilnor.Selected.varying_number_fields
#print axioms ChowlaMilnor.Selected.strong_chowla_milnor_number_field
#print axioms ChowlaMilnor.Selected.strong_hamahata
#print axioms ChowlaMilnor.Selected.hamahata
#print axioms ChowlaMilnor.Selected.varying_product_fields
#print axioms Polylog.Power.Selected.positive_points_above
#print axioms Polylog.Power.Selected.all_prime_powers_above
#print axioms Polylog.Power.Selected.binary_above
#print axioms Polylog.Power.Selected.positive_trilog_above
#print axioms Polylog.Power.Selected.exact_positive_dimension
#print axioms Polylog.Power.Selected.cyclotomic_mem_cubic
#print axioms Polylog.Power.exact_real_dimension
#print axioms Polylog.Power.product_presentation
#print axioms Polylog.Power.polynomial_span_degree
#print axioms Polylog.Power.exact_power_dimension
#print axioms Polylog.Power.Tower.joint_iff
#print axioms Polylog.Power.Tower.log_criterion
#print axioms Polylog.Power.Tower.family
#print axioms ChowlaMilnor.Relative.rows_iff
#print axioms ChowlaMilnor.Relative.noncritical_values
#print axioms ChowlaMilnor.Relative.primitive_values
#print axioms ChowlaMilnor.Relative.polynomial_iff
#print axioms ChowlaMilnor.Relative.product_rank
#print axioms ChowlaMilnor.Relative.product_independent_iff
#print axioms ChowlaMilnor.Dimension.product
#print axioms ChowlaMilnor.Dimension.polynomial_product
#print axioms ChowlaMilnor.Dimension.products_test
#print axioms ChowlaMilnor.Transport.dirichlet_quotient
#print axioms ChowlaMilnor.Transport.disk_quotient
#print axioms ChowlaMilnor.Transport.family_quotient
#print axioms ChowlaMilnor.Multiple.exact_mzv
#print axioms ChowlaMilnor.Multiple.exact_power_mzv
#print axioms ChowlaMilnor.Multiple.exact_mzv_space
#print axioms ChowlaMilnor.Fibers.wan_mixed
#print axioms ChowlaMilnor.Fibers.wan_mzv
#print axioms ChowlaMilnor.Fibers.wan_hurwitz
#print axioms ChowlaMilnor.Fibers.viu_sos
#print axioms ChowlaMilnor.Fibers.wan_problem_two
#print axioms ChowlaMilnor.Fibers.compact_iff
#print axioms ChowlaMilnor.Fibers.wan_two_roof
#print axioms ChowlaMilnor.Fibers.signed_iff
#print axioms ChowlaMilnor.Fibers.volume_filtration
#print axioms ChowlaMilnor.Fibers.compact_filtration
#print axioms ChowlaMilnor.Fibers.volume_product
#print axioms ChowlaMilnor.Fibers.complex_wan_two
#print axioms ChowlaMilnor.Fibers.exact_mixed
#print axioms ChowlaMilnor.Contraction.mahler_quotient
#print axioms ChowlaMilnor.Contraction.mahler_intersection
#print axioms ChowlaMilnor.Contraction.measure_field
#print axioms ChowlaMilnor.Contraction.prime_field
#print axioms ChowlaMilnor.Automorphisms.entry
#print axioms ChowlaMilnor.Automorphisms.exists_derivation
#print axioms ChowlaMilnor.Automorphisms.period_iff
#print axioms PeriodScaling.action
#print axioms PeriodScaling.arbitrary_scale
#print axioms PeriodScaling.wan_automorphism
#print axioms PeriodScaling.bound_carrier
#print axioms PeriodScaling.bound_automorphism
#print axioms PeriodScaling.other
#print axioms PeriodScaling.not_only_identity_and_conjugation
#print axioms PeriodScaling.translates
#print axioms PeriodScaling.simultaneous
