import Finite
import Rate
import Noise
import Packing
import Kernel
import Layers
import SharpInterval
import Bridge
import Stochastic
import Angular
import Saturation
import HeightRate
import PolarCompact
import PolarNoise
import SmoothThreshold
import TestPower
import TestPowerFar
import TestPowerRay
import PhysicalInterval
import PhysicalShape

/-! Kernel dependency audit for the main results and the conditional reductions.
Run `lake env lean Beamforming.lean` after building. The auxiliary hypotheses
are listed in README.md and visible in the theorem signatures. -/

#print axioms BeamNoise.expected_error
#print axioms BeamNoise.expected_cost
#print axioms BeamNoise.expected_optimum
#print axioms Beamforming.dual_bound
#print axioms Beamforming.Profile.factor_two
#print axioms Beamforming.Profile.one_sided
#print axioms Beamforming.Profile.profile_infimum
#print axioms Beamforming.Profile.dual_lower
#print axioms Beamforming.Packing.rigidity_of_limits
#print axioms Beamforming.Packing.limit_dual
#print axioms Beamforming.Packing.shape_of_optimal
#print axioms BeamKernel.approximation
#print axioms Beamforming.Layers.layer_limit
#print axioms Beamforming.Asymptotic.eventual_lower
#print axioms Beamforming.Asymptotic.sharp_interval
#print axioms Beamforming.Height.graph_minmax
#print axioms Beamforming.Height.coincident
#print axioms Beamforming.factor
#print axioms Beamforming.layout_values
#print axioms Beamforming.slab_reduction
#print axioms Beamforming.full_lift
#print axioms SlabPacking.count_bound
#print axioms Beamforming.fixed_height_bounds
#print axioms Gauge.major_of_clip
#print axioms Beamforming.finite_array_interval
#print axioms Beamforming.clipped_interval
#print axioms Beamforming.Angular.factor_L2
#print axioms Beamforming.Angular.physical_layout_values
#print axioms Beamforming.Angular.physical_slab_reduction
#print axioms Beamforming.Angular.physical_full_lift
#print axioms Beamforming.Angular.expected_slab_reduction
#print axioms Beamforming.Angular.physical_fixed_height_bounds
#print axioms BeamNoise.stochastic_interval
#print axioms BeamNoise.stochastic_clipped_interval
#print axioms Beamforming.Angular.arc_test
#print axioms Beamforming.Angular.physical_fixed_height_lower
#print axioms Beamforming.Angular.planar_recovery
#print axioms Beamforming.Angular.fixed_height_rate
#print axioms Beamforming.Angular.expected_fixed_height_rate
#print axioms Beamforming.Packing.periodicBound_two
#print axioms Beamforming.Packing.periodicBound_three
#print axioms Beamforming.Packing.subsequence_vague
#print axioms Beamforming.Packing.subsequence_density
#print axioms Beamforming.Packing.uniform_test_power
#print axioms Beamforming.Polar.expected_scaled_error
#print axioms Beamforming.Polar.physical_threshold
#print axioms Beamforming.Polar.physical_interval
#print axioms Beamforming.Polar.coefficient_two
#print axioms Beamforming.Polar.coefficient_three
#print axioms Beamforming.Polar.physical_ray
#print axioms Beamforming.Polar.shape_from_power
#print axioms Beamforming.Polar.lower_of_polynomial
#print axioms Beamforming.Polar.interval_of_polynomial
#print axioms Beamforming.Polar.polynomial_far_of_rays
#print axioms Beamforming.Polar.polynomial_power_of_far
#print axioms Beamforming.Polar.polynomial_weighted_approximation
#print axioms Beamforming.Polar.lower_from_far_field
#print axioms Beamforming.Polar.interval_from_far_field
#print axioms Beamforming.Polar.shape_from_far_field
