import Angular
import Arc
import ArcDecay
import Bridge
import CircleAction
import CircleCorrection
import CircleDegree
import CircleEnergy
import CircleEstimates
import CircleExpansion
import CircleFilter
import CircleResidual
import CircleRows
import CompactDensity
import CompactVague
import DualProfile
import Field
import Finite
import Gauge
import Height
import HeightRate
import KeplerBridge
import KeplerBridgeCount
import KeplerBridgePlanar
import Kernel
import Layers
import Lift
import Limits
import Noise
import Packing
import PhysicalInterval
import PhysicalShape
import PlanarCapArea
import PlanarCapCells
import PlanarCapGeometry
import PolarCompact
import PolarDual
import PolarIntegral
import PolarInterval
import PolarNoise
import PolarSpace
import Profile
import Rate
import Rigidity
import Saturation
import SharpInterval
import SlabPacking
import SmoothDensity
import SmoothLimits
import SmoothTests
import SmoothThreshold
import SmoothWeighted
import Stochastic
import TestPower
import TestPowerCut
import TestPowerFar
import TestPowerPolar
import TestPowerRay
import TestPowerShell
import Thinning
import ThinningBits
import ThinningGrid
import ThinningPlanar
import ThinningRate

#print axioms Beamforming.Angular.planar_meas
#print axioms Beamforming.Angular.physical_meas
#print axioms Beamforming.Angular.physical_unit
#print axioms Beamforming.Angular.planar_mem
#print axioms Beamforming.Angular.physical_mem
#print axioms Beamforming.Angular.factor_L2
#print axioms Beamforming.Angular.physical_layout_values
#print axioms Beamforming.Angular.physical_optimum
#print axioms Beamforming.Angular.physical_slab_reduction
#print axioms Beamforming.Angular.physical_full_lift
#print axioms Beamforming.Angular.physical_fixed_height_bounds
#print axioms Beamforming.Angular.expected_slab_reduction
#print axioms Beamforming.Angular.nonzero_arc
#print axioms Beamforming.Angular.arc_test
#print axioms Beamforming.Angular.physical_fixed_height_lower
#print axioms Beamforming.Arc.continuous_wave
#print axioms Beamforming.Arc.norm_wave
#print axioms Beamforming.Arc.arc_decay
#print axioms BeamNoise.norm_sq_L2
#print axioms BeamNoise.field_integral
#print axioms BeamNoise.unit_mem
#print axioms BeamNoise.expected_cost
#print axioms BeamNoise.expected_optimum
#print axioms Beamforming.Circle.action_integral
#print axioms Beamforming.Circle.action_norm
#print axioms Beamforming.Circle.L_ge
#print axioms Beamforming.Circle.L_pos
#print axioms Beamforming.Circle.C_pos
#print axioms Beamforming.Circle.mass_pos
#print axioms Beamforming.Circle.inv_bounds
#print axioms Beamforming.Circle.inv_shift
#print axioms Beamforming.Circle.normalized_meas
#print axioms Beamforming.Circle.normalized_bound
#print axioms Beamforming.Circle.normalized_mem
#print axioms Beamforming.Circle.normalized_norm
#print axioms Beamforming.Circle.diff_bound
#print axioms Beamforming.Circle.az_support
#print axioms Beamforming.Circle.chord_ne
#print axioms Beamforming.Circle.major_nn
#print axioms Beamforming.Circle.major_int
#print axioms Beamforming.Circle.complexK_norm
#print axioms Beamforming.Circle.diff_control
#print axioms Beamforming.Circle.degree_bound
#print axioms Beamforming.Circle.indexed_degree_bound
#print axioms Beamforming.Circle.field_pairing
#print axioms Beamforming.Circle.weights_energy
#print axioms Beamforming.Circle.diff_product
#print axioms Beamforming.Circle.joint
#print axioms Beamforming.Circle.amp_shift
#print axioms Beamforming.Circle.amp_env
#print axioms Beamforming.Circle.K_nonneg
#print axioms Beamforming.Circle.K_env
#print axioms Beamforming.Circle.K_chord
#print axioms Beamforming.Circle.K_small
#print axioms Beamforming.Circle.fourth_diff
#print axioms Beamforming.Circle.K_shift
#print axioms Beamforming.Circle.fiber_card
#print axioms Beamforming.Circle.wt_bd
#print axioms Beamforming.Circle.coeff_bd
#print axioms Beamforming.Circle.phase_neg
#print axioms Beamforming.Circle.freq_shift
#print axioms Beamforming.Circle.scalar_expansion
#print axioms Beamforming.Circle.expansion
#print axioms Beamforming.Circle.phase_add
#print axioms Beamforming.Circle.phase_chord
#print axioms Beamforming.Circle.phase_lip
#print axioms Beamforming.Circle.phase_lower
#print axioms Beamforming.Circle.dir_bd
#print axioms Beamforming.Circle.dir_lip
#print axioms Beamforming.Circle.dir_zero
#print axioms Beamforming.Circle.phase_pow
#print axioms Beamforming.Circle.dir_decay
#print axioms Beamforming.Circle.amp_bd
#print axioms Beamforming.Circle.chord_upper
#print axioms Beamforming.Circle.amp_decay
#print axioms Beamforming.Circle.complexK_meas
#print axioms Beamforming.Circle.complexK_bd
#print axioms Beamforming.Circle.complexK_row
#print axioms Beamforming.Circle.complexK_target
#print axioms Beamforming.Circle.errorConstant_nonneg
#print axioms Beamforming.Circle.residual
#print axioms Beamforming.Circle.K_cont
#print axioms Beamforming.Circle.K_int
#print axioms Beamforming.Circle.env_cont
#print axioms Beamforming.Circle.env_integral
#print axioms Beamforming.Circle.mass_upper
#print axioms Beamforming.Circle.mass_lower
#print axioms Beamforming.Circle.mass_shift
#print axioms Beamforming.Circle.mass_cont
#print axioms Beamforming.Circle.mass_eq
#print axioms Beamforming.Packing.measure_cap_of_cubes
#print axioms Beamforming.Packing.vague_density
#print axioms Beamforming.Packing.subsequence_density
#print axioms Beamforming.Packing.subsequence_vague
#print axioms Beamforming.Profile.dual_pos
#print axioms Beamforming.Profile.exponent_gt_one
#print axioms Beamforming.Profile.exp_relation
#print axioms Beamforming.Profile.share_nn
#print axioms Beamforming.Profile.share_pair
#print axioms Beamforming.Profile.aligned_norm
#print axioms Beamforming.Profile.aligned_pair
#print axioms Beamforming.Profile.selector_norm
#print axioms Beamforming.Profile.selector_pair
#print axioms Beamforming.Profile.envelope_eq
#print axioms Beamforming.Profile.envelope_moment
#print axioms Beamforming.Profile.share_meas
#print axioms Beamforming.Profile.dual_meas
#print axioms Beamforming.Profile.dual_mem
#print axioms Beamforming.Profile.dual_pairing
#print axioms Beamforming.Profile.normalization
#print axioms Beamforming.Profile.dual_scalar
#print axioms Beamforming.Profile.dual_lower
#print axioms Beamforming.error_nonneg
#print axioms Beamforming.quadratic_test
#print axioms Beamforming.dual_bound
#print axioms Beamforming.interval
#print axioms Beamforming.finite_array_interval
#print axioms Beamforming.clipped_interval
#print axioms Gauge.sum_of_averages
#print axioms Gauge.total_power
#print axioms Gauge.clipped_nonneg
#print axioms Gauge.integral_even
#print axioms Gauge.total_power_even
#print axioms Gauge.major_of_clip
#print axioms Beamforming.Height.sqDist_symm
#print axioms Beamforming.Height.sqDist_nonneg
#print axioms Beamforming.Height.edge_iff_dist
#print axioms Beamforming.Height.gap_iff
#print axioms Beamforming.Height.Orientation.wf
#print axioms Beamforming.Height.Orientation.endpoint
#print axioms Beamforming.Height.Orientation.longest_spec
#print axioms Beamforming.Height.Orientation.realizes
#print axioms Beamforming.Height.Realizes.orient
#print axioms Beamforming.Height.Realizes.path_le
#print axioms Beamforming.Height.Realizes.longest_le
#print axioms Beamforming.Height.evenly_spaced
#print axioms Beamforming.Height.minHeight_spec
#print axioms Beamforming.Height.feasible_iff
#print axioms Beamforming.Height.universal_bound
#print axioms Beamforming.Height.graph_minmax
#print axioms Beamforming.Height.coincident
#print axioms Beamforming.Angular.planar_recovery
#print axioms Beamforming.Angular.fixed_height_rate
#print axioms Beamforming.Angular.expected_fixed_height_rate
#print axioms Beamforming.Packing.periodic_of_count
#print axioms Beamforming.Packing.periodic_rescale
#print axioms Beamforming.Packing.periodicBound_three
#print axioms Beamforming.Packing.euclidean_separation
#print axioms Beamforming.Packing.finite_inside
#print axioms Beamforming.Packing.periodic_cover_bound
#print axioms Beamforming.Packing.periodicBound_two
#print axioms BeamKernel.row_estimate
#print axioms BeamKernel.integrated_estimate
#print axioms BeamKernel.scaled_pointwise
#print axioms BeamKernel.difference_limit
#print axioms BeamKernel.localization
#print axioms BeamKernel.approximation
#print axioms Beamforming.Layers.line_sum
#print axioms Beamforming.Layers.mask_integral
#print axioms Beamforming.Layers.layer_limit
#print axioms Beamforming.phase_unit
#print axioms Beamforming.factor
#print axioms Beamforming.phase_surjective
#print axioms Beamforming.lift_error
#print axioms Beamforming.lift_power
#print axioms Beamforming.layout_values
#print axioms Beamforming.slab_reduction
#print axioms Beamforming.full_lift
#print axioms Beamforming.Asymptotic.scale_pos
#print axioms Beamforming.Asymptotic.lower_from_power
#print axioms Beamforming.Asymptotic.upper_from_design
#print axioms Beamforming.Asymptotic.upper_from_profiles
#print axioms BeamNoise.independent_bias
#print axioms BeamNoise.pointwise
#print axioms BeamNoise.expected_error
#print axioms Beamforming.Packing.copies_spaced
#print axioms Beamforming.Packing.local_count
#print axioms Beamforming.Packing.scaled_cube
#print axioms Beamforming.Packing.scales_diverge
#print axioms Beamforming.Packing.tent_bounds
#print axioms Beamforming.Packing.tent_off
#print axioms Beamforming.Packing.tent_continuous
#print axioms Beamforming.Packing.tent_support
#print axioms Beamforming.Packing.tent_sum
#print axioms Beamforming.Packing.tent_integral
#print axioms Beamforming.Packing.cube_cap
#print axioms Beamforming.Packing.density_of_cube
#print axioms Beamforming.Packing.density_cap
#print axioms Beamforming.Packing.mass_budget
#print axioms Beamforming.Packing.density_nonneg
#print axioms Beamforming.Packing.admissible
#print axioms Beamforming.Packing.rigidity_of_limits
#print axioms Beamforming.Polar.lower_from_far_field
#print axioms Beamforming.Polar.interval_from_far_field
#print axioms Beamforming.Polar.shape_from_far_field
#print axioms Beamforming.PlanarCap.sector_meas
#print axioms Beamforming.PlanarCap.cap_meas
#print axioms Beamforming.PlanarCap.wedge_meas
#print axioms Beamforming.PlanarCap.wedge_area
#print axioms Beamforming.PlanarCap.sector_area
#print axioms Beamforming.PlanarCap.sector_finite
#print axioms Beamforming.PlanarCap.cap_area
#print axioms Beamforming.PlanarCap.fraction_le_one
#print axioms Beamforming.PlanarCap.cap_relative
#print axioms Beamforming.PlanarCap.disk_area
#print axioms Beamforming.PlanarCap.retained_meas
#print axioms Beamforming.PlanarCap.retained_disjoint
#print axioms Beamforming.PlanarCap.fan_sum
#print axioms Beamforming.PlanarCap.retained_area
#print axioms Beamforming.PlanarCap.count
#print axioms Beamforming.PlanarCap.frame_mp
#print axioms Beamforming.PlanarCap.frame_norm
#print axioms Beamforming.PlanarCap.frame_distance
#print axioms Beamforming.PlanarCap.cut_meas
#print axioms Beamforming.PlanarCap.fan_meas
#print axioms Beamforming.PlanarCap.fan_ball
#print axioms Beamforming.PlanarCap.cut_ball
#print axioms Beamforming.PlanarCap.cut_relative
#print axioms Beamforming.PlanarCap.mem_cut
#print axioms Beamforming.PlanarCap.fan_endpoint
#print axioms Beamforming.PlanarCap.no_triple
#print axioms Beamforming.PlanarCap.fan_disjoint
#print axioms Beamforming.Polar.plane_pack
#print axioms Beamforming.Polar.space_pack
#print axioms Beamforming.Polar.shape_from_power
#print axioms Beamforming.Polar.cutoff_power
#print axioms Beamforming.Polar.pairing_identity
#print axioms Beamforming.Polar.peak_moment_pos
#print axioms Beamforming.Polar.selected_threshold
#print axioms Beamforming.Polar.one_sided_threshold
#print axioms Beamforming.Polar.polar_integral
#print axioms Beamforming.Polar.radial_monomial
#print axioms Beamforming.Polar.weight_meas
#print axioms Beamforming.Polar.weight_nn
#print axioms Beamforming.Polar.weight_ray
#print axioms Beamforming.Polar.weight_characterization
#print axioms Beamforming.Polar.threshold_from_radius
#print axioms Beamforming.Polar.area_ne_zero
#print axioms Beamforming.Polar.ballVolume_pos
#print axioms Beamforming.Polar.surface_integral
#print axioms Beamforming.Polar.antipode_involutive
#print axioms Beamforming.Polar.antipode_preserving
#print axioms Beamforming.Polar.radius_volume
#print axioms Beamforming.Polar.homogeneous_threshold
#print axioms Beamforming.Polar.selected_identity
#print axioms Beamforming.Polar.selected_lower
#print axioms Beamforming.Polar.clipped_designs
#print axioms Beamforming.Polar.physical_interval
#print axioms Beamforming.Polar.line_layout
#print axioms Beamforming.Polar.physical_eventual_lower
#print axioms Beamforming.Polar.coefficient_two
#print axioms Beamforming.Polar.coefficient_three
#print axioms Beamforming.Polar.physical_ray
#print axioms Beamforming.Polar.physical_shape
#print axioms Beamforming.Polar.expected_scaled_error
#print axioms Beamforming.Polar.coordinates_preserving
#print axioms Beamforming.Polar.coordinates_sqDist
#print axioms Beamforming.Polar.coordinates_spaced
#print axioms Beamforming.Polar.pull_threshold
#print axioms Beamforming.Polar.physical_constants_two
#print axioms Beamforming.Polar.physical_constants_three
#print axioms Beamforming.Polar.constants_pos
#print axioms Beamforming.Polar.planeWave_mem
#print axioms Beamforming.Polar.physical_threshold
#print axioms Beamforming.Profile.exponent_pos
#print axioms Beamforming.Profile.exponent_two_div
#print axioms Beamforming.Profile.peak_nn
#print axioms Beamforming.Profile.rms_nn
#print axioms Beamforming.Profile.peak_rms
#print axioms Beamforming.Profile.lpSq_mono
#print axioms Beamforming.Profile.lpSq_scale
#print axioms Beamforming.Profile.target_int
#print axioms Beamforming.Profile.profile_int
#print axioms Beamforming.Profile.factor_two
#print axioms Beamforming.Profile.peak_moment
#print axioms Beamforming.Profile.one_sided
#print axioms Beamforming.Profile.one_sided_limit
#print axioms Beamforming.Profile.root_memLp
#print axioms Beamforming.Profile.geometric_mean
#print axioms Beamforming.Profile.holder_bound
#print axioms Beamforming.Profile.optimal_moment
#print axioms Beamforming.Profile.optimal_value
#print axioms Beamforming.Profile.clipped_range
#print axioms Beamforming.Profile.clipped_bounds
#print axioms Beamforming.Profile.clipped_pointwise
#print axioms Beamforming.Profile.clipped_limit
#print axioms Beamforming.Profile.profile_infimum
#print axioms Beamforming.shell_sum
#print axioms Beamforming.slab_power
#print axioms Beamforming.fixed_height_bounds
#print axioms Beamforming.Rigidity.Threshold.admissible
#print axioms Beamforming.Rigidity.weighted_integrable
#print axioms Beamforming.Rigidity.penalty_nonneg
#print axioms Beamforming.Rigidity.penalty_formula
#print axioms Beamforming.Rigidity.bathtub
#print axioms Beamforming.Rigidity.equality_iff
#print axioms Beamforming.Rigidity.empirical_mono
#print axioms Beamforming.Rigidity.empirical_shift
#print axioms Beamforming.Rigidity.cut_bounds
#print axioms Beamforming.Rigidity.cut_continuous
#print axioms Beamforming.Rigidity.cut_support
#print axioms Beamforming.Rigidity.cut_limit
#print axioms Beamforming.Rigidity.cut_integral
#print axioms Beamforming.Rigidity.VagueAlong.lower
#print axioms Beamforming.Rigidity.VagueAlong.weak
#print axioms Beamforming.Rigidity.rigidity
#print axioms Beamforming.Packing.fixed_layout_dual
#print axioms Beamforming.Packing.limit_dual
#print axioms Beamforming.Packing.shape_of_optimal
#print axioms Beamforming.Asymptotic.inv_scale_limit
#print axioms Beamforming.Asymptotic.scaled_lower
#print axioms Beamforming.Asymptotic.eventual_lower
#print axioms Beamforming.Asymptotic.sharp_interval
#print axioms SlabPacking.count_explicit
#print axioms SlabPacking.count_bound
#print axioms Beamforming.Polar.coordinates_separate
#print axioms Beamforming.Polar.polynomial_dense
#print axioms Beamforming.Polar.polynomial_smooth
#print axioms Beamforming.Polar.polynomial_dense_Lp
#print axioms Beamforming.Polar.approx_polynomial
#print axioms Beamforming.Polar.pairMagnitude_continuous
#print axioms Beamforming.Polar.pairMagnitude_ae
#print axioms Beamforming.Polar.pairMagnitude_sq
#print axioms Beamforming.Polar.inL2_ae
#print axioms Beamforming.Polar.inL2_continuous
#print axioms Beamforming.Polar.inL2_pairing
#print axioms Beamforming.Polar.two_le_dualExp
#print axioms Beamforming.Polar.pair_power_identity
#print axioms Beamforming.Polar.poly_inL2
#print axioms Beamforming.Polar.polynomial_approximation
#print axioms Beamforming.Polar.polyBound_eq
#print axioms Beamforming.Polar.polynomial_level_approximation
#print axioms Beamforming.Polar.selected_of_polynomial
#print axioms Beamforming.Polar.lower_of_polynomial
#print axioms Beamforming.Polar.interval_of_polynomial
#print axioms Beamforming.Polar.physical_amplitude_pos
#print axioms Beamforming.Polar.spatialWeight_nonneg
#print axioms Beamforming.Polar.polyWeight_nonneg
#print axioms Beamforming.Polar.polyEnvelope_continuous
#print axioms Beamforming.Polar.weight_continuousOn
#print axioms Beamforming.Polar.polyWeight_continuousOn
#print axioms Beamforming.Polar.weight_homogeneous
#print axioms Beamforming.Polar.polyWeight_homogeneous
#print axioms Beamforming.Polar.spatial_threshold
#print axioms Beamforming.Polar.polynomial_threshold
#print axioms Beamforming.Polar.square_estimate
#print axioms Beamforming.Polar.weight_estimate
#print axioms Beamforming.Polar.integral_estimate
#print axioms Beamforming.Polar.margin_pos
#print axioms Beamforming.Polar.margin_tendsto
#print axioms Beamforming.Polar.regularize_tendsto
#print axioms Beamforming.Polar.regularize_ae
#print axioms Beamforming.Polar.positive_moment
#print axioms Beamforming.Polar.spatial_integral_tendsto
#print axioms Beamforming.Polar.polynomial_weighted_approximation
#print axioms BeamNoise.stochastic_interval
#print axioms BeamNoise.stochastic_clipped_interval
#print axioms Beamforming.Packing.test_power_along
#print axioms Beamforming.Packing.collected_eq
#print axioms Beamforming.Packing.collected_along
#print axioms Beamforming.Packing.testScale_positive
#print axioms Beamforming.Packing.testScale_power
#print axioms Beamforming.Packing.uniform_test_power
#print axioms Beamforming.Packing.testCut_bounds
#print axioms Beamforming.Packing.testCut_continuous
#print axioms Beamforming.Packing.testCut_support
#print axioms Beamforming.Packing.testCut_eq
#print axioms Beamforming.Packing.testCut_integral
#print axioms Beamforming.Packing.outside_estimate
#print axioms Beamforming.Packing.FarEstimate.annular
#print axioms Beamforming.Packing.FarEstimate.decay
#print axioms Beamforming.Polar.collected_along_far
#print axioms Beamforming.Polar.polynomial_power_of_far
#print axioms Beamforming.Polar.polynomial_far_of_rays
#print axioms Beamforming.Packing.origin_sum
#print axioms Beamforming.Thinning.factor_pos
#print axioms Beamforming.Thinning.exists_separated
#print axioms Beamforming.Thinning.near_symm
#print axioms Beamforming.Thinning.card_near
#print axioms Beamforming.Thinning.exclusive
#print axioms Beamforming.Thinning.multiplier_nonneg
#print axioms Beamforming.Thinning.multiplier_le
#print axioms Beamforming.Thinning.unbiased
#print axioms Beamforming.Thinning.disjoint_moment
#print axioms Beamforming.Thinning.moment_le
#print axioms Beamforming.Thinning.covariance_le
#print axioms Beamforming.Thinning.planar_unit
#print axioms Beamforming.Thinning.grid_rate
#print axioms Beamforming.Thinning.pad
#print axioms Beamforming.Thinning.planar_design
#print axioms Beamforming.Thinning.finite_design
#print axioms Beamforming.Thinning.planar_rate
