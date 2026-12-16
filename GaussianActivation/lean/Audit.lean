module

import GaussianActivation

set_option pp.universes false
set_option pp.maxSteps 1000000

-- Variance.Basis
#check Variance.Basis.rotate
#print axioms Variance.Basis.rotate
#check Variance.Basis.orthogonal
#print axioms Variance.Basis.orthogonal
#check Variance.Basis.rotate_pull
#print axioms Variance.Basis.rotate_pull
#check Variance.Basis.rotate_push
#print axioms Variance.Basis.rotate_push
#check Variance.Basis.rotate_env
#print axioms Variance.Basis.rotate_env
#check Variance.Basis.environment_state
#print axioms Variance.Basis.environment_state
#check Variance.Basis.receiver_matrix
#print axioms Variance.Basis.receiver_matrix
#check Variance.Basis.complementary_matrix
#print axioms Variance.Basis.complementary_matrix
#check Variance.Basis.square_factor
#print axioms Variance.Basis.square_factor
#check Variance.Basis.unit_sum
#print axioms Variance.Basis.unit_sum
#check Variance.Basis.spectral_data
#print axioms Variance.Basis.spectral_data

-- Variance.Block
#check Variance.Block.word
#print axioms Variance.Block.word
#check Variance.Block.orthogonal
#print axioms Variance.Block.orthogonal
#check Variance.Block.frequencies
#print axioms Variance.Block.frequencies
#check Variance.Block.finite_information
#print axioms Variance.Block.finite_information

-- Variance.Blocks
#check Variance.Blocks.repeat_tr
#print axioms Variance.Blocks.repeat_tr
#check Variance.Blocks.repeat_sub
#print axioms Variance.Blocks.repeat_sub
#check Variance.Blocks.repeat_star
#print axioms Variance.Blocks.repeat_star
#check Variance.Blocks.repeat_mul
#print axioms Variance.Blocks.repeat_mul
#check Variance.Blocks.repeat_psd
#print axioms Variance.Blocks.repeat_psd
#check Variance.Blocks.repeat_diag
#print axioms Variance.Blocks.repeat_diag
#check Variance.Blocks.repeat_sqrt
#print axioms Variance.Blocks.repeat_sqrt

-- Variance.Bridge
#check Variance.Bridge.from_margin
#print axioms Variance.Bridge.from_margin
#check Variance.Bridge.from_failure
#print axioms Variance.Bridge.from_failure

-- Variance.Budget
#check Variance.Budget.slack
#print axioms Variance.Budget.slack
#check Variance.Budget.error
#print axioms Variance.Budget.error
#check Variance.Budget.slitWidth
#print axioms Variance.Budget.slitWidth
#check Variance.Budget.reach
#print axioms Variance.Budget.reach
#check Variance.Budget.size_lower
#print axioms Variance.Budget.size_lower
#check Variance.Budget.cutoff_ge_M
#print axioms Variance.Budget.cutoff_ge_M
#check Variance.Budget.size_ge_cutoff
#print axioms Variance.Budget.size_ge_cutoff
#check Variance.Budget.size_large
#print axioms Variance.Budget.size_large
#check Variance.Budget.error_pos
#print axioms Variance.Budget.error_pos
#check Variance.Budget.error_small
#print axioms Variance.Budget.error_small
#check Variance.Budget.restricted_error
#print axioms Variance.Budget.restricted_error
#check Variance.Budget.total_upper
#print axioms Variance.Budget.total_upper
#check Variance.Budget.slack_large
#print axioms Variance.Budget.slack_large
#check Variance.Budget.slack_positive
#print axioms Variance.Budget.slack_positive
#check Variance.Budget.error_slack
#print axioms Variance.Budget.error_slack
#check Variance.Budget.slit_small
#print axioms Variance.Budget.slit_small
#check Variance.Budget.max_density
#print axioms Variance.Budget.max_density
#check Variance.Budget.inv_sqrt
#print axioms Variance.Budget.inv_sqrt
#check Variance.Budget.max_error
#print axioms Variance.Budget.max_error
#check Variance.Budget.tolerance_finish
#print axioms Variance.Budget.tolerance_finish
#check Variance.Budget.geometry
#print axioms Variance.Budget.geometry
#check Variance.Budget.exponent_bound
#print axioms Variance.Budget.exponent_bound

-- Variance.Channel
#check Variance.Channel.Op
#print axioms Variance.Channel.Op
#check Variance.Channel.Heis
#print axioms Variance.Channel.Heis
#check Variance.Channel.pull
#print axioms Variance.Channel.pull
#check Variance.Channel.pull_apply
#print axioms Variance.Channel.pull_apply
#check Variance.Channel.symmCost
#print axioms Variance.Channel.symmCost
#check Variance.Channel.deficit
#print axioms Variance.Channel.deficit
#check Variance.Channel.Holds
#print axioms Variance.Channel.Holds
#check Variance.Channel.pull_star
#print axioms Variance.Channel.pull_star
#check Variance.Channel.pull_positive
#print axioms Variance.Channel.pull_positive
#check Variance.Channel.symmCost_hermitian
#print axioms Variance.Channel.symmCost_hermitian
#check Variance.Channel.deficit_hermitian
#print axioms Variance.Channel.deficit_hermitian
#check Variance.Channel.pull_one
#print axioms Variance.Channel.pull_one
#check Variance.Channel.schwarz_identity
#print axioms Variance.Channel.schwarz_identity
#check Variance.Channel.schwarz
#print axioms Variance.Channel.schwarz
#check Variance.Channel.cost_schwarz
#print axioms Variance.Channel.cost_schwarz
#check Variance.Channel.preprocess
#print axioms Variance.Channel.preprocess
#check Variance.Channel.postprocess
#print axioms Variance.Channel.postprocess
#check Variance.Channel.centered_identity
#print axioms Variance.Channel.centered_identity
#check Variance.Channel.scale_identity
#print axioms Variance.Channel.scale_identity
#check Variance.Channel.real_expectation
#print axioms Variance.Channel.real_expectation
#check Variance.Channel.real_norm
#print axioms Variance.Channel.real_norm
#check Variance.Channel.norm_pos
#print axioms Variance.Channel.norm_pos
#check Variance.Channel.normalize
#print axioms Variance.Channel.normalize
#check Variance.Channel.violation_iff
#print axioms Variance.Channel.violation_iff
#check Variance.Channel.transition
#print axioms Variance.Channel.transition
#check Variance.Channel.symmCost_positive
#print axioms Variance.Channel.symmCost_positive
#check Variance.Channel.centered_transition
#print axioms Variance.Channel.centered_transition
#check Variance.Channel.raiseQ
#print axioms Variance.Channel.raiseQ
#check Variance.Channel.raising_cost
#print axioms Variance.Channel.raising_cost
#check Variance.Channel.qubit_obstruction
#print axioms Variance.Channel.qubit_obstruction
#check Variance.Channel.converse
#print axioms Variance.Channel.converse
#check Variance.Channel.norm_expand
#print axioms Variance.Channel.norm_expand
#check Variance.Channel.frobenius_bound
#print axioms Variance.Channel.frobenius_bound
#check Variance.Channel.normalize_receiver
#print axioms Variance.Channel.normalize_receiver

-- Variance.Coefficients
#check Variance.Coefficients.output
#print axioms Variance.Coefficients.output
#check Variance.Coefficients.encode
#print axioms Variance.Coefficients.encode
#check Variance.Coefficients.output_add
#print axioms Variance.Coefficients.output_add
#check Variance.Coefficients.encode_add
#print axioms Variance.Coefficients.encode_add
#check Variance.Coefficients.ket_inner
#print axioms Variance.Coefficients.ket_inner
#check Variance.Coefficients.left_column
#print axioms Variance.Coefficients.left_column
#check Variance.Coefficients.left_inner
#print axioms Variance.Coefficients.left_inner
#check Variance.Coefficients.ket_trace
#print axioms Variance.Coefficients.ket_trace
#check Variance.Coefficients.output_mass
#print axioms Variance.Coefficients.output_mass
#check Variance.Coefficients.encode_inner
#print axioms Variance.Coefficients.encode_inner
#check Variance.Coefficients.separate
#print axioms Variance.Coefficients.separate
#check Variance.Coefficients.pair_mass
#print axioms Variance.Coefficients.pair_mass
#check Variance.Coefficients.transform
#print axioms Variance.Coefficients.transform
#check Variance.Coefficients.filterAt
#print axioms Variance.Coefficients.filterAt
#check Variance.Coefficients.read_eq
#print axioms Variance.Coefficients.read_eq
#check Variance.Coefficients.shift
#print axioms Variance.Coefficients.shift
#check Variance.Coefficients.filter_product
#print axioms Variance.Coefficients.filter_product
#check Variance.Coefficients.physical_inner
#print axioms Variance.Coefficients.physical_inner

-- Variance.Comparison
#check Variance.Comparison.envelope
#print axioms Variance.Comparison.envelope
#check Variance.Comparison.weight
#print axioms Variance.Comparison.weight
#check Variance.Comparison.kernel
#print axioms Variance.Comparison.kernel
#check Variance.Comparison.full
#print axioms Variance.Comparison.full
#check Variance.Comparison.envelope_cancel
#print axioms Variance.Comparison.envelope_cancel
#check Variance.Comparison.envelope_mass
#print axioms Variance.Comparison.envelope_mass
#check Variance.Comparison.diagonal
#print axioms Variance.Comparison.diagonal
#check Variance.Comparison.complete_density
#print axioms Variance.Comparison.complete_density
#check Variance.Comparison.exact_kernel
#print axioms Variance.Comparison.exact_kernel
#check Variance.Comparison.difference
#print axioms Variance.Comparison.difference
#check Variance.Comparison.center
#print axioms Variance.Comparison.center
#check Variance.Comparison.exponent
#print axioms Variance.Comparison.exponent
#check Variance.Comparison.match_ideal
#print axioms Variance.Comparison.match_ideal
#check Variance.Comparison.full_bound
#print axioms Variance.Comparison.full_bound
#check Variance.Comparison.approximate_ideal
#print axioms Variance.Comparison.approximate_ideal

-- Variance.Completion
#check Variance.Completion.extend
#print axioms Variance.Completion.extend
#check Variance.Completion.pulled
#print axioms Variance.Completion.pulled
#check Variance.Completion.pure_entry
#print axioms Variance.Completion.pure_entry
#check Variance.Completion.branches
#print axioms Variance.Completion.branches
#check Variance.Completion.sends_of_branches
#print axioms Variance.Completion.sends_of_branches

-- Variance.Compression
#check Variance.Compression.mix
#print axioms Variance.Compression.mix
#check Variance.Compression.overlap
#print axioms Variance.Compression.overlap
#check Variance.Compression.squareIntegrable
#print axioms Variance.Compression.squareIntegrable
#check Variance.Compression.mix_inner
#print axioms Variance.Compression.mix_inner
#check Variance.Compression.int_inner
#print axioms Variance.Compression.int_inner
#check Variance.Compression.int_sq
#print axioms Variance.Compression.int_sq
#check Variance.Compression.integral_inner
#print axioms Variance.Compression.integral_inner
#check Variance.Compression.inner_cast
#print axioms Variance.Compression.inner_cast
#check Variance.Compression.positive
#print axioms Variance.Compression.positive
#check Variance.Compression.factor
#print axioms Variance.Compression.factor
#check Variance.Compression.block
#print axioms Variance.Compression.block
#check Variance.Compression.block_inner
#print axioms Variance.Compression.block_inner
#check Variance.Compression.block_integral
#print axioms Variance.Compression.block_integral
#check Variance.Compression.half
#print axioms Variance.Compression.half
#check Variance.Compression.realizes
#print axioms Variance.Compression.realizes
#check Variance.Compression.on_set
#print axioms Variance.Compression.on_set
#check Variance.Compression.exists_split
#print axioms Variance.Compression.exists_split
#check Variance.Compression.full
#print axioms Variance.Compression.full
#check Variance.Compression.restricted
#print axioms Variance.Compression.restricted
#check Variance.Compression.restricted_map
#print axioms Variance.Compression.restricted_map

-- Variance.Control
#check Variance.Regularity.Control
#print axioms Variance.Regularity.Control
#check Variance.Regularity.Control.inc
#print axioms Variance.Regularity.Control.inc
#check Variance.Regularity.Control.cont
#print axioms Variance.Regularity.Control.cont
#check Variance.Regularity.Control.reflect
#print axioms Variance.Regularity.Control.reflect
#check Variance.Regularity.Control.add
#print axioms Variance.Regularity.Control.add
#check Variance.Regularity.Control.mul
#print axioms Variance.Regularity.Control.mul
#check Variance.Regularity.Control.times
#print axioms Variance.Regularity.Control.times
#check Variance.Regularity.Control.compact
#print axioms Variance.Regularity.Control.compact
#check Variance.Regularity.clamp
#print axioms Variance.Regularity.clamp
#check Variance.Regularity.clamp_mem
#print axioms Variance.Regularity.clamp_mem
#check Variance.Regularity.clamp_lip
#print axioms Variance.Regularity.clamp_lip
#check Variance.Regularity.clamp_derivative
#print axioms Variance.Regularity.clamp_derivative
#check Variance.Regularity.cubic_lip
#print axioms Variance.Regularity.cubic_lip
#check Variance.Regularity.growth
#print axioms Variance.Regularity.growth
#check Variance.Regularity.growth_control
#print axioms Variance.Regularity.growth_control

-- Variance.Converse
#check Variance.Converse.pure
#print axioms Variance.Converse.pure
#check Variance.Converse.reliable
#print axioms Variance.Converse.reliable
#check Variance.Converse.plane
#print axioms Variance.Converse.plane
#check Variance.Converse.pairState
#print axioms Variance.Converse.pairState
#check Variance.Converse.pairProj
#print axioms Variance.Converse.pairProj
#check Variance.Converse.sample
#print axioms Variance.Converse.sample
#check Variance.Converse.sq_scale
#print axioms Variance.Converse.sq_scale
#check Variance.Converse.pair_sample
#print axioms Variance.Converse.pair_sample
#check Variance.Converse.pair_norm
#print axioms Variance.Converse.pair_norm
#check Variance.Converse.pair_pure
#print axioms Variance.Converse.pair_pure
#check Variance.Converse.sample_sum
#print axioms Variance.Converse.sample_sum
#check Variance.Converse.plane_le
#print axioms Variance.Converse.plane_le
#check Variance.Converse.obstruction
#print axioms Variance.Converse.obstruction
#check Variance.Converse.reliable_block
#print axioms Variance.Converse.reliable_block
#check Variance.Converse.sends
#print axioms Variance.Converse.sends
#check Variance.Converse.code_failure
#print axioms Variance.Converse.code_failure
#check Variance.Converse.achievable
#print axioms Variance.Converse.achievable
#check Variance.Converse.eventual_failure
#print axioms Variance.Converse.eventual_failure
#check Variance.Converse.positive_rate_witness
#print axioms Variance.Converse.positive_rate_witness

-- Variance.Coordinates
#check Variance.Reduction.coordinates
#print axioms Variance.Reduction.coordinates

-- Variance.Cutoff
#check Variance.Cutoff.Profile
#print axioms Variance.Cutoff.Profile
#check Variance.Cutoff.surviving
#print axioms Variance.Cutoff.surviving
#check Variance.Cutoff.surviving_bounds
#print axioms Variance.Cutoff.surviving_bounds
#check Variance.Cutoff.surviving_int
#print axioms Variance.Cutoff.surviving_int
#check Variance.Cutoff.slit
#print axioms Variance.Cutoff.slit
#check Variance.Cutoff.removed
#print axioms Variance.Cutoff.removed
#check Variance.Cutoff.retained_weight
#print axioms Variance.Cutoff.retained_weight

-- Variance.Cuts
#check Variance.Cuts.kept
#print axioms Variance.Cuts.kept
#check Variance.Cuts.environment
#print axioms Variance.Cuts.environment
#check Variance.Cuts.product_diag
#print axioms Variance.Cuts.product_diag
#check Variance.Cuts.rotate_mul
#print axioms Variance.Cuts.rotate_mul
#check Variance.Cuts.rotate_trace
#print axioms Variance.Cuts.rotate_trace
#check Variance.Cuts.receiver
#print axioms Variance.Cuts.receiver

-- Variance.Decoding
#check Variance.Decoding.row
#print axioms Variance.Decoding.row
#check Variance.Decoding.admissible
#print axioms Variance.Decoding.admissible
#check Variance.Decoding.unit_columns
#print axioms Variance.Decoding.unit_columns
#check Variance.Decoding.entry
#print axioms Variance.Decoding.entry
#check Variance.Decoding.total
#print axioms Variance.Decoding.total

-- Variance.Detection
#check Variance.Detection.amplitude
#print axioms Variance.Detection.amplitude
#check Variance.Detection.ideal
#print axioms Variance.Detection.ideal
#check Variance.Detection.point
#print axioms Variance.Detection.point
#check Variance.Detection.point_mem
#print axioms Variance.Detection.point_mem
#check Variance.Detection.nondecrease
#print axioms Variance.Detection.nondecrease
#check Variance.Detection.sideError
#print axioms Variance.Detection.sideError
#check Variance.Detection.splitError
#print axioms Variance.Detection.splitError
#check Variance.Detection.side_le_split
#print axioms Variance.Detection.side_le_split
#check Variance.Detection.amplitude_continuous
#print axioms Variance.Detection.amplitude_continuous
#check Variance.Detection.all_effects
#print axioms Variance.Detection.all_effects
#check Variance.Detection.split_lower
#print axioms Variance.Detection.split_lower
#check Variance.Detection.retainedLoss
#print axioms Variance.Detection.retainedLoss
#check Variance.Detection.wrongMass
#print axioms Variance.Detection.wrongMass
#check Variance.Detection.split_major
#print axioms Variance.Detection.split_major
#check Variance.Detection.true_loss
#print axioms Variance.Detection.true_loss

-- Variance.Direct
#check Variance.Coding.at_length
#print axioms Variance.Coding.at_length
#check Variance.Coding.transfer
#print axioms Variance.Coding.transfer
#check Variance.Coding.direct
#print axioms Variance.Coding.direct

-- Variance.Endpoint
#check Variance.Endpoint.zero_at
#print axioms Variance.Endpoint.zero_at
#check Variance.Endpoint.mass_tone
#print axioms Variance.Endpoint.mass_tone
#check Variance.Endpoint.test_kernel
#print axioms Variance.Endpoint.test_kernel
#check Variance.Endpoint.spectral_gap
#print axioms Variance.Endpoint.spectral_gap

-- Variance.Entropy
#check Variance.Entropy.Op
#print axioms Variance.Entropy.Op
#check Variance.Entropy.tr
#print axioms Variance.Entropy.tr
#check Variance.Entropy.entropy
#print axioms Variance.Entropy.entropy
#check Variance.Entropy.diag
#print axioms Variance.Entropy.diag
#check Variance.Entropy.U
#print axioms Variance.Entropy.U
#check Variance.Entropy.spectral
#print axioms Variance.Entropy.spectral
#check Variance.Entropy.tr_sum
#print axioms Variance.Entropy.tr_sum
#check Variance.Entropy.tr_add
#print axioms Variance.Entropy.tr_add
#check Variance.Entropy.tr_sub
#print axioms Variance.Entropy.tr_sub
#check Variance.Entropy.cycle
#print axioms Variance.Entropy.cycle
#check Variance.Entropy.tr_adj
#print axioms Variance.Entropy.tr_adj
#check Variance.Entropy.nonneg
#print axioms Variance.Entropy.nonneg
#check Variance.Entropy.diagonal_sum
#print axioms Variance.Entropy.diagonal_sum
#check Variance.Entropy.unit_left
#print axioms Variance.Entropy.unit_left
#check Variance.Entropy.unit_right
#print axioms Variance.Entropy.unit_right
#check Variance.Entropy.cancel_left
#print axioms Variance.Entropy.cancel_left
#check Variance.Entropy.cancel_right
#print axioms Variance.Entropy.cancel_right
#check Variance.Entropy.spectral_id
#print axioms Variance.Entropy.spectral_id
#check Variance.Entropy.spectral_mul
#print axioms Variance.Entropy.spectral_mul
#check Variance.Entropy.spectral_tr
#print axioms Variance.Entropy.spectral_tr
#check Variance.Entropy.tr_eig
#print axioms Variance.Entropy.tr_eig
#check Variance.Entropy.diag_tr
#print axioms Variance.Entropy.diag_tr
#check Variance.Entropy.diag_entry
#print axioms Variance.Entropy.diag_entry
#check Variance.Entropy.trace_overlap
#print axioms Variance.Entropy.trace_overlap
#check Variance.Entropy.spectral_overlap
#print axioms Variance.Entropy.spectral_overlap
#check Variance.Entropy.diag_star
#print axioms Variance.Entropy.diag_star
#check Variance.Entropy.spectral_adj
#print axioms Variance.Entropy.spectral_adj
#check Variance.Entropy.spectral_pos
#print axioms Variance.Entropy.spectral_pos
#check Variance.Entropy.spectral_one
#print axioms Variance.Entropy.spectral_one
#check Variance.Entropy.spectral_sub
#print axioms Variance.Entropy.spectral_sub
#check Variance.Entropy.spectral_trace_left
#print axioms Variance.Entropy.spectral_trace_left
#check Variance.Entropy.spectral_trace_right
#print axioms Variance.Entropy.spectral_trace_right
#check Variance.Entropy.eig_measure
#print axioms Variance.Entropy.eig_measure
#check Variance.Entropy.eig_rotate
#print axioms Variance.Entropy.eig_rotate
#check Variance.Entropy.support
#print axioms Variance.Entropy.support
#check Variance.Entropy.energy
#print axioms Variance.Entropy.energy
#check Variance.Entropy.tr_cross
#print axioms Variance.Entropy.tr_cross
#check Variance.Entropy.energy_cross
#print axioms Variance.Entropy.energy_cross
#check Variance.Entropy.tr_self_cross
#print axioms Variance.Entropy.tr_self_cross
#check Variance.Entropy.tr_self_other
#print axioms Variance.Entropy.tr_self_other
#check Variance.Entropy.cross_square
#print axioms Variance.Entropy.cross_square
#check Variance.Entropy.pinv
#print axioms Variance.Entropy.pinv
#check Variance.Entropy.trace_pos_inverse
#print axioms Variance.Entropy.trace_pos_inverse
#check Variance.Entropy.trace_log_order
#print axioms Variance.Entropy.trace_log_order
#check Variance.Entropy.klein
#print axioms Variance.Entropy.klein
#check Variance.Entropy.uncertainty
#print axioms Variance.Entropy.uncertainty
#check Variance.Entropy.uncertainty_lower
#print axioms Variance.Entropy.uncertainty_lower
#check Variance.Entropy.indicatorPos
#print axioms Variance.Entropy.indicatorPos
#check Variance.Entropy.projection_positive
#print axioms Variance.Entropy.projection_positive
#check Variance.Entropy.projection_trace
#print axioms Variance.Entropy.projection_trace
#check Variance.Entropy.discarded_test
#print axioms Variance.Entropy.discarded_test
#check Variance.Entropy.rectangular
#print axioms Variance.Entropy.rectangular
#check Variance.Entropy.transpose_entropy
#print axioms Variance.Entropy.transpose_entropy
#check Variance.Entropy.pure_compat
#print axioms Variance.Entropy.pure_compat
#check Variance.Entropy.entropy_diagonalize
#print axioms Variance.Entropy.entropy_diagonalize
#check Variance.Entropy.entropy_scale
#print axioms Variance.Entropy.entropy_scale
#check Variance.Entropy.retained
#print axioms Variance.Entropy.retained
#check Variance.Entropy.discarded
#print axioms Variance.Entropy.discarded
#check Variance.Entropy.retained_psd
#print axioms Variance.Entropy.retained_psd
#check Variance.Entropy.discarded_psd
#print axioms Variance.Entropy.discarded_psd
#check Variance.Entropy.equal_mass
#print axioms Variance.Entropy.equal_mass
#check Variance.Entropy.weight
#print axioms Variance.Entropy.weight
#check Variance.Entropy.coherent
#print axioms Variance.Entropy.coherent
#check Variance.Entropy.cancellation
#print axioms Variance.Entropy.cancellation

-- Variance.Expansion
#check Variance.Expansion.Second
#print axioms Variance.Expansion.Second
#check Variance.Expansion.combine
#print axioms Variance.Expansion.combine
#check Variance.Expansion.Second.map
#print axioms Variance.Expansion.Second.map
#check Variance.Expansion.prod_bound
#print axioms Variance.Expansion.prod_bound
#check Variance.Expansion.unit_left
#print axioms Variance.Expansion.unit_left
#check Variance.Expansion.sum_bound
#print axioms Variance.Expansion.sum_bound
#check Variance.Expansion.Second.mul
#print axioms Variance.Expansion.Second.mul
#check Variance.Expansion.third_exp
#print axioms Variance.Expansion.third_exp
#check Variance.Expansion.exp_small
#print axioms Variance.Expansion.exp_small
#check Variance.Expansion.telescope
#print axioms Variance.Expansion.telescope
#check Variance.Expansion.power_error
#print axioms Variance.Expansion.power_error

-- Variance.Experiment
#check Variance.Experiment.Vec
#print axioms Variance.Experiment.Vec
#check Variance.Experiment.row
#print axioms Variance.Experiment.row
#check Variance.Experiment.diagonal_norm
#print axioms Variance.Experiment.diagonal_norm
#check Variance.Experiment.effect_trace
#print axioms Variance.Experiment.effect_trace
#check Variance.Experiment.amplitudes
#print axioms Variance.Experiment.amplitudes
#check Variance.Experiment.square_pair
#print axioms Variance.Experiment.square_pair
#check Variance.Experiment.matrix_gap
#print axioms Variance.Experiment.matrix_gap
#check Variance.Experiment.signMass
#print axioms Variance.Experiment.signMass
#check Variance.Experiment.total_sign
#print axioms Variance.Experiment.total_sign
#check Variance.Experiment.wrong_sign
#print axioms Variance.Experiment.wrong_sign
#check Variance.Experiment.mass_balance
#print axioms Variance.Experiment.mass_balance
#check Variance.Experiment.sampled
#print axioms Variance.Experiment.sampled
#check Variance.Experiment.observed
#print axioms Variance.Experiment.observed
#check Variance.Experiment.observed_mass
#print axioms Variance.Experiment.observed_mass
#check Variance.Experiment.observed_loss
#print axioms Variance.Experiment.observed_loss
#check Variance.Experiment.finite_experiment
#print axioms Variance.Experiment.finite_experiment

-- Variance.Expurgation
#check Variance.Expurgation.small_entries
#print axioms Variance.Expurgation.small_entries
#check Variance.Expurgation.select
#print axioms Variance.Expurgation.select

-- Variance.Finite
#check Variance.Bridge.finite_state
#print axioms Variance.Bridge.finite_state
#check Variance.Bridge.positive_information
#print axioms Variance.Bridge.positive_information

-- Variance.Frame
#check Variance.Frame.form
#print axioms Variance.Frame.form
#check Variance.Frame.sqForm
#print axioms Variance.Frame.sqForm
#check Variance.Frame.symmetric
#print axioms Variance.Frame.symmetric
#check Variance.Frame.invertX
#print axioms Variance.Frame.invertX
#check Variance.Frame.invertY
#print axioms Variance.Frame.invertY
#check Variance.Frame.invert
#print axioms Variance.Frame.invert
#check Variance.Frame.zero_cross
#print axioms Variance.Frame.zero_cross
#check Variance.Frame.orthogonal_axes
#print axioms Variance.Frame.orthogonal_axes
#check Variance.Frame.Axes
#print axioms Variance.Frame.Axes
#check Variance.Frame.axes
#print axioms Variance.Frame.axes
#check Variance.Frame.Axes.det
#print axioms Variance.Frame.Axes.det
#check Variance.Frame.Axes.length
#print axioms Variance.Frame.Axes.length
#check Variance.Frame.subtract_gain
#print axioms Variance.Frame.subtract_gain
#check Variance.Frame.covariance_det
#print axioms Variance.Frame.covariance_det
#check Variance.Frame.Axes.residual
#print axioms Variance.Frame.Axes.residual
#check Variance.Frame.area_margin
#print axioms Variance.Frame.area_margin
#check Variance.Frame.Axes.area_bound
#print axioms Variance.Frame.Axes.area_bound
#check Variance.Frame.Axes.row_bound
#print axioms Variance.Frame.Axes.row_bound

-- Variance.Frequency
#check Variance.Frequency.wave
#print axioms Variance.Frequency.wave
#check Variance.Frequency.tone
#print axioms Variance.Frequency.tone
#check Variance.Frequency.wave_norm
#print axioms Variance.Frequency.wave_norm
#check Variance.Frequency.tone_norm
#print axioms Variance.Frequency.tone_norm
#check Variance.Frequency.wave_add
#print axioms Variance.Frequency.wave_add
#check Variance.Frequency.wave_zero
#print axioms Variance.Frequency.wave_zero
#check Variance.Frequency.tone_zero
#print axioms Variance.Frequency.tone_zero
#check Variance.Frequency.tone_conj
#print axioms Variance.Frequency.tone_conj
#check Variance.Frequency.tone_add
#print axioms Variance.Frequency.tone_add
#check Variance.Frequency.tone_cont
#print axioms Variance.Frequency.tone_cont
#check Variance.Frequency.invert
#print axioms Variance.Frequency.invert
#check Variance.Frequency.coeff
#print axioms Variance.Frequency.coeff
#check Variance.Frequency.truncate
#print axioms Variance.Frequency.truncate
#check Variance.Frequency.Approx
#print axioms Variance.Frequency.Approx
#check Variance.Frequency.Regular
#print axioms Variance.Frequency.Regular
#check Variance.Frequency.transform_int
#print axioms Variance.Frequency.transform_int
#check Variance.Frequency.transform_bound
#print axioms Variance.Frequency.transform_bound
#check Variance.Frequency.unit_scale
#print axioms Variance.Frequency.unit_scale
#check Variance.Frequency.coeff_bound
#print axioms Variance.Frequency.coeff_bound
#check Variance.Frequency.coeff_int
#print axioms Variance.Frequency.coeff_int
#check Variance.Frequency.wave_average
#print axioms Variance.Frequency.wave_average
#check Variance.Frequency.inverse_density
#print axioms Variance.Frequency.inverse_density
#check Variance.Frequency.joint
#print axioms Variance.Frequency.joint
#check Variance.Frequency.convolution
#print axioms Variance.Frequency.convolution
#check Variance.Frequency.absolute_density
#print axioms Variance.Frequency.absolute_density
#check Variance.Frequency.density_dist
#print axioms Variance.Frequency.density_dist
#check Variance.Frequency.smoothing
#print axioms Variance.Frequency.smoothing
#check Variance.Frequency.tail_int
#print axioms Variance.Frequency.tail_int
#check Variance.Frequency.truncate_error
#print axioms Variance.Frequency.truncate_error
#check Variance.Frequency.regular_approx
#print axioms Variance.Frequency.regular_approx
#check Variance.Frequency.modulated
#print axioms Variance.Frequency.modulated
#check Variance.Frequency.invert_cont
#print axioms Variance.Frequency.invert_cont
#check Variance.Frequency.Approx.bound
#print axioms Variance.Frequency.Approx.bound

-- Variance.Gaussian
#check Variance.Gaussian.Modes
#print axioms Variance.Gaussian.Modes
#check Variance.Gaussian.basis
#print axioms Variance.Gaussian.basis
#check Variance.Gaussian.basis_mem
#print axioms Variance.Gaussian.basis_mem
#check Variance.Gaussian.bare
#print axioms Variance.Gaussian.bare
#check Variance.Gaussian.vector
#print axioms Variance.Gaussian.vector
#check Variance.Gaussian.kernel
#print axioms Variance.Gaussian.kernel
#check Variance.Gaussian.real_kernel
#print axioms Variance.Gaussian.real_kernel
#check Variance.Gaussian.vector_norm
#print axioms Variance.Gaussian.vector_norm
#check Variance.Gaussian.scalar_diff
#print axioms Variance.Gaussian.scalar_diff

-- Variance.Gram
#check Variance.Gram.mass
#print axioms Variance.Gram.mass
#check Variance.Gram.mass_nonneg
#print axioms Variance.Gram.mass_nonneg
#check Variance.Gram.mass_add
#print axioms Variance.Gram.mass_add
#check Variance.Gram.mass_smul
#print axioms Variance.Gram.mass_smul
#check Variance.Gram.mass_single
#print axioms Variance.Gram.mass_single
#check Variance.Gram.graphBound
#print axioms Variance.Gram.graphBound
#check Variance.Gram.lift_scalar
#print axioms Variance.Gram.lift_scalar
#check Variance.Gram.synthesis_square
#print axioms Variance.Gram.synthesis_square
#check Variance.Gram.kernel_bound
#print axioms Variance.Gram.kernel_bound
#check Variance.Gram.uniform_transfer
#print axioms Variance.Gram.uniform_transfer
#check Variance.Gram.effect_transfer
#print axioms Variance.Gram.effect_transfer
#check Variance.Gram.pick_side
#print axioms Variance.Gram.pick_side

-- Variance.Inversion
#check Variance.Frequency.Interchanges
#print axioms Variance.Frequency.Interchanges
#check Variance.Frequency.Interchanges.sub
#print axioms Variance.Frequency.Interchanges.sub
#check Variance.Frequency.Interchanges.subst
#print axioms Variance.Frequency.Interchanges.subst
#check Variance.Frequency.Interchanges.point
#print axioms Variance.Frequency.Interchanges.point
#check Variance.Frequency.Interchanges.mul
#print axioms Variance.Frequency.Interchanges.mul
#check Variance.Frequency.Interchanges.sum
#print axioms Variance.Frequency.Interchanges.sum
#check Variance.Frequency.finite_response
#print axioms Variance.Frequency.finite_response
#check Variance.Frequency.measured_response
#print axioms Variance.Frequency.measured_response
#check Variance.Frequency.extend_one
#print axioms Variance.Frequency.extend_one
#check Variance.Frequency.Bounded
#print axioms Variance.Frequency.Bounded
#check Variance.Frequency.Slot
#print axioms Variance.Frequency.Slot
#check Variance.Frequency.Slot.sub
#print axioms Variance.Frequency.Slot.sub
#check Variance.Frequency.bounded_tone
#print axioms Variance.Frequency.bounded_tone
#check Variance.Frequency.Regular.bound
#print axioms Variance.Frequency.Regular.bound
#check Variance.Frequency.Regular.approx_bound
#print axioms Variance.Frequency.Regular.approx_bound
#check Variance.Frequency.measurable_int
#print axioms Variance.Frequency.measurable_int
#check Variance.Frequency.measured_slot
#print axioms Variance.Frequency.measured_slot
#check Variance.Frequency.Response
#print axioms Variance.Frequency.Response
#check Variance.Frequency.Four
#print axioms Variance.Frequency.Four
#check Variance.Frequency.Four.sub
#print axioms Variance.Frequency.Four.sub
#check Variance.Frequency.four_lift
#print axioms Variance.Frequency.four_lift
#check Variance.Frequency.four_stability
#print axioms Variance.Frequency.four_stability
#check Variance.Frequency.four_budget
#print axioms Variance.Frequency.four_budget
#check Variance.Frequency.four_compare
#print axioms Variance.Frequency.four_compare
#check Variance.Frequency.one_compare
#print axioms Variance.Frequency.one_compare

-- Variance.Joint
#check Variance.Joint.left
#print axioms Variance.Joint.left
#check Variance.Joint.right
#print axioms Variance.Joint.right
#check Variance.Joint.left_star
#print axioms Variance.Joint.left_star
#check Variance.Joint.right_star
#print axioms Variance.Joint.right_star
#check Variance.Joint.left_mul
#print axioms Variance.Joint.left_mul
#check Variance.Joint.right_mul
#print axioms Variance.Joint.right_mul
#check Variance.Joint.commute
#print axioms Variance.Joint.commute
#check Variance.Joint.left_unit
#print axioms Variance.Joint.left_unit
#check Variance.Joint.first
#print axioms Variance.Joint.first
#check Variance.Joint.second
#print axioms Variance.Joint.second
#check Variance.Joint.first_one
#print axioms Variance.Joint.first_one
#check Variance.Joint.split_cost
#print axioms Variance.Joint.split_cost
#check Variance.Joint.joint_cost
#print axioms Variance.Joint.joint_cost
#check Variance.Joint.compatible
#print axioms Variance.Joint.compatible
#check Variance.Joint.regroup
#print axioms Variance.Joint.regroup
#check Variance.Joint.first_pack
#print axioms Variance.Joint.first_pack
#check Variance.Joint.second_pack
#print axioms Variance.Joint.second_pack
#check Variance.Joint.all_powers
#print axioms Variance.Joint.all_powers

-- Variance.Length
#check Variance.Coding.dimension
#print axioms Variance.Coding.dimension
#check Variance.Coding.rounding
#print axioms Variance.Coding.rounding
#check Variance.Coding.effective_size
#print axioms Variance.Coding.effective_size
#check Variance.Coding.budget_length
#print axioms Variance.Coding.budget_length

-- Variance.Limit
#check Variance.Frequency.averaged
#print axioms Variance.Frequency.averaged
#check Variance.Frequency.weight_mul
#print axioms Variance.Frequency.weight_mul
#check Variance.Frequency.averaged_final
#print axioms Variance.Frequency.averaged_final
#check Variance.Frequency.measured_four
#print axioms Variance.Frequency.measured_four
#check Variance.Limit.Plane
#print axioms Variance.Limit.Plane
#check Variance.Limit.law
#print axioms Variance.Limit.law
#check Variance.Limit.prefactor
#print axioms Variance.Limit.prefactor
#check Variance.Limit.gaussianWeight
#print axioms Variance.Limit.gaussianWeight
#check Variance.Limit.X₁
#print axioms Variance.Limit.X₁
#check Variance.Limit.X₂
#print axioms Variance.Limit.X₂
#check Variance.Limit.X₃
#print axioms Variance.Limit.X₃
#check Variance.Limit.X₄
#print axioms Variance.Limit.X₄
#check Variance.Limit.test
#print axioms Variance.Limit.test
#check Variance.Limit.weight_int
#print axioms Variance.Limit.weight_int
#check Variance.Limit.weight_total
#print axioms Variance.Limit.weight_total
#check Variance.Limit.test_four
#print axioms Variance.Limit.test_four
#check Variance.Limit.phase
#print axioms Variance.Limit.phase
#check Variance.Limit.single_int
#print axioms Variance.Limit.single_int
#check Variance.Limit.phase_value
#print axioms Variance.Limit.phase_value
#check Variance.Limit.asComplex
#print axioms Variance.Limit.asComplex
#check Variance.Limit.readout
#print axioms Variance.Limit.readout
#check Variance.Limit.kernel_eval
#print axioms Variance.Limit.kernel_eval

-- Variance.Local
#check Variance.Local.push
#print axioms Variance.Local.push
#check Variance.Local.dilate
#print axioms Variance.Local.dilate
#check Variance.Local.trace_dual
#print axioms Variance.Local.trace_dual
#check Variance.Local.out_retained
#print axioms Variance.Local.out_retained
#check Variance.Local.preserves
#print axioms Variance.Local.preserves
#check Variance.Local.weight_dilate
#print axioms Variance.Local.weight_dilate
#check Variance.Local.uncertainty_push
#print axioms Variance.Local.uncertainty_push
#check Variance.Local.cut
#print axioms Variance.Local.cut
#check Variance.Local.cut_apply
#print axioms Variance.Local.cut_apply
#check Variance.Local.cut_pair
#print axioms Variance.Local.cut_pair
#check Variance.Local.cut_tp
#print axioms Variance.Local.cut_tp
#check Variance.Local.out_discarded
#print axioms Variance.Local.out_discarded
#check Variance.Local.receiver
#print axioms Variance.Local.receiver

-- Variance.Measurement
#check Variance.Measurement.line
#print axioms Variance.Measurement.line
#check Variance.Measurement.testValue
#print axioms Variance.Measurement.testValue
#check Variance.Measurement.testRate
#print axioms Variance.Measurement.testRate
#check Variance.Measurement.predict
#print axioms Variance.Measurement.predict
#check Variance.Measurement.cost
#print axioms Variance.Measurement.cost
#check Variance.Measurement.costRate
#print axioms Variance.Measurement.costRate
#check Variance.Measurement.line_pos
#print axioms Variance.Measurement.line_pos
#check Variance.Measurement.line_deriv
#print axioms Variance.Measurement.line_deriv
#check Variance.Measurement.test_deriv
#print axioms Variance.Measurement.test_deriv
#check Variance.Measurement.cost_deriv
#print axioms Variance.Measurement.cost_deriv
#check Variance.Measurement.cost_difference
#print axioms Variance.Measurement.cost_difference
#check Variance.Measurement.cost_rate_eq
#print axioms Variance.Measurement.cost_rate_eq
#check Variance.Measurement.test_rate_le
#print axioms Variance.Measurement.test_rate_le
#check Variance.Measurement.changeBasis
#print axioms Variance.Measurement.changeBasis
#check Variance.Measurement.objective
#print axioms Variance.Measurement.objective
#check Variance.Measurement.diag_eval
#print axioms Variance.Measurement.diag_eval
#check Variance.Measurement.diag_pair
#print axioms Variance.Measurement.diag_pair
#check Variance.Measurement.trace_pair
#print axioms Variance.Measurement.trace_pair
#check Variance.Measurement.trace_right
#print axioms Variance.Measurement.trace_right
#check Variance.Measurement.trace_left
#print axioms Variance.Measurement.trace_left
#check Variance.Measurement.source
#print axioms Variance.Measurement.source
#check Variance.Measurement.sourceRate
#print axioms Variance.Measurement.sourceRate
#check Variance.Measurement.source_deriv
#print axioms Variance.Measurement.source_deriv
#check Variance.Measurement.source_diff
#print axioms Variance.Measurement.source_diff
#check Variance.Measurement.objective_eq
#print axioms Variance.Measurement.objective_eq
#check Variance.Measurement.major
#print axioms Variance.Measurement.major
#check Variance.Measurement.compare
#print axioms Variance.Measurement.compare
#check Variance.Measurement.diag_prod
#print axioms Variance.Measurement.diag_prod
#check Variance.Measurement.objective_diag
#print axioms Variance.Measurement.objective_diag
#check Variance.Measurement.measurement_one
#print axioms Variance.Measurement.measurement_one
#check Variance.Measurement.measurement_pair
#print axioms Variance.Measurement.measurement_pair
#check Variance.Measurement.wrong
#print axioms Variance.Measurement.wrong
#check Variance.Measurement.sign_test
#print axioms Variance.Measurement.sign_test
#check Variance.Measurement.wrong_range
#print axioms Variance.Measurement.wrong_range
#check Variance.Measurement.confidence
#print axioms Variance.Measurement.confidence
#check Variance.Measurement.receiver_bound
#print axioms Variance.Measurement.receiver_bound
#check Variance.Measurement.coherent_test
#print axioms Variance.Measurement.coherent_test

-- Variance.Moments
#check Variance.Phase.Moments
#print axioms Variance.Phase.Moments
#check Variance.Phase.coefficient
#print axioms Variance.Phase.coefficient
#check Variance.Phase.real_part
#print axioms Variance.Phase.real_part
#check Variance.Phase.cancel
#print axioms Variance.Phase.cancel
#check Variance.Phase.evaluate
#print axioms Variance.Phase.evaluate

-- Variance.Normal
#check Variance.Normal.density
#print axioms Variance.Normal.density
#check Variance.Normal.window
#print axioms Variance.Normal.window
#check Variance.Normal.window_sq
#print axioms Variance.Normal.window_sq
#check Variance.Normal.int_density
#print axioms Variance.Normal.int_density
#check Variance.Normal.density_mass
#print axioms Variance.Normal.density_mass
#check Variance.Normal.density_nonneg
#print axioms Variance.Normal.density_nonneg
#check Variance.Normal.density_even
#print axioms Variance.Normal.density_even
#check Variance.Normal.density_max
#print axioms Variance.Normal.density_max
#check Variance.Normal.density_half
#print axioms Variance.Normal.density_half
#check Variance.Normal.window_cont
#print axioms Variance.Normal.window_cont
#check Variance.Normal.pulse
#print axioms Variance.Normal.pulse
#check Variance.Normal.pulse_cont
#print axioms Variance.Normal.pulse_cont
#check Variance.Normal.pulse_sq
#print axioms Variance.Normal.pulse_sq
#check Variance.Normal.pulse_int
#print axioms Variance.Normal.pulse_int
#check Variance.Normal.pulse_mass
#print axioms Variance.Normal.pulse_mass
#check Variance.Normal.translate_right
#print axioms Variance.Normal.translate_right
#check Variance.Normal.density_tail
#print axioms Variance.Normal.density_tail
#check Variance.Normal.half_capture
#print axioms Variance.Normal.half_capture
#check Variance.Normal.capture
#print axioms Variance.Normal.capture
#check Variance.Normal.characteristic
#print axioms Variance.Normal.characteristic
#check Variance.Normal.square_complete
#print axioms Variance.Normal.square_complete
#check Variance.Normal.smear
#print axioms Variance.Normal.smear
#check Variance.Normal.translate_tail
#print axioms Variance.Normal.translate_tail
#check Variance.Normal.translate_left_tail
#print axioms Variance.Normal.translate_left_tail

-- Variance.OneShot
#check Variance.OneShot.scaled
#print axioms Variance.OneShot.scaled
#check Variance.OneShot.compressed
#print axioms Variance.OneShot.compressed
#check Variance.OneShot.restricted
#print axioms Variance.OneShot.restricted
#check Variance.OneShot.fidelity
#print axioms Variance.OneShot.fidelity
#check Variance.OneShot.amplify
#print axioms Variance.OneShot.amplify

-- Variance.OneStep
#check Variance.Phase.prod_small
#print axioms Variance.Phase.prod_small
#check Variance.Phase.one_step
#print axioms Variance.Phase.one_step

-- Variance.Operational
#check Variance.Operational.identity_dominates
#print axioms Variance.Operational.identity_dominates
#check Variance.Operational.basis_pure
#print axioms Variance.Operational.basis_pure
#check Variance.Operational.single_bound
#print axioms Variance.Operational.single_bound
#check Variance.Operational.dimension_bound
#print axioms Variance.Operational.dimension_bound
#check Variance.Operational.block_bound
#print axioms Variance.Operational.block_bound
#check Variance.Operational.rate_bound
#print axioms Variance.Operational.rate_bound
#check Variance.Operational.capacity
#print axioms Variance.Operational.capacity
#check Variance.Operational.contains_zero
#print axioms Variance.Operational.contains_zero
#check Variance.Operational.upper
#print axioms Variance.Operational.upper
#check Variance.Operational.capacity_bounds
#print axioms Variance.Operational.capacity_bounds
#check Variance.Operational.le_capacity
#print axioms Variance.Operational.le_capacity
#check Variance.Operational.positive_iff
#print axioms Variance.Operational.positive_iff

-- Variance.Operator
#check Variance.Operator.dot_norm
#print axioms Variance.Operator.dot_norm
#check Variance.Operator.norm_vectors
#print axioms Variance.Operator.norm_vectors
#check Variance.Operator.norm_iff
#print axioms Variance.Operator.norm_iff
#check Variance.Operator.pull_norm
#print axioms Variance.Operator.pull_norm
#check Variance.Operator.expect_norm
#print axioms Variance.Operator.expect_norm
#check Variance.Operator.multiplier_sub
#print axioms Variance.Operator.multiplier_sub
#check Variance.Operator.multiplier_add
#print axioms Variance.Operator.multiplier_add
#check Variance.Operator.multiplier_smul
#print axioms Variance.Operator.multiplier_smul
#check Variance.Operator.multiplier_bound
#print axioms Variance.Operator.multiplier_bound
#check Variance.Operator.multiplier_stable
#print axioms Variance.Operator.multiplier_stable
#check Variance.Operator.identity_bound
#print axioms Variance.Operator.identity_bound
#check Variance.Operator.expect
#print axioms Variance.Operator.expect
#check Variance.Operator.expect_one
#print axioms Variance.Operator.expect_one
#check Variance.Operator.expect_star
#print axioms Variance.Operator.expect_star
#check Variance.Operator.expect_mul
#print axioms Variance.Operator.expect_mul
#check Variance.Operator.eigenvalue_le
#print axioms Variance.Operator.eigenvalue_le

-- Variance.Output
#check Variance.Output.sample
#print axioms Variance.Output.sample
#check Variance.Output.read
#print axioms Variance.Output.read
#check Variance.Output.finite_gap
#print axioms Variance.Output.finite_gap

-- Variance.Overlap
#check Variance.Overlap.mass
#print axioms Variance.Overlap.mass
#check Variance.Overlap.mean
#print axioms Variance.Overlap.mean
#check Variance.Overlap.combine
#print axioms Variance.Overlap.combine
#check Variance.Overlap.positive
#print axioms Variance.Overlap.positive
#check Variance.Overlap.gain
#print axioms Variance.Overlap.gain
#check Variance.Overlap.dot_bound
#print axioms Variance.Overlap.dot_bound
#check Variance.Overlap.dot_real
#print axioms Variance.Overlap.dot_real
#check Variance.Overlap.weighted
#print axioms Variance.Overlap.weighted
#check Variance.Overlap.subset_sum
#print axioms Variance.Overlap.subset_sum
#check Variance.Overlap.preserved
#print axioms Variance.Overlap.preserved
#check Variance.Overlap.attenuated
#print axioms Variance.Overlap.attenuated
#check Variance.Overlap.overlap
#print axioms Variance.Overlap.overlap
#check Variance.Overlap.defect
#print axioms Variance.Overlap.defect
#check Variance.Overlap.expectation
#print axioms Variance.Overlap.expectation
#check Variance.Overlap.defect_positive
#print axioms Variance.Overlap.defect_positive
#check Variance.Overlap.defect_trace
#print axioms Variance.Overlap.defect_trace
#check Variance.Overlap.from_error
#print axioms Variance.Overlap.from_error
#check Variance.Overlap.subspace
#print axioms Variance.Overlap.subspace

-- Variance.Padding
#check Variance.Padding.insertAt
#print axioms Variance.Padding.insertAt
#check Variance.Padding.extract
#print axioms Variance.Padding.extract
#check Variance.Padding.insert_entry
#print axioms Variance.Padding.insert_entry
#check Variance.Padding.isometry
#print axioms Variance.Padding.isometry
#check Variance.Padding.complete
#print axioms Variance.Padding.complete
#check Variance.Padding.forget
#print axioms Variance.Padding.forget
#check Variance.Padding.change_labels
#print axioms Variance.Padding.change_labels
#check Variance.Padding.precompose
#print axioms Variance.Padding.precompose
#check Variance.Padding.factor
#print axioms Variance.Padding.factor
#check Variance.Padding.recover
#print axioms Variance.Padding.recover
#check Variance.Padding.extension
#print axioms Variance.Padding.extension
#check Variance.Padding.slots
#print axioms Variance.Padding.slots
#check Variance.Padding.left_entry
#print axioms Variance.Padding.left_entry
#check Variance.Padding.right_entry
#print axioms Variance.Padding.right_entry
#check Variance.Padding.grouped
#print axioms Variance.Padding.grouped
#check Variance.Padding.reuse
#print axioms Variance.Padding.reuse
#check Variance.Padding.room
#print axioms Variance.Padding.room
#check Variance.Padding.ungroup
#print axioms Variance.Padding.ungroup

-- Variance.Parameters
#check Variance.Parameters.scale
#print axioms Variance.Parameters.scale
#check Variance.Parameters.width
#print axioms Variance.Parameters.width
#check Variance.Parameters.regularize
#print axioms Variance.Parameters.regularize
#check Variance.Parameters.root_bounds
#print axioms Variance.Parameters.root_bounds
#check Variance.Parameters.positive_width
#print axioms Variance.Parameters.positive_width
#check Variance.Parameters.scale_lower
#print axioms Variance.Parameters.scale_lower
#check Variance.Parameters.small
#print axioms Variance.Parameters.small
#check Variance.Parameters.large
#print axioms Variance.Parameters.large
#check Variance.Parameters.radial
#print axioms Variance.Parameters.radial
#check Variance.Parameters.spectral
#print axioms Variance.Parameters.spectral
#check Variance.Parameters.propagation
#print axioms Variance.Parameters.propagation
#check Variance.Parameters.Bounds
#print axioms Variance.Parameters.Bounds
#check Variance.Parameters.calibrate
#print axioms Variance.Parameters.calibrate

-- Variance.Phase
#check Variance.Phase.step
#print axioms Variance.Phase.step
#check Variance.Phase.copies_lower
#print axioms Variance.Phase.copies_lower
#check Variance.Phase.step_id
#print axioms Variance.Phase.step_id
#check Variance.Phase.step_small
#print axioms Variance.Phase.step_small
#check Variance.Phase.power_budget
#print axioms Variance.Phase.power_budget
#check Variance.Phase.exp_identity
#print axioms Variance.Phase.exp_identity
#check Variance.Phase.compare_power
#print axioms Variance.Phase.compare_power
#check Variance.Phase.tensor_estimate
#print axioms Variance.Phase.tensor_estimate

-- Variance.Plane
#check Variance.Plane.flip
#print axioms Variance.Plane.flip
#check Variance.Plane.flip_star
#print axioms Variance.Plane.flip_star
#check Variance.Plane.rank_one
#print axioms Variance.Plane.rank_one
#check Variance.Plane.flip_apply
#print axioms Variance.Plane.flip_apply
#check Variance.Plane.rank_one_bound
#print axioms Variance.Plane.rank_one_bound
#check Variance.Plane.flip_bound
#print axioms Variance.Plane.flip_bound
#check Variance.Plane.moments
#print axioms Variance.Plane.moments

-- Variance.Polar
#check Variance.Polar.product_nonneg
#print axioms Variance.Polar.product_nonneg
#check Variance.Polar.projection_complement
#print axioms Variance.Polar.projection_complement
#check Variance.Polar.projection_trace_le
#print axioms Variance.Polar.projection_trace_le
#check Variance.Polar.frobenius
#print axioms Variance.Polar.frobenius
#check Variance.Polar.tr_smul
#print axioms Variance.Polar.tr_smul
#check Variance.Polar.trace_cs
#print axioms Variance.Polar.trace_cs
#check Variance.Polar.projection_bound
#print axioms Variance.Polar.projection_bound
#check Variance.Polar.alignment
#print axioms Variance.Polar.alignment
#check Variance.Polar.factor
#print axioms Variance.Polar.factor

-- Variance.Prepare
#check Variance.Plane.prepare
#print axioms Variance.Plane.prepare

-- Variance.Processing
#check Variance.Processing.test_rate_eq
#print axioms Variance.Processing.test_rate_eq
#check Variance.Processing.attainment
#print axioms Variance.Processing.attainment
#check Variance.Processing.comparison
#print axioms Variance.Processing.comparison
#check Variance.Processing.product_nonneg
#print axioms Variance.Processing.product_nonneg
#check Variance.Processing.product_mono
#print axioms Variance.Processing.product_mono
#check Variance.Processing.objective_mono
#print axioms Variance.Processing.objective_mono
#check Variance.Processing.data_processing
#print axioms Variance.Processing.data_processing

-- Variance.Products
#check Variance.Tensor.pack_single
#print axioms Variance.Tensor.pack_single
#check Variance.Tensor.ext_pack
#print axioms Variance.Tensor.ext_pack
#check Variance.Tensor.pull_pack
#print axioms Variance.Tensor.pull_pack
#check Variance.Tensor.pull_compose
#print axioms Variance.Tensor.pull_compose

-- Variance.ProductStates
#check Variance.ProductStates.trace_pack
#print axioms Variance.ProductStates.trace_pack
#check Variance.ProductStates.product_diag
#print axioms Variance.ProductStates.product_diag
#check Variance.ProductStates.product_state
#print axioms Variance.ProductStates.product_state
#check Variance.ProductStates.product_env
#print axioms Variance.ProductStates.product_env
#check Variance.ProductStates.product_list
#print axioms Variance.ProductStates.product_list
#check Variance.ProductStates.pull_equal
#print axioms Variance.ProductStates.pull_equal
#check Variance.ProductStates.product_norm
#print axioms Variance.ProductStates.product_norm
#check Variance.ProductStates.product_reduced
#print axioms Variance.ProductStates.product_reduced
#check Variance.ProductStates.product_receive
#print axioms Variance.ProductStates.product_receive
#check Variance.ProductStates.product_unitary
#print axioms Variance.ProductStates.product_unitary

-- Variance.RandomCode
#check Variance.RandomCode.signs
#print axioms Variance.RandomCode.signs
#check Variance.RandomCode.mix
#print axioms Variance.RandomCode.mix
#check Variance.RandomCode.flat
#print axioms Variance.RandomCode.flat
#check Variance.RandomCode.reduced
#print axioms Variance.RandomCode.reduced
#check Variance.RandomCode.repeated
#print axioms Variance.RandomCode.repeated
#check Variance.RandomCode.mix_entry
#print axioms Variance.RandomCode.mix_entry
#check Variance.RandomCode.center_entry
#print axioms Variance.RandomCode.center_entry
#check Variance.RandomCode.expected_entry
#print axioms Variance.RandomCode.expected_entry
#check Variance.RandomCode.collision
#print axioms Variance.RandomCode.collision
#check Variance.RandomCode.state_identity
#print axioms Variance.RandomCode.state_identity
#check Variance.RandomCode.rows
#print axioms Variance.RandomCode.rows
#check Variance.RandomCode.exchange
#print axioms Variance.RandomCode.exchange
#check Variance.RandomCode.choose_signs
#print axioms Variance.RandomCode.choose_signs

-- Variance.Receiver
#check Variance.Receiver.part
#print axioms Variance.Receiver.part
#check Variance.Receiver.kraus
#print axioms Variance.Receiver.kraus
#check Variance.Receiver.part_pair
#print axioms Variance.Receiver.part_pair
#check Variance.Receiver.pair_sum
#print axioms Variance.Receiver.pair_sum
#check Variance.Receiver.completeness
#print axioms Variance.Receiver.completeness
#check Variance.Receiver.ket
#print axioms Variance.Receiver.ket
#check Variance.Receiver.field
#print axioms Variance.Receiver.field
#check Variance.Receiver.continuous_field
#print axioms Variance.Receiver.continuous_field
#check Variance.Receiver.row_dilate
#print axioms Variance.Receiver.row_dilate
#check Variance.Receiver.all_tests
#print axioms Variance.Receiver.all_tests
#check Variance.Receiver.field_add
#print axioms Variance.Receiver.field_add
#check Variance.Receiver.original_gap
#print axioms Variance.Receiver.original_gap

-- Variance.Reduction
#check Variance.Reduction.element
#print axioms Variance.Reduction.element
#check Variance.Reduction.mean
#print axioms Variance.Reduction.mean
#check Variance.Reduction.mean_star
#print axioms Variance.Reduction.mean_star
#check Variance.Reduction.mean_real
#print axioms Variance.Reduction.mean_real
#check Variance.Reduction.mean_reverse
#print axioms Variance.Reduction.mean_reverse
#check Variance.Reduction.mean_nonneg
#print axioms Variance.Reduction.mean_nonneg
#check Variance.Reduction.element_bound
#print axioms Variance.Reduction.element_bound
#check Variance.Reduction.schwarz_element
#print axioms Variance.Reduction.schwarz_element
#check Variance.Reduction.mean_bound
#print axioms Variance.Reduction.mean_bound
#check Variance.Reduction.margin_eq
#print axioms Variance.Reduction.margin_eq
#check Variance.Reduction.select_vector
#print axioms Variance.Reduction.select_vector
#check Variance.Reduction.split
#print axioms Variance.Reduction.split
#check Variance.Reduction.center_parts
#print axioms Variance.Reduction.center_parts
#check Variance.Reduction.observables
#print axioms Variance.Reduction.observables

-- Variance.Regroup
#check Variance.Regroup.trace_change
#print axioms Variance.Regroup.trace_change
#check Variance.Regroup.entropy_change
#print axioms Variance.Regroup.entropy_change
#check Variance.Regroup.push_change
#print axioms Variance.Regroup.push_change
#check Variance.Regroup.info_change
#print axioms Variance.Regroup.info_change
#check Variance.Regroup.unroll
#print axioms Variance.Regroup.unroll
#check Variance.Regroup.entries
#print axioms Variance.Regroup.entries
#check Variance.Regroup.flatten
#print axioms Variance.Regroup.flatten

-- Variance.RegularWords
#check Variance.Regularity.base
#print axioms Variance.Regularity.base
#check Variance.Regularity.base_ge
#print axioms Variance.Regularity.base_ge
#check Variance.Regularity.base_reach
#print axioms Variance.Regularity.base_reach
#check Variance.Regularity.base_width
#print axioms Variance.Regularity.base_width
#check Variance.Regularity.base_power
#print axioms Variance.Regularity.base_power
#check Variance.Regularity.base_growth
#print axioms Variance.Regularity.base_growth
#check Variance.Regularity.ramp_control
#print axioms Variance.Regularity.ramp_control
#check Variance.Regularity.base_two
#print axioms Variance.Regularity.base_two
#check Variance.Regularity.positive_control
#print axioms Variance.Regularity.positive_control
#check Variance.Regularity.both_control
#print axioms Variance.Regularity.both_control
#check Variance.Regularity.envelope_control
#print axioms Variance.Regularity.envelope_control
#check Variance.Regularity.support_pos
#print axioms Variance.Regularity.support_pos
#check Variance.Regularity.support_neg
#print axioms Variance.Regularity.support_neg
#check Variance.Regularity.support_both
#print axioms Variance.Regularity.support_both
#check Variance.Regularity.support_word
#print axioms Variance.Regularity.support_word
#check Variance.Regularity.regular_small
#print axioms Variance.Regularity.regular_small
#check Variance.Regularity.regular_plus
#print axioms Variance.Regularity.regular_plus
#check Variance.Regularity.regular_minus
#print axioms Variance.Regularity.regular_minus
#check Variance.Regularity.regular_joint
#print axioms Variance.Regularity.regular_joint
#check Variance.Regularity.regular_mass
#print axioms Variance.Regularity.regular_mass

-- Variance.Response
#check Variance.Response.spectral_slot
#print axioms Variance.Response.spectral_slot
#check Variance.Response.word_norm
#print axioms Variance.Response.word_norm
#check Variance.Response.mass
#print axioms Variance.Response.mass
#check Variance.Response.mass_slot
#print axioms Variance.Response.mass_slot
#check Variance.Response.ordered
#print axioms Variance.Response.ordered
#check Variance.Response.ordered_bound
#print axioms Variance.Response.ordered_bound
#check Variance.Response.physical
#print axioms Variance.Response.physical
#check Variance.Response.physical_four
#print axioms Variance.Response.physical_four

-- Variance.Restriction
#check Variance.Restriction.gram
#print axioms Variance.Restriction.gram
#check Variance.Restriction.missing
#print axioms Variance.Restriction.missing
#check Variance.Restriction.restrict
#print axioms Variance.Restriction.restrict
#check Variance.Restriction.totals
#print axioms Variance.Restriction.totals
#check Variance.Restriction.trace_subset
#print axioms Variance.Restriction.trace_subset
#check Variance.Restriction.retain
#print axioms Variance.Restriction.retain
#check Variance.Restriction.collision_le
#print axioms Variance.Restriction.collision_le

-- Variance.Rotation
#check Variance.Reduction.mix
#print axioms Variance.Reduction.mix
#check Variance.Reduction.mix_star
#print axioms Variance.Reduction.mix_star
#check Variance.Reduction.mix_center
#print axioms Variance.Reduction.mix_center
#check Variance.Reduction.mix_pair
#print axioms Variance.Reduction.mix_pair
#check Variance.Reduction.mix_gain
#print axioms Variance.Reduction.mix_gain
#check Variance.Reduction.mix_norm
#print axioms Variance.Reduction.mix_norm
#check Variance.Reduction.mixed_pos
#print axioms Variance.Reduction.mixed_pos
#check Variance.Reduction.phaseUnit
#print axioms Variance.Reduction.phaseUnit
#check Variance.Reduction.phase_norm
#print axioms Variance.Reduction.phase_norm
#check Variance.Reduction.phase_rotate
#print axioms Variance.Reduction.phase_rotate
#check Variance.Reduction.normalize_pair
#print axioms Variance.Reduction.normalize_pair
#check Variance.Reduction.residual
#print axioms Variance.Reduction.residual

-- Variance.Scalar
#check Variance.Scalar.quadrant_decay
#print axioms Variance.Scalar.quadrant_decay
#check Variance.Scalar.impossible_decay
#print axioms Variance.Scalar.impossible_decay
#check Variance.Scalar.weighted_energy
#print axioms Variance.Scalar.weighted_energy
#check Variance.Scalar.finite_radius
#print axioms Variance.Scalar.finite_radius

-- Variance.Scales
#check Variance.Scales.target
#print axioms Variance.Scales.target
#check Variance.Scales.radius
#print axioms Variance.Scales.radius
#check Variance.Scales.cutoff
#print axioms Variance.Scales.cutoff
#check Variance.Scales.size
#print axioms Variance.Scales.size
#check Variance.Scales.tolerance
#print axioms Variance.Scales.tolerance
#check Variance.Scales.copies
#print axioms Variance.Scales.copies
#check Variance.Scales.power
#print axioms Variance.Scales.power
#check Variance.Scales.target_ge
#print axioms Variance.Scales.target_ge
#check Variance.Scales.radius_ge
#print axioms Variance.Scales.radius_ge
#check Variance.Scales.cutoff_ge
#print axioms Variance.Scales.cutoff_ge
#check Variance.Scales.size_ge
#print axioms Variance.Scales.size_ge
#check Variance.Scales.radius_length
#print axioms Variance.Scales.radius_length
#check Variance.Scales.cutoff_length
#print axioms Variance.Scales.cutoff_length
#check Variance.Scales.copies_ge
#print axioms Variance.Scales.copies_ge
#check Variance.Scales.copies_pos
#print axioms Variance.Scales.copies_pos
#check Variance.Scales.size_log
#print axioms Variance.Scales.size_log
#check Variance.Scales.tolerance_sq
#print axioms Variance.Scales.tolerance_sq
#check Variance.Scales.room
#print axioms Variance.Scales.room
#check Variance.Scales.tolerance_bounds
#print axioms Variance.Scales.tolerance_bounds
#check Variance.Scales.weighted_tolerance
#print axioms Variance.Scales.weighted_tolerance
#check Variance.Scales.entropy_room
#print axioms Variance.Scales.entropy_room
#check Variance.Scales.strict_normalized
#print axioms Variance.Scales.strict_normalized
#check Variance.Accounting.binary
#print axioms Variance.Accounting.binary
#check Variance.Accounting.single_entropy
#print axioms Variance.Accounting.single_entropy
#check Variance.Accounting.fano_scale
#print axioms Variance.Accounting.fano_scale
#check Variance.Accounting.guessing_scale
#print axioms Variance.Accounting.guessing_scale

-- Variance.Selection
#check Variance.Coding.align_loss
#print axioms Variance.Coding.align_loss
#check Variance.Coding.aligned
#print axioms Variance.Coding.aligned
#check Variance.Coding.finite_code
#print axioms Variance.Coding.finite_code

-- Variance.Sign
#check Variance.Sign.score
#print axioms Variance.Sign.score
#check Variance.Sign.Letter
#print axioms Variance.Sign.Letter
#check Variance.Sign.Letter.int
#print axioms Variance.Sign.Letter.int
#check Variance.Sign.cont_density
#print axioms Variance.Sign.cont_density
#check Variance.Sign.joint_int
#print axioms Variance.Sign.joint_int
#check Variance.Sign.score_int
#print axioms Variance.Sign.score_int
#check Variance.Sign.score_reflect
#print axioms Variance.Sign.score_reflect
#check Variance.Sign.score_mass
#print axioms Variance.Sign.score_mass
#check Variance.Sign.point_loss
#print axioms Variance.Sign.point_loss
#check Variance.Sign.loss_integrable
#print axioms Variance.Sign.loss_integrable
#check Variance.Sign.sign_bound
#print axioms Variance.Sign.sign_bound
#check Variance.Sign.approximate_mass
#print axioms Variance.Sign.approximate_mass
#check Variance.Sign.transfer
#print axioms Variance.Sign.transfer
#check Variance.Sign.upper
#print axioms Variance.Sign.upper
#check Variance.Sign.lower
#print axioms Variance.Sign.lower

-- Variance.Signs
#check Variance.Signs.sign
#print axioms Variance.Signs.sign
#check Variance.Signs.norm_sign
#print axioms Variance.Signs.norm_sign
#check Variance.Signs.real_sign
#print axioms Variance.Signs.real_sign
#check Variance.Signs.square_sign
#print axioms Variance.Signs.square_sign
#check Variance.Signs.flip
#print axioms Variance.Signs.flip
#check Variance.Signs.sign_flip
#print axioms Variance.Signs.sign_flip
#check Variance.Signs.sign_keep
#print axioms Variance.Signs.sign_keep
#check Variance.Signs.centered
#print axioms Variance.Signs.centered
#check Variance.Signs.centered_eq
#print axioms Variance.Signs.centered_eq
#check Variance.Signs.norm_centered
#print axioms Variance.Signs.norm_centered
#check Variance.Signs.skew
#print axioms Variance.Signs.skew
#check Variance.Signs.vanish
#print axioms Variance.Signs.vanish
#check Variance.Signs.point
#print axioms Variance.Signs.point
#check Variance.Signs.cross
#print axioms Variance.Signs.cross
#check Variance.Signs.square_sum
#print axioms Variance.Signs.square_sum
#check Variance.Signs.average
#print axioms Variance.Signs.average

-- Variance.SpectralBound
#check Variance.SpectralBound.size_M
#print axioms Variance.SpectralBound.size_M
#check Variance.SpectralBound.normalMean
#print axioms Variance.SpectralBound.normalMean
#check Variance.SpectralBound.normal_slot
#print axioms Variance.SpectralBound.normal_slot
#check Variance.SpectralBound.normal_tone
#print axioms Variance.SpectralBound.normal_tone
#check Variance.SpectralBound.close_mass
#print axioms Variance.SpectralBound.close_mass
#check Variance.SpectralBound.tracks
#print axioms Variance.SpectralBound.tracks
#check Variance.SpectralBound.close_kernel
#print axioms Variance.SpectralBound.close_kernel
#check Variance.SpectralBound.difference_bound
#print axioms Variance.SpectralBound.difference_bound
#check Variance.SpectralBound.compare_field
#print axioms Variance.SpectralBound.compare_field

-- Variance.SpectralExpansion
#check Variance.SpectralExpansion.lift
#print axioms Variance.SpectralExpansion.lift
#check Variance.SpectralExpansion.linear
#print axioms Variance.SpectralExpansion.linear
#check Variance.SpectralExpansion.quadratic
#print axioms Variance.SpectralExpansion.quadratic
#check Variance.SpectralExpansion.unitary_expansion
#print axioms Variance.SpectralExpansion.unitary_expansion

-- Variance.States
#check Variance.States.environment
#print axioms Variance.States.environment
#check Variance.States.env_preserves
#print axioms Variance.States.env_preserves
#check Variance.States.push_pure
#print axioms Variance.States.push_pure
#check Variance.States.push_env
#print axioms Variance.States.push_env
#check Variance.States.push_psd
#print axioms Variance.States.push_psd
#check Variance.States.push_add
#print axioms Variance.States.push_add
#check Variance.States.push_smul
#print axioms Variance.States.push_smul
#check Variance.States.information
#print axioms Variance.States.information
#check Variance.States.entropy_eq
#print axioms Variance.States.entropy_eq
#check Variance.States.information_eq
#print axioms Variance.States.information_eq
#check Variance.States.mixture
#print axioms Variance.States.mixture
#check Variance.States.mixture_positive
#print axioms Variance.States.mixture_positive
#check Variance.States.mixture_trace
#print axioms Variance.States.mixture_trace
#check Variance.States.pure_smul
#print axioms Variance.States.pure_smul
#check Variance.States.same_mass
#print axioms Variance.States.same_mass
#check Variance.States.alphabet
#print axioms Variance.States.alphabet

-- Variance.Symmetry
#check Variance.Symmetry.isolate
#print axioms Variance.Symmetry.isolate
#check Variance.Symmetry.eig_zero
#print axioms Variance.Symmetry.eig_zero
#check Variance.Symmetry.one_value
#print axioms Variance.Symmetry.one_value
#check Variance.Symmetry.product_eigen
#print axioms Variance.Symmetry.product_eigen
#check Variance.Symmetry.polarity
#print axioms Variance.Symmetry.polarity
#check Variance.Symmetry.half
#print axioms Variance.Symmetry.half
#check Variance.Symmetry.half_sum
#print axioms Variance.Symmetry.half_sum
#check Variance.Symmetry.half_pair
#print axioms Variance.Symmetry.half_pair
#check Variance.Symmetry.half_value
#print axioms Variance.Symmetry.half_value
#check Variance.Symmetry.mode
#print axioms Variance.Symmetry.mode
#check Variance.Symmetry.level
#print axioms Variance.Symmetry.level
#check Variance.Symmetry.seed_modes
#print axioms Variance.Symmetry.seed_modes
#check Variance.Symmetry.mode_pair
#print axioms Variance.Symmetry.mode_pair
#check Variance.Symmetry.word_expansion
#print axioms Variance.Symmetry.word_expansion
#check Variance.Symmetry.word_inner
#print axioms Variance.Symmetry.word_inner
#check Variance.Symmetry.complement
#print axioms Variance.Symmetry.complement
#check Variance.Symmetry.complement_level
#print axioms Variance.Symmetry.complement_level
#check Variance.Symmetry.equal_weight
#print axioms Variance.Symmetry.equal_weight
#check Variance.Symmetry.invariant
#print axioms Variance.Symmetry.invariant
#check Variance.Symmetry.in_plane
#print axioms Variance.Symmetry.in_plane

-- Variance.Tensor
#check Variance.Tensor.pack
#print axioms Variance.Tensor.pack
#check Variance.Tensor.vec
#print axioms Variance.Tensor.vec
#check Variance.Tensor.power
#print axioms Variance.Tensor.power
#check Variance.Tensor.seed
#print axioms Variance.Tensor.seed
#check Variance.Tensor.family
#print axioms Variance.Tensor.family
#check Variance.Tensor.pack_star
#print axioms Variance.Tensor.pack_star
#check Variance.Tensor.pack_mul
#print axioms Variance.Tensor.pack_mul
#check Variance.Tensor.pack_vec
#print axioms Variance.Tensor.pack_vec
#check Variance.Tensor.pack_sum
#print axioms Variance.Tensor.pack_sum
#check Variance.Tensor.pack_smul
#print axioms Variance.Tensor.pack_smul
#check Variance.Tensor.vec_pair
#print axioms Variance.Tensor.vec_pair
#check Variance.Tensor.vec_seed
#print axioms Variance.Tensor.vec_seed
#check Variance.Tensor.seed_one
#print axioms Variance.Tensor.seed_one
#check Variance.Tensor.family_pull
#print axioms Variance.Tensor.family_pull
#check Variance.Tensor.pack_ite
#print axioms Variance.Tensor.pack_ite
#check Variance.Tensor.power_one
#print axioms Variance.Tensor.power_one
#check Variance.Tensor.trace_preserving
#print axioms Variance.Tensor.trace_preserving
#check Variance.Tensor.resolution
#print axioms Variance.Tensor.resolution
#check Variance.Tensor.expect_power
#print axioms Variance.Tensor.expect_power
#check Variance.Tensor.power_mul
#print axioms Variance.Tensor.power_mul
#check Variance.Tensor.spectrumSum
#print axioms Variance.Tensor.spectrumSum
#check Variance.Tensor.tone_sum
#print axioms Variance.Tensor.tone_sum
#check Variance.Tensor.multiplier_pack
#print axioms Variance.Tensor.multiplier_pack
#check Variance.Tensor.physical_power
#print axioms Variance.Tensor.physical_power

-- Variance.Transfer
#check Variance.Transfer.parameters
#print axioms Variance.Transfer.parameters
#check Variance.Transfer.conditional_gap
#print axioms Variance.Transfer.conditional_gap

-- Variance.Transmission
#check Variance.Transmission.rate_of_state
#print axioms Variance.Transmission.rate_of_state
#check Variance.Transmission.of_failure
#print axioms Variance.Transmission.of_failure
#check Variance.Transmission.criterion
#print axioms Variance.Transmission.criterion
#check Variance.Transmission.rate_of_margin
#print axioms Variance.Transmission.rate_of_margin
#check Variance.Transmission.one_block
#print axioms Variance.Transmission.one_block
#check Variance.Transmission.capacity_iff
#print axioms Variance.Transmission.capacity_iff
#check Variance.Transmission.information_iff
#print axioms Variance.Transmission.information_iff

-- Variance.Typical
#check Variance.Typical.mass
#print axioms Variance.Typical.mass
#check Variance.Typical.law
#print axioms Variance.Typical.law
#check Variance.Typical.total
#print axioms Variance.Typical.total
#check Variance.Typical.mass_nonneg
#print axioms Variance.Typical.mass_nonneg
#check Variance.Typical.mean_one
#print axioms Variance.Typical.mean_one
#check Variance.Typical.zero_cross
#print axioms Variance.Typical.zero_cross
#check Variance.Typical.second_moment
#print axioms Variance.Typical.second_moment
#check Variance.Typical.entropy
#print axioms Variance.Typical.entropy
#check Variance.Typical.deviation
#print axioms Variance.Typical.deviation
#check Variance.Typical.variance
#print axioms Variance.Typical.variance
#check Variance.Typical.centered
#print axioms Variance.Typical.centered
#check Variance.Typical.nonnegative
#print axioms Variance.Typical.nonnegative
#check Variance.Typical.log_mass
#print axioms Variance.Typical.log_mass
#check Variance.Typical.deviation_sum
#print axioms Variance.Typical.deviation_sum
#check Variance.Typical.low
#print axioms Variance.Typical.low
#check Variance.Typical.high
#print axioms Variance.Typical.high
#check Variance.Typical.tail_bound
#print axioms Variance.Typical.tail_bound
#check Variance.Typical.heavy_count
#print axioms Variance.Typical.heavy_count

-- Variance.WindowBound
#check Variance.Regularity.amplitude_bound
#print axioms Variance.Regularity.amplitude_bound
#check Variance.Regularity.window_derivative
#print axioms Variance.Regularity.window_derivative
#check Variance.Regularity.window_nonneg
#print axioms Variance.Regularity.window_nonneg
#check Variance.Regularity.window_max
#print axioms Variance.Regularity.window_max
#check Variance.Regularity.window_lip
#print axioms Variance.Regularity.window_lip
#check Variance.Regularity.regular_window
#print axioms Variance.Regularity.regular_window

-- Variance.Windows
#check Variance.Windows.Resolution
#print axioms Variance.Windows.Resolution
#check Variance.Windows.pieces
#print axioms Variance.Windows.pieces
#check Variance.Windows.two_resolutions
#print axioms Variance.Windows.two_resolutions
#check Variance.Windows.modulate
#print axioms Variance.Windows.modulate
#check Variance.Windows.mod_norm
#print axioms Variance.Windows.mod_norm
#check Variance.Windows.mod_continuous
#print axioms Variance.Windows.mod_continuous
#check Variance.Windows.mod_sq
#print axioms Variance.Windows.mod_sq
#check Variance.Windows.equal_frequency
#print axioms Variance.Windows.equal_frequency
#check Variance.Windows.modulated_complete
#print axioms Variance.Windows.modulated_complete
#check Variance.Windows.proj
#print axioms Variance.Windows.proj
#check Variance.Windows.resolution
#print axioms Variance.Windows.resolution
#check Variance.Windows.multiplier
#print axioms Variance.Windows.multiplier
#check Variance.Windows.expansion
#print axioms Variance.Windows.expansion
#check Variance.Windows.Resolution.adjoint
#print axioms Variance.Windows.Resolution.adjoint
#check Variance.Windows.Resolution.product
#print axioms Variance.Windows.Resolution.product
#check Variance.Windows.Resolution.star
#print axioms Variance.Windows.Resolution.star
#check Variance.Windows.Resolution.mul
#print axioms Variance.Windows.Resolution.mul
#check Variance.Windows.Resolution.one
#print axioms Variance.Windows.Resolution.one
#check Variance.Windows.Resolution.unity
#print axioms Variance.Windows.Resolution.unity
#check Variance.Windows.pieces_sum
#print axioms Variance.Windows.pieces_sum

-- Variance.Words
#check Variance.Words.ramp
#print axioms Variance.Words.ramp
#check Variance.Words.positive
#print axioms Variance.Words.positive
#check Variance.Words.negative
#print axioms Variance.Words.negative
#check Variance.Words.both
#print axioms Variance.Words.both
#check Variance.Words.plus
#print axioms Variance.Words.plus
#check Variance.Words.minus
#print axioms Variance.Words.minus
#check Variance.Words.joint
#print axioms Variance.Words.joint
#check Variance.Words.ramp_cont
#print axioms Variance.Words.ramp_cont
#check Variance.Words.ramp_low
#print axioms Variance.Words.ramp_low
#check Variance.Words.ramp_high
#print axioms Variance.Words.ramp_high
#check Variance.Words.ramp_range
#print axioms Variance.Words.ramp_range
#check Variance.Words.pos_cont
#print axioms Variance.Words.pos_cont
#check Variance.Words.pos_range
#print axioms Variance.Words.pos_range
#check Variance.Words.pos_left
#print axioms Variance.Words.pos_left
#check Variance.Words.pos_right
#print axioms Variance.Words.pos_right
#check Variance.Words.pos_plateau
#print axioms Variance.Words.pos_plateau
#check Variance.Words.disjoint
#print axioms Variance.Words.disjoint
#check Variance.Words.both_abs
#print axioms Variance.Words.both_abs
#check Variance.Words.profile
#print axioms Variance.Words.profile
#check Variance.Words.letter
#print axioms Variance.Words.letter
#check Variance.Words.weight_lower
#print axioms Variance.Words.weight_lower
#check Variance.Words.plus_minus
#print axioms Variance.Words.plus_minus
#check Variance.Words.reflected
#print axioms Variance.Words.reflected
#check Variance.Words.zero_product
#print axioms Variance.Words.zero_product
#check Variance.Words.reflected_weight
#print axioms Variance.Words.reflected_weight
#check Variance.Words.mass
#print axioms Variance.Words.mass
#check Variance.Words.bounds
#print axioms Variance.Words.bounds
#check Variance.Words.plus_score
#print axioms Variance.Words.plus_score
#check Variance.Words.minus_score
#print axioms Variance.Words.minus_score
#check Variance.Words.conforms
#print axioms Variance.Words.conforms
#check Variance.Words.diag_estimate
#print axioms Variance.Words.diag_estimate
#check Variance.Words.correct
#print axioms Variance.Words.correct
#check Variance.Words.restrict_radius
#print axioms Variance.Words.restrict_radius
#check Variance.Words.ideal
#print axioms Variance.Words.ideal

-- GaussianActivation.Adjacent
#check GaussianActivation.Excitation.aa
#print axioms GaussianActivation.Excitation.aa
#check GaussianActivation.Excitation.bb
#print axioms GaussianActivation.Excitation.bb
#check GaussianActivation.Excitation.cc
#print axioms GaussianActivation.Excitation.cc
#check GaussianActivation.Excitation.center
#print axioms GaussianActivation.Excitation.center
#check GaussianActivation.Excitation.io
#print axioms GaussianActivation.Excitation.io
#check GaussianActivation.Excitation.eq_ct
#print axioms GaussianActivation.Excitation.eq_ct
#check GaussianActivation.Excitation.diagonal
#print axioms GaussianActivation.Excitation.diagonal
#check GaussianActivation.Excitation.lower
#print axioms GaussianActivation.Excitation.lower
#check GaussianActivation.Excitation.upper
#print axioms GaussianActivation.Excitation.upper

-- GaussianActivation.AllStrengths
#check GaussianActivation.Boson.Hκ
#print axioms GaussianActivation.Boson.Hκ
#check GaussianActivation.Boson.helper_transpose
#print axioms GaussianActivation.Boson.helper_transpose
#check GaussianActivation.Boson.helper_zero_all
#print axioms GaussianActivation.Boson.helper_zero_all
#check GaussianActivation.Boson.ppt_zero_rates
#print axioms GaussianActivation.Boson.ppt_zero_rates
#check GaussianActivation.Boson.ppt_private_zero
#print axioms GaussianActivation.Boson.ppt_private_zero
#check GaussianActivation.Boson.product_zero
#print axioms GaussianActivation.Boson.product_zero
#check GaussianActivation.Boson.physical_alphabet
#print axioms GaussianActivation.Boson.physical_alphabet
#check GaussianActivation.Boson.universal_all_kappa
#print axioms GaussianActivation.Boson.universal_all_kappa
#check GaussianActivation.Boson.universal_quantum
#print axioms GaussianActivation.Boson.universal_quantum
#check GaussianActivation.Boson.universal_private
#print axioms GaussianActivation.Boson.universal_private

-- GaussianActivation.Apparatus
#check GaussianActivation.Strength.envList
#print axioms GaussianActivation.Strength.envList
#check GaussianActivation.Strength.packetList
#print axioms GaussianActivation.Strength.packetList
#check GaussianActivation.Strength.jointGram
#print axioms GaussianActivation.Strength.jointGram
#check GaussianActivation.Strength.Setup
#print axioms GaussianActivation.Strength.Setup
#check GaussianActivation.Strength.Setup.make
#print axioms GaussianActivation.Strength.Setup.make
#check GaussianActivation.Strength.Setup.states
#print axioms GaussianActivation.Strength.Setup.states
#check GaussianActivation.Strength.Setup.tags
#print axioms GaussianActivation.Strength.Setup.tags
#check GaussianActivation.Strength.Setup.V
#print axioms GaussianActivation.Strength.Setup.V
#check GaussianActivation.Strength.Setup.U
#print axioms GaussianActivation.Strength.Setup.U
#check GaussianActivation.Strength.Setup.state_gram
#print axioms GaussianActivation.Strength.Setup.state_gram
#check GaussianActivation.Strength.Setup.tag_gram
#print axioms GaussianActivation.Strength.Setup.tag_gram
#check GaussianActivation.Strength.Setup.U_eq
#print axioms GaussianActivation.Strength.Setup.U_eq
#check GaussianActivation.Strength.Setup.V_eq
#print axioms GaussianActivation.Strength.Setup.V_eq
#check GaussianActivation.Strength.Setup.cut
#print axioms GaussianActivation.Strength.Setup.cut
#check GaussianActivation.Strength.Setup.cut_gram
#print axioms GaussianActivation.Strength.Setup.cut_gram
#check GaussianActivation.Strength.Setup.trial
#print axioms GaussianActivation.Strength.Setup.trial
#check GaussianActivation.Strength.Setup.probe
#print axioms GaussianActivation.Strength.Setup.probe
#check GaussianActivation.Strength.Setup.image
#print axioms GaussianActivation.Strength.Setup.image
#check GaussianActivation.Strength.Setup.image_ip
#print axioms GaussianActivation.Strength.Setup.image_ip
#check GaussianActivation.Strength.Setup.probe_ip
#print axioms GaussianActivation.Strength.Setup.probe_ip
#check GaussianActivation.Strength.Setup.action
#print axioms GaussianActivation.Strength.Setup.action
#check GaussianActivation.Strength.Setup.physical_ip
#print axioms GaussianActivation.Strength.Setup.physical_ip

-- GaussianActivation.Applications
#check GaussianActivation.Phase.correlation
#print axioms GaussianActivation.Phase.correlation
#check GaussianActivation.Phase.correlation_apply
#print axioms GaussianActivation.Phase.correlation_apply
#check GaussianActivation.Phase.split_bound
#print axioms GaussianActivation.Phase.split_bound
#check GaussianActivation.Phase.broadcast
#print axioms GaussianActivation.Phase.broadcast
#check GaussianActivation.Phase.extension
#print axioms GaussianActivation.Phase.extension
#check GaussianActivation.Phase.zero
#print axioms GaussianActivation.Phase.zero
#check GaussianActivation.Phase.zero_ent
#print axioms GaussianActivation.Phase.zero_ent
#check GaussianActivation.Phase.valid
#print axioms GaussianActivation.Phase.valid
#check GaussianActivation.Phase.product_iff
#print axioms GaussianActivation.Phase.product_iff
#check GaussianActivation.Phase.past_upper
#print axioms GaussianActivation.Phase.past_upper
#check GaussianActivation.Superactivation
#print axioms GaussianActivation.Superactivation
#check GaussianActivation.strip
#print axioms GaussianActivation.strip
#check GaussianActivation.amplifier
#print axioms GaussianActivation.amplifier
#check GaussianActivation.additive
#print axioms GaussianActivation.additive
#check GaussianActivation.one_one
#print axioms GaussianActivation.one_one
#check GaussianActivation.two_two
#print axioms GaussianActivation.two_two

-- GaussianActivation.Assembly
#check GaussianActivation.Strength.Collection.bounds
#print axioms GaussianActivation.Strength.Collection.bounds
#check GaussianActivation.Strength.comparisons
#print axioms GaussianActivation.Strength.comparisons

-- GaussianActivation.Broadcast
#check GaussianActivation.Phase.minimum_noise
#print axioms GaussianActivation.Phase.minimum_noise
#check GaussianActivation.Phase.physical
#print axioms GaussianActivation.Phase.physical
#check GaussianActivation.Phase.link
#print axioms GaussianActivation.Phase.link
#check GaussianActivation.Phase.link_value
#print axioms GaussianActivation.Phase.link_value
#check GaussianActivation.Phase.weighted_vacuum
#print axioms GaussianActivation.Phase.weighted_vacuum
#check GaussianActivation.Phase.all_split
#print axioms GaussianActivation.Phase.all_split
#check GaussianActivation.Phase.two_outputs
#print axioms GaussianActivation.Phase.two_outputs

-- GaussianActivation.Budget
#check GaussianActivation.Boson.Ceiling
#print axioms GaussianActivation.Boson.Ceiling
#check GaussianActivation.Boson.ceiling_allowance
#print axioms GaussianActivation.Boson.ceiling_allowance
#check GaussianActivation.Boson.tensor_left
#print axioms GaussianActivation.Boson.tensor_left
#check GaussianActivation.Boson.tensor_right
#print axioms GaussianActivation.Boson.tensor_right
#check GaussianActivation.Boson.Ceiling.prod
#print axioms GaussianActivation.Boson.Ceiling.prod
#check GaussianActivation.Boson.prep_energy
#print axioms GaussianActivation.Boson.prep_energy
#check GaussianActivation.Boson.encode
#print axioms GaussianActivation.Boson.encode
#check GaussianActivation.Boson.encode_normal
#print axioms GaussianActivation.Boson.encode_normal
#check GaussianActivation.Boson.encode_energy
#print axioms GaussianActivation.Boson.encode_energy
#check GaussianActivation.Boson.encode_zero
#print axioms GaussianActivation.Boson.encode_zero
#check GaussianActivation.Boson.Ceiling.encode
#print axioms GaussianActivation.Boson.Ceiling.encode
#check GaussianActivation.Boson.Ceiling.diagonal
#print axioms GaussianActivation.Boson.Ceiling.diagonal
#check GaussianActivation.Boson.encode_budget
#print axioms GaussianActivation.Boson.encode_budget

-- GaussianActivation.ChannelSimulation
#check GaussianActivation.Private.align
#print axioms GaussianActivation.Private.align
#check GaussianActivation.Private.rearrange
#print axioms GaussianActivation.Private.rearrange
#check GaussianActivation.Private.simulator
#print axioms GaussianActivation.Private.simulator
#check GaussianActivation.Private.simulator_tp
#print axioms GaussianActivation.Private.simulator_tp
#check GaussianActivation.Private.simulator_gram
#print axioms GaussianActivation.Private.simulator_gram
#check GaussianActivation.Private.receiver_nonempty
#print axioms GaussianActivation.Private.receiver_nonempty
#check GaussianActivation.Private.channel_simulation
#print axioms GaussianActivation.Private.channel_simulation
#check GaussianActivation.Circuit.compatible
#print axioms GaussianActivation.Circuit.compatible
#check GaussianActivation.Gaussian.complement_simulates_transpose
#print axioms GaussianActivation.Gaussian.complement_simulates_transpose

-- GaussianActivation.Characteristics
#check GaussianActivation.Boson.skew
#print axioms GaussianActivation.Boson.skew
#check GaussianActivation.Boson.modes
#print axioms GaussianActivation.Boson.modes
#check GaussianActivation.Boson.skew_im
#print axioms GaussianActivation.Boson.skew_im
#check GaussianActivation.Boson.form_ct
#print axioms GaussianActivation.Boson.form_ct
#check GaussianActivation.Boson.make
#print axioms GaussianActivation.Boson.make
#check GaussianActivation.Boson.factor_identity
#print axioms GaussianActivation.Boson.factor_identity
#check GaussianActivation.Boson.make_valid
#print axioms GaussianActivation.Boson.make_valid
#check GaussianActivation.Boson.channel
#print axioms GaussianActivation.Boson.channel
#check GaussianActivation.Boson.action
#print axioms GaussianActivation.Boson.action
#check GaussianActivation.Boson.phase_eq
#print axioms GaussianActivation.Boson.phase_eq
#check GaussianActivation.Boson.valid
#print axioms GaussianActivation.Boson.valid
#check GaussianActivation.Boson.signedPair
#print axioms GaussianActivation.Boson.signedPair
#check GaussianActivation.Boson.paired
#print axioms GaussianActivation.Boson.paired
#check GaussianActivation.Boson.skew_block
#print axioms GaussianActivation.Boson.skew_block
#check GaussianActivation.Boson.skew_rev
#print axioms GaussianActivation.Boson.skew_rev
#check GaussianActivation.Boson.pair_left
#print axioms GaussianActivation.Boson.pair_left
#check GaussianActivation.Boson.pair_right
#print axioms GaussianActivation.Boson.pair_right
#check GaussianActivation.Boson.paired_phase
#print axioms GaussianActivation.Boson.paired_phase
#check GaussianActivation.Boson.coupled
#print axioms GaussianActivation.Boson.coupled
#check GaussianActivation.Boson.transpose_twin
#print axioms GaussianActivation.Boson.transpose_twin

-- GaussianActivation.CodeTransfer
#check GaussianActivation.Boson.Gate.entanglement
#print axioms GaussianActivation.Boson.Gate.entanglement
#check GaussianActivation.Boson.Implements.quantum
#print axioms GaussianActivation.Boson.Implements.quantum
#check GaussianActivation.Boson.testInput
#print axioms GaussianActivation.Boson.testInput
#check GaussianActivation.Boson.restrict_split
#print axioms GaussianActivation.Boson.restrict_split
#check GaussianActivation.Boson.observe_encoder
#print axioms GaussianActivation.Boson.observe_encoder
#check GaussianActivation.Boson.lift_secret
#print axioms GaussianActivation.Boson.lift_secret
#check GaussianActivation.Boson.measureK
#print axioms GaussianActivation.Boson.measureK
#check GaussianActivation.Boson.measure_diagonal
#print axioms GaussianActivation.Boson.measure_diagonal
#check GaussianActivation.Boson.measure_realize
#print axioms GaussianActivation.Boson.measure_realize
#check GaussianActivation.Boson.Gate.secret
#print axioms GaussianActivation.Boson.Gate.secret
#check GaussianActivation.Boson.Implements.private_positive
#print axioms GaussianActivation.Boson.Implements.private_positive

-- GaussianActivation.CoherentInput
#check GaussianActivation.Boson.moment
#print axioms GaussianActivation.Boson.moment
#check GaussianActivation.Boson.coherentIn
#print axioms GaussianActivation.Boson.coherentIn
#check GaussianActivation.Boson.coherentIn_zero
#print axioms GaussianActivation.Boson.coherentIn_zero
#check GaussianActivation.Boson.coherentIn_line
#print axioms GaussianActivation.Boson.coherentIn_line
#check GaussianActivation.Boson.coherentIn_ctrl
#print axioms GaussianActivation.Boson.coherentIn_ctrl
#check GaussianActivation.Boson.coherentIn_normal
#print axioms GaussianActivation.Boson.coherentIn_normal
#check GaussianActivation.Boson.axis_pair
#print axioms GaussianActivation.Boson.axis_pair
#check GaussianActivation.Boson.coherentIn_energy
#print axioms GaussianActivation.Boson.coherentIn_energy
#check GaussianActivation.Boson.vacuum
#print axioms GaussianActivation.Boson.vacuum

-- GaussianActivation.Collection
#check GaussianActivation.Strength.alphabet
#print axioms GaussianActivation.Strength.alphabet
#check GaussianActivation.Strength.implements
#print axioms GaussianActivation.Strength.implements
#check GaussianActivation.Strength.Collection
#print axioms GaussianActivation.Strength.Collection
#check GaussianActivation.Strength.collect
#print axioms GaussianActivation.Strength.collect

-- GaussianActivation.Combination
#check GaussianActivation.amplitude
#print axioms GaussianActivation.amplitude
#check GaussianActivation.square
#print axioms GaussianActivation.square
#check GaussianActivation.weights
#print axioms GaussianActivation.weights
#check GaussianActivation.Bank.obs
#print axioms GaussianActivation.Bank.obs
#check GaussianActivation.Bank.terms
#print axioms GaussianActivation.Bank.terms
#check GaussianActivation.Bank.expansion
#print axioms GaussianActivation.Bank.expansion
#check GaussianActivation.Bank.reverse_expansion
#print axioms GaussianActivation.Bank.reverse_expansion
#check GaussianActivation.Bank.vanishing
#print axioms GaussianActivation.Bank.vanishing
#check GaussianActivation.Bank.leading_ip
#print axioms GaussianActivation.Bank.leading_ip
#check GaussianActivation.Bank.leading_sq
#print axioms GaussianActivation.Bank.leading_sq
#check GaussianActivation.Bank.scaled_estimate
#print axioms GaussianActivation.Bank.scaled_estimate
#check GaussianActivation.Comparison
#print axioms GaussianActivation.Comparison
#check GaussianActivation.comparisons
#print axioms GaussianActivation.comparisons

-- GaussianActivation.Complement
#check GaussianActivation.Boson.Twin.minimal_simulator
#print axioms GaussianActivation.Boson.Twin.minimal_simulator

-- GaussianActivation.Compression
#check GaussianActivation.Fixed.transpose_exponent
#print axioms GaussianActivation.Fixed.transpose_exponent
#check GaussianActivation.Fixed.transpose_kernel
#print axioms GaussianActivation.Fixed.transpose_kernel
#check GaussianActivation.Fixed.envList
#print axioms GaussianActivation.Fixed.envList
#check GaussianActivation.Fixed.Labels
#print axioms GaussianActivation.Fixed.Labels
#check GaussianActivation.Fixed.packetList
#print axioms GaussianActivation.Fixed.packetList
#check GaussianActivation.Fixed.jointGram
#print axioms GaussianActivation.Fixed.jointGram
#check GaussianActivation.Fixed.Setup
#print axioms GaussianActivation.Fixed.Setup
#check GaussianActivation.Fixed.Setup.make
#print axioms GaussianActivation.Fixed.Setup.make
#check GaussianActivation.Fixed.Setup.states
#print axioms GaussianActivation.Fixed.Setup.states
#check GaussianActivation.Fixed.Setup.tags
#print axioms GaussianActivation.Fixed.Setup.tags
#check GaussianActivation.Fixed.Setup.V
#print axioms GaussianActivation.Fixed.Setup.V
#check GaussianActivation.Fixed.Setup.U
#print axioms GaussianActivation.Fixed.Setup.U
#check GaussianActivation.Fixed.Setup.state_gram
#print axioms GaussianActivation.Fixed.Setup.state_gram
#check GaussianActivation.Fixed.Setup.tag_gram
#print axioms GaussianActivation.Fixed.Setup.tag_gram
#check GaussianActivation.Fixed.Setup.U_eq
#print axioms GaussianActivation.Fixed.Setup.U_eq
#check GaussianActivation.Fixed.Setup.V_eq
#print axioms GaussianActivation.Fixed.Setup.V_eq
#check GaussianActivation.Fixed.Setup.cut
#print axioms GaussianActivation.Fixed.Setup.cut
#check GaussianActivation.Fixed.Setup.cut_gram
#print axioms GaussianActivation.Fixed.Setup.cut_gram
#check GaussianActivation.Fixed.Setup.trial
#print axioms GaussianActivation.Fixed.Setup.trial
#check GaussianActivation.Fixed.Setup.probe
#print axioms GaussianActivation.Fixed.Setup.probe
#check GaussianActivation.Fixed.Setup.image
#print axioms GaussianActivation.Fixed.Setup.image
#check GaussianActivation.Fixed.Setup.image_ip
#print axioms GaussianActivation.Fixed.Setup.image_ip
#check GaussianActivation.Fixed.Setup.probe_ip
#print axioms GaussianActivation.Fixed.Setup.probe_ip
#check GaussianActivation.Fixed.Setup.action
#print axioms GaussianActivation.Fixed.Setup.action
#check GaussianActivation.Fixed.Setup.ppt
#print axioms GaussianActivation.Fixed.Setup.ppt
#check GaussianActivation.Fixed.alphabet
#print axioms GaussianActivation.Fixed.alphabet
#check GaussianActivation.Fixed.all_ppt
#print axioms GaussianActivation.Fixed.all_ppt
#check GaussianActivation.Fixed.zero
#print axioms GaussianActivation.Fixed.zero

-- GaussianActivation.CompressionForm
#check GaussianActivation.Short.Alternating
#print axioms GaussianActivation.Short.Alternating
#check GaussianActivation.Short.Simple
#print axioms GaussianActivation.Short.Simple
#check GaussianActivation.Short.alternating_diag
#print axioms GaussianActivation.Short.alternating_diag
#check GaussianActivation.Short.simple_factor
#print axioms GaussianActivation.Short.simple_factor
#check GaussianActivation.Short.double
#print axioms GaussianActivation.Short.double
#check GaussianActivation.Short.rot
#print axioms GaussianActivation.Short.rot
#check GaussianActivation.Short.double_val
#print axioms GaussianActivation.Short.double_val
#check GaussianActivation.Short.double_diag
#print axioms GaussianActivation.Short.double_diag
#check GaussianActivation.Short.double_sym
#print axioms GaussianActivation.Short.double_sym
#check GaussianActivation.Short.double_rot
#print axioms GaussianActivation.Short.double_rot
#check GaussianActivation.Short.double_cross
#print axioms GaussianActivation.Short.double_cross
#check GaussianActivation.Short.nullPair
#print axioms GaussianActivation.Short.nullPair
#check GaussianActivation.Short.rot_mem
#print axioms GaussianActivation.Short.rot_mem
#check GaussianActivation.Short.invariant
#print axioms GaussianActivation.Short.invariant
#check GaussianActivation.Short.Both
#print axioms GaussianActivation.Short.Both
#check GaussianActivation.Short.realified
#print axioms GaussianActivation.Short.realified
#check GaussianActivation.Short.shift
#print axioms GaussianActivation.Short.shift
#check GaussianActivation.Short.compress
#print axioms GaussianActivation.Short.compress

-- GaussianActivation.Contractions
#check GaussianActivation.Strength.gap
#print axioms GaussianActivation.Strength.gap
#check GaussianActivation.Strength.coeff_sq
#print axioms GaussianActivation.Strength.coeff_sq
#check GaussianActivation.Strength.coeff_gap
#print axioms GaussianActivation.Strength.coeff_gap
#check GaussianActivation.Strength.exponents
#print axioms GaussianActivation.Strength.exponents
#check GaussianActivation.Strength.integral_value
#print axioms GaussianActivation.Strength.integral_value
#check GaussianActivation.Strength.pick
#print axioms GaussianActivation.Strength.pick
#check GaussianActivation.Strength.pick_value
#print axioms GaussianActivation.Strength.pick_value

-- GaussianActivation.Covariances
#check GaussianActivation.Strength.cross_scale
#print axioms GaussianActivation.Strength.cross_scale
#check GaussianActivation.Strength.environmentRotation
#print axioms GaussianActivation.Strength.environmentRotation
#check GaussianActivation.Strength.orthogonal_rotation
#print axioms GaussianActivation.Strength.orthogonal_rotation
#check GaussianActivation.Strength.localB
#print axioms GaussianActivation.Strength.localB
#check GaussianActivation.Strength.localE
#print axioms GaussianActivation.Strength.localE
#check GaussianActivation.Strength.local_positions
#print axioms GaussianActivation.Strength.local_positions
#check GaussianActivation.Strength.covariance_B
#print axioms GaussianActivation.Strength.covariance_B
#check GaussianActivation.Strength.covariance_E
#print axioms GaussianActivation.Strength.covariance_E
#check GaussianActivation.Strength.cross_vector
#print axioms GaussianActivation.Strength.cross_vector
#check GaussianActivation.Strength.covariance_BE
#print axioms GaussianActivation.Strength.covariance_BE
#check GaussianActivation.Strength.displacement
#print axioms GaussianActivation.Strength.displacement

-- GaussianActivation.Density
#check GaussianActivation.Fock.vanish
#print axioms GaussianActivation.Fock.vanish
#check GaussianActivation.Fock.Total
#print axioms GaussianActivation.Fock.Total
#check GaussianActivation.Fock.tensor
#print axioms GaussianActivation.Fock.tensor
#check GaussianActivation.Fock.Total.prod
#print axioms GaussianActivation.Fock.Total.prod
#check GaussianActivation.Fock.atom
#print axioms GaussianActivation.Fock.atom
#check GaussianActivation.Fock.pair
#print axioms GaussianActivation.Fock.pair
#check GaussianActivation.Fock.Index
#print axioms GaussianActivation.Fock.Index
#check GaussianActivation.Fock.probe
#print axioms GaussianActivation.Fock.probe
#check GaussianActivation.Fock.total_atom
#print axioms GaussianActivation.Fock.total_atom
#check GaussianActivation.Fock.total_probe
#print axioms GaussianActivation.Fock.total_probe
#check GaussianActivation.Fock.prod_sum
#print axioms GaussianActivation.Fock.prod_sum
#check GaussianActivation.Fock.exponential_sum
#print axioms GaussianActivation.Fock.exponential_sum
#check GaussianActivation.Fock.atom_sum
#print axioms GaussianActivation.Fock.atom_sum
#check GaussianActivation.Fock.pair_sum
#print axioms GaussianActivation.Fock.pair_sum
#check GaussianActivation.Fock.pair_coherent
#print axioms GaussianActivation.Fock.pair_coherent
#check GaussianActivation.Fock.probe_gram
#print axioms GaussianActivation.Fock.probe_gram
#check GaussianActivation.Fock.bell
#print axioms GaussianActivation.Fock.bell
#check GaussianActivation.Fock.on_diagonal
#print axioms GaussianActivation.Fock.on_diagonal
#check GaussianActivation.Fock.bell_unit
#print axioms GaussianActivation.Fock.bell_unit
#check GaussianActivation.Fock.bell_hit
#print axioms GaussianActivation.Fock.bell_hit
#check GaussianActivation.Fock.Space
#print axioms GaussianActivation.Fock.Space
#check GaussianActivation.Fock.vector
#print axioms GaussianActivation.Fock.vector
#check GaussianActivation.Fock.ip_sum
#print axioms GaussianActivation.Fock.ip_sum
#check GaussianActivation.Fock.ket
#print axioms GaussianActivation.Fock.ket
#check GaussianActivation.Fock.state
#print axioms GaussianActivation.Fock.state
#check GaussianActivation.Fock.ket_inner
#print axioms GaussianActivation.Fock.ket_inner
#check GaussianActivation.Fock.state_inner
#print axioms GaussianActivation.Fock.state_inner
#check GaussianActivation.Fock.state_norm
#print axioms GaussianActivation.Fock.state_norm
#check GaussianActivation.Fock.dense
#print axioms GaussianActivation.Fock.dense
#check GaussianActivation.Fock.finite_span
#print axioms GaussianActivation.Fock.finite_span
#check GaussianActivation.Fock.square_norm
#print axioms GaussianActivation.Fock.square_norm
#check GaussianActivation.Fock.approximation
#print axioms GaussianActivation.Fock.approximation

-- GaussianActivation.Dilation
#check GaussianActivation.Strength.mass
#print axioms GaussianActivation.Strength.mass
#check GaussianActivation.Strength.gainScale
#print axioms GaussianActivation.Strength.gainScale
#check GaussianActivation.Strength.envScale
#print axioms GaussianActivation.Strength.envScale
#check GaussianActivation.Strength.mass_sq
#print axioms GaussianActivation.Strength.mass_sq
#check GaussianActivation.Strength.mass_pos
#print axioms GaussianActivation.Strength.mass_pos
#check GaussianActivation.Strength.env_sq
#print axioms GaussianActivation.Strength.env_sq
#check GaussianActivation.Strength.env_pos
#print axioms GaussianActivation.Strength.env_pos
#check GaussianActivation.Strength.gainScale_sq
#print axioms GaussianActivation.Strength.gainScale_sq
#check GaussianActivation.Strength.gainScale_pos
#print axioms GaussianActivation.Strength.gainScale_pos
#check GaussianActivation.Strength.gain
#print axioms GaussianActivation.Strength.gain
#check GaussianActivation.Strength.reservoir
#print axioms GaussianActivation.Strength.reservoir
#check GaussianActivation.Strength.environment
#print axioms GaussianActivation.Strength.environment
#check GaussianActivation.Strength.H
#print axioms GaussianActivation.Strength.H
#check GaussianActivation.Strength.H_gain
#print axioms GaussianActivation.Strength.H_gain
#check GaussianActivation.Strength.reservoir_re
#print axioms GaussianActivation.Strength.reservoir_re
#check GaussianActivation.Strength.noise
#print axioms GaussianActivation.Strength.noise
#check GaussianActivation.Strength.reservoir_im
#print axioms GaussianActivation.Strength.reservoir_im
#check GaussianActivation.Strength.receiver_ccr
#print axioms GaussianActivation.Strength.receiver_ccr
#check GaussianActivation.Strength.environment_ccr
#print axioms GaussianActivation.Strength.environment_ccr
#check GaussianActivation.Strength.cross_ccr
#print axioms GaussianActivation.Strength.cross_ccr
#check GaussianActivation.Strength.cp
#print axioms GaussianActivation.Strength.cp
#check GaussianActivation.Strength.ppt
#print axioms GaussianActivation.Strength.ppt

-- GaussianActivation.Discard
#check GaussianActivation.Strength.some_entry
#print axioms GaussianActivation.Strength.some_entry
#check GaussianActivation.Strength.pick_zero
#print axioms GaussianActivation.Strength.pick_zero
#check GaussianActivation.Strength.flagged_eq
#print axioms GaussianActivation.Strength.flagged_eq

-- GaussianActivation.Environment
#check GaussianActivation.Private.dominated
#print axioms GaussianActivation.Private.dominated
#check GaussianActivation.Private.stack
#print axioms GaussianActivation.Private.stack
#check GaussianActivation.Private.stack_gram
#print axioms GaussianActivation.Private.stack_gram
#check GaussianActivation.Private.ofMap
#print axioms GaussianActivation.Private.ofMap
#check GaussianActivation.Private.map_choi
#print axioms GaussianActivation.Private.map_choi
#check GaussianActivation.Private.Kraus.choi_pos
#print axioms GaussianActivation.Private.Kraus.choi_pos
#check GaussianActivation.Private.forget
#print axioms GaussianActivation.Private.forget
#check GaussianActivation.Private.forget_choi
#print axioms GaussianActivation.Private.forget_choi
#check GaussianActivation.Private.pull_eq
#print axioms GaussianActivation.Private.pull_eq
#check GaussianActivation.Private.complement
#print axioms GaussianActivation.Private.complement
#check GaussianActivation.Private.complement_action
#print axioms GaussianActivation.Private.complement_action
#check GaussianActivation.Private.side_iff
#print axioms GaussianActivation.Private.side_iff
#check GaussianActivation.Private.simulate_on_environment
#print axioms GaussianActivation.Private.simulate_on_environment

-- GaussianActivation.Estimates
#check GaussianActivation.Excitation.slots
#print axioms GaussianActivation.Excitation.slots
#check GaussianActivation.Excitation.room
#print axioms GaussianActivation.Excitation.room
#check GaussianActivation.Excitation.slots_ge
#print axioms GaussianActivation.Excitation.slots_ge
#check GaussianActivation.Excitation.slots_pos
#print axioms GaussianActivation.Excitation.slots_pos
#check GaussianActivation.Excitation.room_ge
#print axioms GaussianActivation.Excitation.room_ge
#check GaussianActivation.Excitation.room_sqrt
#print axioms GaussianActivation.Excitation.room_sqrt
#check GaussianActivation.Excitation.range_estimate
#print axioms GaussianActivation.Excitation.range_estimate
#check GaussianActivation.Excitation.Bounds
#print axioms GaussianActivation.Excitation.Bounds
#check GaussianActivation.Excitation.Outcome
#print axioms GaussianActivation.Excitation.Outcome
#check GaussianActivation.Excitation.Packet.rest_bound
#print axioms GaussianActivation.Excitation.Packet.rest_bound
#check GaussianActivation.Excitation.Packet.penalty_bound
#print axioms GaussianActivation.Excitation.Packet.penalty_bound
#check GaussianActivation.Excitation.Packet.overlap_bound
#print axioms GaussianActivation.Excitation.Packet.overlap_bound
#check GaussianActivation.Excitation.Packet.errors_bound
#print axioms GaussianActivation.Excitation.Packet.errors_bound
#check GaussianActivation.Excitation.Packet.result
#print axioms GaussianActivation.Excitation.Packet.result

-- GaussianActivation.ExactShift
#check GaussianActivation.Strength.Setup.series
#print axioms GaussianActivation.Strength.Setup.series
#check GaussianActivation.Strength.Setup.series_zero
#print axioms GaussianActivation.Strength.Setup.series_zero
#check GaussianActivation.Strength.Setup.series_norm
#print axioms GaussianActivation.Strength.Setup.series_norm
#check GaussianActivation.Strength.Setup.observe
#print axioms GaussianActivation.Strength.Setup.observe

-- GaussianActivation.Examples
#check GaussianActivation.Boson.Superactivates
#print axioms GaussianActivation.Boson.Superactivates
#check GaussianActivation.Boson.Superactivates.ssy
#print axioms GaussianActivation.Boson.Superactivates.ssy
#check GaussianActivation.Boson.phase_zero
#print axioms GaussianActivation.Boson.phase_zero
#check GaussianActivation.Boson.phase_product
#print axioms GaussianActivation.Boson.phase_product
#check GaussianActivation.Boson.superactivation_strip
#print axioms GaussianActivation.Boson.superactivation_strip
#check GaussianActivation.Boson.ssy_strip
#print axioms GaussianActivation.Boson.ssy_strip
#check GaussianActivation.Boson.above_strip
#print axioms GaussianActivation.Boson.above_strip
#check GaussianActivation.Boson.ssy_above_strip
#print axioms GaussianActivation.Boson.ssy_above_strip
#check GaussianActivation.Boson.loss
#print axioms GaussianActivation.Boson.loss
#check GaussianActivation.Boson.pure_loss
#print axioms GaussianActivation.Boson.pure_loss
#check GaussianActivation.Boson.ssy_pure_loss
#print axioms GaussianActivation.Boson.ssy_pure_loss
#check GaussianActivation.Boson.pure_loss_positive
#print axioms GaussianActivation.Boson.pure_loss_positive
#check GaussianActivation.Boson.zero_loss_parameter
#print axioms GaussianActivation.Boson.zero_loss_parameter
#check GaussianActivation.Boson.additive
#print axioms GaussianActivation.Boson.additive
#check GaussianActivation.Boson.amplifier
#print axioms GaussianActivation.Boson.amplifier
#check GaussianActivation.Boson.one_one
#print axioms GaussianActivation.Boson.one_one
#check GaussianActivation.Boson.two_two
#print axioms GaussianActivation.Boson.two_two
#check GaussianActivation.Boson.ssy_additive
#print axioms GaussianActivation.Boson.ssy_additive
#check GaussianActivation.Boson.ssy_amplifier
#print axioms GaussianActivation.Boson.ssy_amplifier
#check GaussianActivation.Boson.ssy_examples
#print axioms GaussianActivation.Boson.ssy_examples
#check GaussianActivation.Boson.additive_sigma
#print axioms GaussianActivation.Boson.additive_sigma
#check GaussianActivation.Boson.sigma_lower
#print axioms GaussianActivation.Boson.sigma_lower
#check GaussianActivation.Boson.sigma_upper
#print axioms GaussianActivation.Boson.sigma_upper
#check GaussianActivation.Boson.ssy_sigma
#print axioms GaussianActivation.Boson.ssy_sigma
#check GaussianActivation.Boson.ssy_upper
#print axioms GaussianActivation.Boson.ssy_upper

-- GaussianActivation.Excitations
#check GaussianActivation.Excitation.bb_bound
#print axioms GaussianActivation.Excitation.bb_bound
#check GaussianActivation.Excitation.limit_err
#print axioms GaussianActivation.Excitation.limit_err
#check GaussianActivation.Excitation.limit_adj
#print axioms GaussianActivation.Excitation.limit_adj
#check GaussianActivation.Excitation.loss
#print axioms GaussianActivation.Excitation.loss
#check GaussianActivation.Excitation.loss_pos
#print axioms GaussianActivation.Excitation.loss_pos
#check GaussianActivation.Excitation.err_margin
#print axioms GaussianActivation.Excitation.err_margin
#check GaussianActivation.Excitation.rev_margin
#print axioms GaussianActivation.Excitation.rev_margin
#check GaussianActivation.Excitation.eventual_level
#print axioms GaussianActivation.Excitation.eventual_level
#check GaussianActivation.Excitation.Ladder
#print axioms GaussianActivation.Excitation.Ladder
#check GaussianActivation.Excitation.grouped
#print axioms GaussianActivation.Excitation.grouped
#check GaussianActivation.Excitation.many
#print axioms GaussianActivation.Excitation.many
#check GaussianActivation.Excitation.Ladder.scale_bound
#print axioms GaussianActivation.Excitation.Ladder.scale_bound
#check GaussianActivation.Excitation.Ladder.forward
#print axioms GaussianActivation.Excitation.Ladder.forward
#check GaussianActivation.Excitation.Ladder.reverse
#print axioms GaussianActivation.Excitation.Ladder.reverse
#check GaussianActivation.Excitation.Ladder.overlap
#print axioms GaussianActivation.Excitation.Ladder.overlap

-- GaussianActivation.Expansion
#check GaussianActivation.norm_rc
#print axioms GaussianActivation.norm_rc
#check GaussianActivation.norm_growth
#print axioms GaussianActivation.norm_growth
#check GaussianActivation.Transition.Grouped
#print axioms GaussianActivation.Transition.Grouped
#check GaussianActivation.Transition.source
#print axioms GaussianActivation.Transition.source
#check GaussianActivation.Transition.goal
#print axioms GaussianActivation.Transition.goal
#check GaussianActivation.Transition.goal_unit
#print axioms GaussianActivation.Transition.goal_unit
#check GaussianActivation.Transition.source_norm
#print axioms GaussianActivation.Transition.source_norm
#check GaussianActivation.Word.term
#print axioms GaussianActivation.Word.term
#check GaussianActivation.Word.operator
#print axioms GaussianActivation.Word.operator
#check GaussianActivation.Word.gain_cancel
#print axioms GaussianActivation.Word.gain_cancel
#check GaussianActivation.Word.expansion
#print axioms GaussianActivation.Word.expansion
#check GaussianActivation.Word.reverse_expansion
#print axioms GaussianActivation.Word.reverse_expansion
#check GaussianActivation.Word.vanishing
#print axioms GaussianActivation.Word.vanishing
#check GaussianActivation.Word.estimate
#print axioms GaussianActivation.Word.estimate

-- GaussianActivation.Exponents
#check GaussianActivation.Strength.move
#print axioms GaussianActivation.Strength.move
#check GaussianActivation.Strength.angle
#print axioms GaussianActivation.Strength.angle
#check GaussianActivation.Strength.lambda
#print axioms GaussianActivation.Strength.lambda
#check GaussianActivation.Strength.geometry
#print axioms GaussianActivation.Strength.geometry
#check GaussianActivation.Strength.bankCost
#print axioms GaussianActivation.Strength.bankCost
#check GaussianActivation.Strength.cost
#print axioms GaussianActivation.Strength.cost
#check GaussianActivation.Strength.rise
#print axioms GaussianActivation.Strength.rise
#check GaussianActivation.Strength.miss
#print axioms GaussianActivation.Strength.miss
#check GaussianActivation.Strength.table
#print axioms GaussianActivation.Strength.table
#check GaussianActivation.Strength.table_identity
#print axioms GaussianActivation.Strength.table_identity
#check GaussianActivation.Strength.table_continuous
#print axioms GaussianActivation.Strength.table_continuous
#check GaussianActivation.Strength.table_near
#print axioms GaussianActivation.Strength.table_near
#check GaussianActivation.Strength.common_width
#print axioms GaussianActivation.Strength.common_width

-- GaussianActivation.Filters
#check GaussianActivation.Word
#print axioms GaussianActivation.Word
#check GaussianActivation.pair_right_scale
#print axioms GaussianActivation.pair_right_scale
#check GaussianActivation.Fixed.amp_scale
#print axioms GaussianActivation.Fixed.amp_scale
#check GaussianActivation.Fixed.env_scale
#print axioms GaussianActivation.Fixed.env_scale
#check GaussianActivation.Fixed.env_inverse
#print axioms GaussianActivation.Fixed.env_inverse
#check GaussianActivation.Fixed.env_adjust
#print axioms GaussianActivation.Fixed.env_adjust
#check GaussianActivation.Fixed.scalar_action
#print axioms GaussianActivation.Fixed.scalar_action
#check GaussianActivation.Fixed.Setup.ket
#print axioms GaussianActivation.Fixed.Setup.ket
#check GaussianActivation.Fixed.Setup.ket_unit
#print axioms GaussianActivation.Fixed.Setup.ket_unit
#check GaussianActivation.Fixed.Setup.probe_unit
#print axioms GaussianActivation.Fixed.Setup.probe_unit
#check GaussianActivation.Fixed.Setup.image_unit
#print axioms GaussianActivation.Fixed.Setup.image_unit
#check GaussianActivation.Fixed.Setup.image_eq
#print axioms GaussianActivation.Fixed.Setup.image_eq
#check GaussianActivation.Fixed.Setup.test
#print axioms GaussianActivation.Fixed.Setup.test
#check GaussianActivation.Fixed.Setup.test_star
#print axioms GaussianActivation.Fixed.Setup.test_star
#check GaussianActivation.Fixed.Setup.test_ev
#print axioms GaussianActivation.Fixed.Setup.test_ev
#check GaussianActivation.Fixed.Setup.test_norm
#print axioms GaussianActivation.Fixed.Setup.test_norm
#check GaussianActivation.Fixed.Setup.leading_ip
#print axioms GaussianActivation.Fixed.Setup.leading_ip
#check GaussianActivation.Fixed.Setup.word
#print axioms GaussianActivation.Fixed.Setup.word
#check GaussianActivation.Offset
#print axioms GaussianActivation.Offset
#check GaussianActivation.hit
#print axioms GaussianActivation.hit
#check GaussianActivation.near
#print axioms GaussianActivation.near
#check GaussianActivation.kernel
#print axioms GaussianActivation.kernel
#check GaussianActivation.exponent
#print axioms GaussianActivation.exponent
#check GaussianActivation.Bank
#print axioms GaussianActivation.Bank
#check GaussianActivation.translate_coherent
#print axioms GaussianActivation.translate_coherent
#check GaussianActivation.hit_translate
#print axioms GaussianActivation.hit_translate
#check GaussianActivation.hit_zero
#print axioms GaussianActivation.hit_zero
#check GaussianActivation.near_zero
#print axioms GaussianActivation.near_zero
#check GaussianActivation.bank
#print axioms GaussianActivation.bank

-- GaussianActivation.Finite
#check GaussianActivation.Ket
#print axioms GaussianActivation.Ket
#check GaussianActivation.Mat
#print axioms GaussianActivation.Mat
#check GaussianActivation.ip_eq
#print axioms GaussianActivation.ip_eq
#check GaussianActivation.pairKet
#print axioms GaussianActivation.pairKet
#check GaussianActivation.pair_inner
#print axioms GaussianActivation.pair_inner
#check GaussianActivation.ip_square
#print axioms GaussianActivation.ip_square
#check GaussianActivation.pair_norm
#print axioms GaussianActivation.pair_norm
#check GaussianActivation.norm_sq_ip
#print axioms GaussianActivation.norm_sq_ip
#check GaussianActivation.pair_unit
#print axioms GaussianActivation.pair_unit
#check GaussianActivation.ip_one
#print axioms GaussianActivation.ip_one
#check GaussianActivation.ip_norm
#print axioms GaussianActivation.ip_norm
#check GaussianActivation.ip_flip
#print axioms GaussianActivation.ip_flip
#check GaussianActivation.kron_sum
#print axioms GaussianActivation.kron_sum
#check GaussianActivation.Device
#print axioms GaussianActivation.Device
#check GaussianActivation.Device.In
#print axioms GaussianActivation.Device.In
#check GaussianActivation.Device.Out
#print axioms GaussianActivation.Device.Out
#check GaussianActivation.Device.Obs
#print axioms GaussianActivation.Device.Obs
#check GaussianActivation.Device.prod
#print axioms GaussianActivation.Device.prod
#check GaussianActivation.Device.power
#print axioms GaussianActivation.Device.power
#check GaussianActivation.Device.ev
#print axioms GaussianActivation.Device.ev
#check GaussianActivation.Device.ev_apply
#print axioms GaussianActivation.Device.ev_apply
#check GaussianActivation.Device.ev_inner
#print axioms GaussianActivation.Device.ev_inner
#check GaussianActivation.Device.ev_pull
#print axioms GaussianActivation.Device.ev_pull
#check GaussianActivation.Device.ev_id
#print axioms GaussianActivation.Device.ev_id
#check GaussianActivation.Device.ev_unit
#print axioms GaussianActivation.Device.ev_unit
#check GaussianActivation.Device.ev_adjoint
#print axioms GaussianActivation.Device.ev_adjoint
#check GaussianActivation.Device.ev_star
#print axioms GaussianActivation.Device.ev_star
#check GaussianActivation.Device.ev_add
#print axioms GaussianActivation.Device.ev_add
#check GaussianActivation.Device.ev_sub
#print axioms GaussianActivation.Device.ev_sub
#check GaussianActivation.Device.ev_smul
#print axioms GaussianActivation.Device.ev_smul
#check GaussianActivation.Device.ev_sum
#print axioms GaussianActivation.Device.ev_sum
#check GaussianActivation.Device.ev_vadd
#print axioms GaussianActivation.Device.ev_vadd
#check GaussianActivation.Device.ev_vsub
#print axioms GaussianActivation.Device.ev_vsub
#check GaussianActivation.Device.ev_vsmul
#print axioms GaussianActivation.Device.ev_vsmul
#check GaussianActivation.Device.mix
#print axioms GaussianActivation.Device.mix
#check GaussianActivation.Device.separate
#print axioms GaussianActivation.Device.separate
#check GaussianActivation.Device.mix_inner
#print axioms GaussianActivation.Device.mix_inner
#check GaussianActivation.Device.mix_norm
#print axioms GaussianActivation.Device.mix_norm
#check GaussianActivation.Device.mix_add
#print axioms GaussianActivation.Device.mix_add
#check GaussianActivation.Device.mix_sub
#print axioms GaussianActivation.Device.mix_sub
#check GaussianActivation.Device.mix_sub'
#print axioms GaussianActivation.Device.mix_sub'
#check GaussianActivation.Device.mix_smul
#print axioms GaussianActivation.Device.mix_smul
#check GaussianActivation.Device.mix_smul'
#print axioms GaussianActivation.Device.mix_smul'
#check GaussianActivation.Device.kron_vec
#print axioms GaussianActivation.Device.kron_vec
#check GaussianActivation.Device.ev_prod
#print axioms GaussianActivation.Device.ev_prod
#check GaussianActivation.Device.ev_prod_id
#print axioms GaussianActivation.Device.ev_prod_id
#check GaussianActivation.Device.first
#print axioms GaussianActivation.Device.first
#check GaussianActivation.Device.family_one
#print axioms GaussianActivation.Device.family_one
#check GaussianActivation.Device.pull_one_copy
#print axioms GaussianActivation.Device.pull_one_copy
#check GaussianActivation.Device.deficit_one_copy
#print axioms GaussianActivation.Device.deficit_one_copy
#check GaussianActivation.Device.one_copy
#print axioms GaussianActivation.Device.one_copy
#check GaussianActivation.Device.Strict
#print axioms GaussianActivation.Device.Strict
#check GaussianActivation.Device.strict_failure
#print axioms GaussianActivation.Device.strict_failure
#check GaussianActivation.Device.strict_capacity
#print axioms GaussianActivation.Device.strict_capacity
#check GaussianActivation.orth_norm
#print axioms GaussianActivation.orth_norm
#check GaussianActivation.perp_ip
#print axioms GaussianActivation.perp_ip
#check GaussianActivation.perp_bound
#print axioms GaussianActivation.perp_bound
#check GaussianActivation.normalize_vec
#print axioms GaussianActivation.normalize_vec
#check GaussianActivation.Transition
#print axioms GaussianActivation.Transition
#check GaussianActivation.Transition.Good
#print axioms GaussianActivation.Transition.Good
#check GaussianActivation.Transition.from_center
#print axioms GaussianActivation.Transition.from_center
#check GaussianActivation.Transition.amplify
#print axioms GaussianActivation.Transition.amplify
#check GaussianActivation.Transition.prod
#print axioms GaussianActivation.Transition.prod
#check GaussianActivation.Transition.prod_good
#print axioms GaussianActivation.Transition.prod_good
#check GaussianActivation.Transition.halfRoot
#print axioms GaussianActivation.Transition.halfRoot
#check GaussianActivation.Transition.half_sq
#print axioms GaussianActivation.Transition.half_sq
#check GaussianActivation.Transition.half_real
#print axioms GaussianActivation.Transition.half_real
#check GaussianActivation.Transition.plus
#print axioms GaussianActivation.Transition.plus
#check GaussianActivation.Transition.plus_unit
#print axioms GaussianActivation.Transition.plus_unit
#check GaussianActivation.Transition.dblT
#print axioms GaussianActivation.Transition.dblT
#check GaussianActivation.Transition.dblW
#print axioms GaussianActivation.Transition.dblW
#check GaussianActivation.Transition.dblT_star
#print axioms GaussianActivation.Transition.dblT_star
#check GaussianActivation.Transition.dblW_id
#print axioms GaussianActivation.Transition.dblW_id
#check GaussianActivation.Transition.dblT_base
#print axioms GaussianActivation.Transition.dblT_base
#check GaussianActivation.Transition.splitExcitation
#print axioms GaussianActivation.Transition.splitExcitation
#check GaussianActivation.Transition.dblT_excited
#print axioms GaussianActivation.Transition.dblT_excited
#check GaussianActivation.Transition.excitation_ip
#print axioms GaussianActivation.Transition.excitation_ip
#check GaussianActivation.Transition.double
#print axioms GaussianActivation.Transition.double
#check GaussianActivation.Transition.rev_center
#print axioms GaussianActivation.Transition.rev_center
#check GaussianActivation.Transition.double_forward
#print axioms GaussianActivation.Transition.double_forward
#check GaussianActivation.Transition.double_reverse
#print axioms GaussianActivation.Transition.double_reverse
#check GaussianActivation.Transition.double_good
#print axioms GaussianActivation.Transition.double_good
#check GaussianActivation.Transition.split_bound
#print axioms GaussianActivation.Transition.split_bound
#check GaussianActivation.Transition.err
#print axioms GaussianActivation.Transition.err
#check GaussianActivation.Transition.rev
#print axioms GaussianActivation.Transition.rev
#check GaussianActivation.Transition.double_err
#print axioms GaussianActivation.Transition.double_err
#check GaussianActivation.Transition.double_rev
#print axioms GaussianActivation.Transition.double_rev
#check GaussianActivation.Alphabet
#print axioms GaussianActivation.Alphabet
#check GaussianActivation.Circuit
#print axioms GaussianActivation.Circuit
#check GaussianActivation.Uses
#print axioms GaussianActivation.Uses
#check GaussianActivation.Uses.letter
#print axioms GaussianActivation.Uses.letter
#check GaussianActivation.Uses.prod
#print axioms GaussianActivation.Uses.prod
#check GaussianActivation.parallel
#print axioms GaussianActivation.parallel
#check GaussianActivation.Uses.left
#print axioms GaussianActivation.Uses.left
#check GaussianActivation.Uses.right
#print axioms GaussianActivation.Uses.right
#check GaussianActivation.Code
#print axioms GaussianActivation.Code
#check GaussianActivation.Achieves
#print axioms GaussianActivation.Achieves
#check GaussianActivation.Positive
#print axioms GaussianActivation.Positive
#check GaussianActivation.Unrestricted
#print axioms GaussianActivation.Unrestricted
#check GaussianActivation.Positive.unrestricted
#print axioms GaussianActivation.Positive.unrestricted
#check GaussianActivation.scale_sends
#print axioms GaussianActivation.scale_sends
#check GaussianActivation.dilate
#print axioms GaussianActivation.dilate
#check GaussianActivation.strict_positive
#print axioms GaussianActivation.strict_positive
#check GaussianActivation.no_transmission
#print axioms GaussianActivation.no_transmission
#check GaussianActivation.Attains
#print axioms GaussianActivation.Attains
#check GaussianActivation.lower_ratio
#print axioms GaussianActivation.lower_ratio
#check GaussianActivation.initial_ratio
#print axioms GaussianActivation.initial_ratio
#check GaussianActivation.seed_transition
#print axioms GaussianActivation.seed_transition
#check GaussianActivation.copy_transition
#print axioms GaussianActivation.copy_transition
#check GaussianActivation.grow_groups
#print axioms GaussianActivation.grow_groups
#check GaussianActivation.grouped
#print axioms GaussianActivation.grouped

-- GaussianActivation.Flag
#check GaussianActivation.Device.contract
#print axioms GaussianActivation.Device.contract
#check GaussianActivation.Device.dyad_ev
#print axioms GaussianActivation.Device.dyad_ev
#check GaussianActivation.Device.contract_ip
#print axioms GaussianActivation.Device.contract_ip
#check GaussianActivation.Flag
#print axioms GaussianActivation.Flag
#check GaussianActivation.Flag.K
#print axioms GaussianActivation.Flag.K
#check GaussianActivation.Flag.tp_K
#print axioms GaussianActivation.Flag.tp_K
#check GaussianActivation.Flag.device
#print axioms GaussianActivation.Flag.device
#check GaussianActivation.Flag.keep
#print axioms GaussianActivation.Flag.keep
#check GaussianActivation.Flag.success
#print axioms GaussianActivation.Flag.success
#check GaussianActivation.Flag.keep_ip
#print axioms GaussianActivation.Flag.keep_ip
#check GaussianActivation.Flag.success_ip
#print axioms GaussianActivation.Flag.success_ip
#check GaussianActivation.Flag.discard_zero
#print axioms GaussianActivation.Flag.discard_zero
#check GaussianActivation.Flag.success_value
#print axioms GaussianActivation.Flag.success_value
#check GaussianActivation.Flag.project_ip
#print axioms GaussianActivation.Flag.project_ip
#check GaussianActivation.Flag.contraction
#print axioms GaussianActivation.Flag.contraction
#check GaussianActivation.pt
#print axioms GaussianActivation.pt
#check GaussianActivation.pt_left
#print axioms GaussianActivation.pt_left
#check GaussianActivation.pt_right
#print axioms GaussianActivation.pt_right
#check GaussianActivation.pt_from_bases
#print axioms GaussianActivation.pt_from_bases
#check GaussianActivation.pt_option
#print axioms GaussianActivation.pt_option
#check GaussianActivation.Flag.Slices
#print axioms GaussianActivation.Flag.Slices
#check GaussianActivation.Flag.ppt_of_success
#print axioms GaussianActivation.Flag.ppt_of_success
#check GaussianActivation.Flag.contracted_pt
#print axioms GaussianActivation.Flag.contracted_pt

-- GaussianActivation.FlagExtension
#check GaussianActivation.Flag.trace_choi
#print axioms GaussianActivation.Flag.trace_choi
#check GaussianActivation.Flag.extend_choi
#print axioms GaussianActivation.Flag.extend_choi
#check GaussianActivation.Flag.retained
#print axioms GaussianActivation.Flag.retained
#check GaussianActivation.Flag.retained_ip
#print axioms GaussianActivation.Flag.retained_ip
#check GaussianActivation.Flag.separated
#print axioms GaussianActivation.Flag.separated
#check GaussianActivation.Flag.combination
#print axioms GaussianActivation.Flag.combination
#check GaussianActivation.Flag.retained_eq
#print axioms GaussianActivation.Flag.retained_eq
#check GaussianActivation.Fixed.Setup.dilation
#print axioms GaussianActivation.Fixed.Setup.dilation
#check GaussianActivation.Fixed.Setup.reflection
#print axioms GaussianActivation.Fixed.Setup.reflection
#check GaussianActivation.Fixed.Setup.exchange_label
#print axioms GaussianActivation.Fixed.Setup.exchange_label
#check GaussianActivation.Fixed.Setup.physical_ip
#print axioms GaussianActivation.Fixed.Setup.physical_ip
#check GaussianActivation.Fixed.Setup.direct_probe
#print axioms GaussianActivation.Fixed.Setup.direct_probe
#check GaussianActivation.Fixed.Setup.reflected_probe
#print axioms GaussianActivation.Fixed.Setup.reflected_probe
#check GaussianActivation.Fixed.Setup.direct_basis
#print axioms GaussianActivation.Fixed.Setup.direct_basis
#check GaussianActivation.Fixed.Setup.reflected_basis
#print axioms GaussianActivation.Fixed.Setup.reflected_basis
#check GaussianActivation.Fixed.Setup.extend
#print axioms GaussianActivation.Fixed.Setup.extend

-- GaussianActivation.Forms
#check GaussianActivation.psd_rank
#print axioms GaussianActivation.psd_rank
#check GaussianActivation.psd_weight
#print axioms GaussianActivation.psd_weight
#check GaussianActivation.psd_prod
#print axioms GaussianActivation.psd_prod
#check GaussianActivation.psd_pow
#print axioms GaussianActivation.psd_pow
#check GaussianActivation.exp_sum
#print axioms GaussianActivation.exp_sum
#check GaussianActivation.psd_exp
#print axioms GaussianActivation.psd_exp
#check GaussianActivation.Form
#print axioms GaussianActivation.Form
#check GaussianActivation.Form.instCoeFunForallForallComplex
#print axioms GaussianActivation.Form.instCoeFunForallForallComplex
#check GaussianActivation.Form.add_right
#print axioms GaussianActivation.Form.add_right
#check GaussianActivation.Form.smul_right
#print axioms GaussianActivation.Form.smul_right
#check GaussianActivation.Form.zero_left
#print axioms GaussianActivation.Form.zero_left
#check GaussianActivation.Form.zero_right
#print axioms GaussianActivation.Form.zero_right
#check GaussianActivation.Form.neg_left
#print axioms GaussianActivation.Form.neg_left
#check GaussianActivation.Form.neg_right
#print axioms GaussianActivation.Form.neg_right
#check GaussianActivation.Form.sub
#print axioms GaussianActivation.Form.sub
#check GaussianActivation.Form.sub_right
#print axioms GaussianActivation.Form.sub_right
#check GaussianActivation.Form.re_comm
#print axioms GaussianActivation.Form.re_comm
#check GaussianActivation.Form.im_swap
#print axioms GaussianActivation.Form.im_swap
#check GaussianActivation.Form.im_self
#print axioms GaussianActivation.Form.im_self
#check GaussianActivation.Form.real_self
#print axioms GaussianActivation.Form.real_self
#check GaussianActivation.Form.formLin
#print axioms GaussianActivation.Form.formLin
#check GaussianActivation.Form.sum_right
#print axioms GaussianActivation.Form.sum_right
#check GaussianActivation.Form.sum_left
#print axioms GaussianActivation.Form.sum_left
#check GaussianActivation.Form.Positive
#print axioms GaussianActivation.Form.Positive
#check GaussianActivation.Form.Positive.diag
#print axioms GaussianActivation.Form.Positive.diag
#check GaussianActivation.Form.quad
#print axioms GaussianActivation.Form.quad
#check GaussianActivation.Form.Positive.gram
#print axioms GaussianActivation.Form.Positive.gram
#check GaussianActivation.Form.vacuum
#print axioms GaussianActivation.Form.vacuum
#check GaussianActivation.Form.vacuum_positive
#print axioms GaussianActivation.Form.vacuum_positive
#check GaussianActivation.Form.pull
#print axioms GaussianActivation.Form.pull
#check GaussianActivation.Form.plus
#print axioms GaussianActivation.Form.plus
#check GaussianActivation.Form.minus
#print axioms GaussianActivation.Form.minus
#check GaussianActivation.Form.flip
#print axioms GaussianActivation.Form.flip
#check GaussianActivation.Form.evenPart
#print axioms GaussianActivation.Form.evenPart
#check GaussianActivation.Form.oddPart
#print axioms GaussianActivation.Form.oddPart
#check GaussianActivation.Form.pull_apply
#print axioms GaussianActivation.Form.pull_apply
#check GaussianActivation.Form.plus_apply
#print axioms GaussianActivation.Form.plus_apply
#check GaussianActivation.Form.minus_apply
#print axioms GaussianActivation.Form.minus_apply
#check GaussianActivation.Form.flip_apply
#print axioms GaussianActivation.Form.flip_apply
#check GaussianActivation.Form.even_apply
#print axioms GaussianActivation.Form.even_apply
#check GaussianActivation.Form.odd_apply
#print axioms GaussianActivation.Form.odd_apply
#check GaussianActivation.Form.Positive.plus
#print axioms GaussianActivation.Form.Positive.plus
#check GaussianActivation.Form.Positive.pull
#print axioms GaussianActivation.Form.Positive.pull
#check GaussianActivation.Form.Positive.flip
#print axioms GaussianActivation.Form.Positive.flip
#check GaussianActivation.Form.delta
#print axioms GaussianActivation.Form.delta
#check GaussianActivation.Form.corr
#print axioms GaussianActivation.Form.corr
#check GaussianActivation.Form.delta_self
#print axioms GaussianActivation.Form.delta_self
#check GaussianActivation.Form.corr_self
#print axioms GaussianActivation.Form.corr_self
#check GaussianActivation.Form.delta_phase
#print axioms GaussianActivation.Form.delta_phase
#check GaussianActivation.Form.delta_shift
#print axioms GaussianActivation.Form.delta_shift
#check GaussianActivation.Form.twist
#print axioms GaussianActivation.Form.twist
#check GaussianActivation.Form.twist_cancel
#print axioms GaussianActivation.Form.twist_cancel
#check GaussianActivation.Form.Positive.corr_gram
#print axioms GaussianActivation.Form.Positive.corr_gram
#check GaussianActivation.coh
#print axioms GaussianActivation.coh
#check GaussianActivation.photons
#print axioms GaussianActivation.photons
#check GaussianActivation.coh_self
#print axioms GaussianActivation.coh_self
#check GaussianActivation.coh_psd
#print axioms GaussianActivation.coh_psd
#check GaussianActivation.ctrl
#print axioms GaussianActivation.ctrl
#check GaussianActivation.ctrl_same
#print axioms GaussianActivation.ctrl_same
#check GaussianActivation.ctrl_swap
#print axioms GaussianActivation.ctrl_swap
#check GaussianActivation.ctrl_shift
#print axioms GaussianActivation.ctrl_shift
#check GaussianActivation.ctrl_psd
#print axioms GaussianActivation.ctrl_psd

-- GaussianActivation.FourActions
#check GaussianActivation.Strength.Face
#print axioms GaussianActivation.Strength.Face
#check GaussianActivation.Strength.select
#print axioms GaussianActivation.Strength.select
#check GaussianActivation.Strength.positionAt
#print axioms GaussianActivation.Strength.positionAt
#check GaussianActivation.Strength.rateAt
#print axioms GaussianActivation.Strength.rateAt
#check GaussianActivation.Strength.factor
#print axioms GaussianActivation.Strength.factor
#check GaussianActivation.Strength.weight
#print axioms GaussianActivation.Strength.weight
#check GaussianActivation.Strength.factor_pos
#print axioms GaussianActivation.Strength.factor_pos
#check GaussianActivation.Strength.factor_le
#print axioms GaussianActivation.Strength.factor_le
#check GaussianActivation.Strength.factor_step
#print axioms GaussianActivation.Strength.factor_step
#check GaussianActivation.Strength.weight_zero
#print axioms GaussianActivation.Strength.weight_zero
#check GaussianActivation.Strength.weight_pos
#print axioms GaussianActivation.Strength.weight_pos
#check GaussianActivation.Strength.raw
#print axioms GaussianActivation.Strength.raw
#check GaussianActivation.Strength.slide
#print axioms GaussianActivation.Strength.slide
#check GaussianActivation.Strength.raw_step
#print axioms GaussianActivation.Strength.raw_step
#check GaussianActivation.Strength.weight_step
#print axioms GaussianActivation.Strength.weight_step
#check GaussianActivation.Strength.Dyad
#print axioms GaussianActivation.Strength.Dyad

-- GaussianActivation.FourierPoint
#check GaussianActivation.Boson.Fourier.gaussian
#print axioms GaussianActivation.Boson.Fourier.gaussian
#check GaussianActivation.Boson.Fourier.line
#print axioms GaussianActivation.Boson.Fourier.line
#check GaussianActivation.Boson.Fourier.integrable
#print axioms GaussianActivation.Boson.Fourier.integrable
#check GaussianActivation.Boson.Fourier.integral
#print axioms GaussianActivation.Boson.Fourier.integral

-- GaussianActivation.Frame
#check GaussianActivation.column
#print axioms GaussianActivation.column
#check GaussianActivation.column_inner
#print axioms GaussianActivation.column_inner
#check GaussianActivation.mv
#print axioms GaussianActivation.mv
#check GaussianActivation.mv_col
#print axioms GaussianActivation.mv_col
#check GaussianActivation.mv_assoc
#print axioms GaussianActivation.mv_assoc
#check GaussianActivation.mv_adjoint
#print axioms GaussianActivation.mv_adjoint
#check GaussianActivation.mv_inner
#print axioms GaussianActivation.mv_inner
#check GaussianActivation.mv_unit
#print axioms GaussianActivation.mv_unit
#check GaussianActivation.mv_smul
#print axioms GaussianActivation.mv_smul
#check GaussianActivation.mv_add
#print axioms GaussianActivation.mv_add
#check GaussianActivation.mv_sum
#print axioms GaussianActivation.mv_sum
#check GaussianActivation.dyad
#print axioms GaussianActivation.dyad
#check GaussianActivation.dyad_star
#print axioms GaussianActivation.dyad_star
#check GaussianActivation.dyad_mv
#print axioms GaussianActivation.dyad_mv
#check GaussianActivation.mv_inner_zero
#print axioms GaussianActivation.mv_inner_zero
#check GaussianActivation.gram_relations
#print axioms GaussianActivation.gram_relations
#check GaussianActivation.allowance
#print axioms GaussianActivation.allowance
#check GaussianActivation.allowance_nonneg
#print axioms GaussianActivation.allowance_nonneg
#check GaussianActivation.allowance_bound
#print axioms GaussianActivation.allowance_bound
#check GaussianActivation.Frame
#print axioms GaussianActivation.Frame
#check GaussianActivation.Frame.Idx
#print axioms GaussianActivation.Frame.Idx
#check GaussianActivation.Frame.vec
#print axioms GaussianActivation.Frame.vec
#check GaussianActivation.Frame.exists_of_positive
#print axioms GaussianActivation.Frame.exists_of_positive
#check GaussianActivation.Frame.inner
#print axioms GaussianActivation.Frame.inner
#check GaussianActivation.Frame.unit
#print axioms GaussianActivation.Frame.unit
#check GaussianActivation.Frame.nonempty
#print axioms GaussianActivation.Frame.nonempty
#check GaussianActivation.Frame.norm_Y
#print axioms GaussianActivation.Frame.norm_Y
#check GaussianActivation.Frame.preserve
#print axioms GaussianActivation.Frame.preserve
#check GaussianActivation.Frame.ext_inner
#print axioms GaussianActivation.Frame.ext_inner
#check GaussianActivation.Frame.cost
#print axioms GaussianActivation.Frame.cost
#check GaussianActivation.Frame.energy_bound
#print axioms GaussianActivation.Frame.energy_bound
#check GaussianActivation.prep
#print axioms GaussianActivation.prep
#check GaussianActivation.prep_apply
#print axioms GaussianActivation.prep_apply
#check GaussianActivation.prep_psd
#print axioms GaussianActivation.prep_psd
#check GaussianActivation.Compatible.prep
#print axioms GaussianActivation.Compatible.prep
#check GaussianActivation.prep_choi
#print axioms GaussianActivation.prep_choi
#check GaussianActivation.stack
#print axioms GaussianActivation.stack
#check GaussianActivation.stack_tp
#print axioms GaussianActivation.stack_tp
#check GaussianActivation.stack_pre
#print axioms GaussianActivation.stack_pre
#check GaussianActivation.stack_inner
#print axioms GaussianActivation.stack_inner
#check GaussianActivation.rowVec
#print axioms GaussianActivation.rowVec
#check GaussianActivation.row_on_column
#print axioms GaussianActivation.row_on_column
#check GaussianActivation.rowPair
#print axioms GaussianActivation.rowPair
#check GaussianActivation.Device.row
#print axioms GaussianActivation.Device.row
#check GaussianActivation.Device.ev_row
#print axioms GaussianActivation.Device.ev_row
#check GaussianActivation.Device.ev_entry
#print axioms GaussianActivation.Device.ev_entry
#check GaussianActivation.Device.slice
#print axioms GaussianActivation.Device.slice
#check GaussianActivation.Device.slice_ev
#print axioms GaussianActivation.Device.slice_ev
#check GaussianActivation.Device.slice_id
#print axioms GaussianActivation.Device.slice_id
#check GaussianActivation.Device.slice_inner
#print axioms GaussianActivation.Device.slice_inner
#check GaussianActivation.Device.slice_mv
#print axioms GaussianActivation.Device.slice_mv
#check GaussianActivation.Readout
#print axioms GaussianActivation.Readout
#check GaussianActivation.Readout.exists_of_kernel
#print axioms GaussianActivation.Readout.exists_of_kernel
#check GaussianActivation.Readout.K
#print axioms GaussianActivation.Readout.K
#check GaussianActivation.Readout.tp
#print axioms GaussianActivation.Readout.tp
#check GaussianActivation.Readout.exact_action
#print axioms GaussianActivation.Readout.exact_action
#check GaussianActivation.Readout.choi_spec
#print axioms GaussianActivation.Readout.choi_spec
#check GaussianActivation.Readout.gram
#print axioms GaussianActivation.Readout.gram
#check GaussianActivation.Readout.device
#print axioms GaussianActivation.Readout.device
#check GaussianActivation.Readout.ppt
#print axioms GaussianActivation.Readout.ppt
#check GaussianActivation.Readout.extend
#print axioms GaussianActivation.Readout.extend

-- GaussianActivation.FullTwin
#check GaussianActivation.Boson.Split
#print axioms GaussianActivation.Boson.Split
#check GaussianActivation.Boson.observe
#print axioms GaussianActivation.Boson.observe
#check GaussianActivation.Boson.observe_normal
#print axioms GaussianActivation.Boson.observe_normal
#check GaussianActivation.Boson.observe_split
#print axioms GaussianActivation.Boson.observe_split
#check GaussianActivation.Boson.Twin.simulate
#print axioms GaussianActivation.Boson.Twin.simulate
#check GaussianActivation.Boson.Secret
#print axioms GaussianActivation.Boson.Secret
#check GaussianActivation.Boson.Correct
#print axioms GaussianActivation.Boson.Correct
#check GaussianActivation.Boson.Twin.privacy_bound
#print axioms GaussianActivation.Boson.Twin.privacy_bound
#check GaussianActivation.Boson.fidelity
#print axioms GaussianActivation.Boson.fidelity
#check GaussianActivation.Boson.fidelity_choi
#print axioms GaussianActivation.Boson.fidelity_choi
#check GaussianActivation.Boson.implies_ppt
#print axioms GaussianActivation.Boson.implies_ppt
#check GaussianActivation.Boson.Twin.fidelity_bound
#print axioms GaussianActivation.Boson.Twin.fidelity_bound

-- GaussianActivation.Gain
#check GaussianActivation.Comparison.norm_fwd
#print axioms GaussianActivation.Comparison.norm_fwd
#check GaussianActivation.Comparison.norm_rev
#print axioms GaussianActivation.Comparison.norm_rev
#check GaussianActivation.Comparison.transition
#print axioms GaussianActivation.Comparison.transition
#check GaussianActivation.Comparison.ceiling
#print axioms GaussianActivation.Comparison.ceiling
#check GaussianActivation.Comparison.gain
#print axioms GaussianActivation.Comparison.gain
#check GaussianActivation.Comparison.terminal
#print axioms GaussianActivation.Comparison.terminal
#check GaussianActivation.overlap_one
#print axioms GaussianActivation.overlap_one
#check GaussianActivation.double_ratio
#print axioms GaussianActivation.double_ratio
#check GaussianActivation.reach_terminal
#print axioms GaussianActivation.reach_terminal
#check GaussianActivation.terminal_weights
#print axioms GaussianActivation.terminal_weights
#check GaussianActivation.terminal_test
#print axioms GaussianActivation.terminal_test

-- GaussianActivation.Gate
#check GaussianActivation.Boson.Decoder.tensor_read
#print axioms GaussianActivation.Boson.Decoder.tensor_read
#check GaussianActivation.Boson.jointInput
#print axioms GaussianActivation.Boson.jointInput
#check GaussianActivation.Boson.product_read
#print axioms GaussianActivation.Boson.product_read
#check GaussianActivation.Boson.Gate
#print axioms GaussianActivation.Boson.Gate
#check GaussianActivation.Boson.Gate.tensor
#print axioms GaussianActivation.Boson.Gate.tensor
#check GaussianActivation.Boson.Decoder.relabel
#print axioms GaussianActivation.Boson.Decoder.relabel
#check GaussianActivation.Boson.Ceiling.submatrix
#print axioms GaussianActivation.Boson.Ceiling.submatrix
#check GaussianActivation.Boson.Gate.reindex
#print axioms GaussianActivation.Boson.Gate.reindex

-- GaussianActivation.Gaussian
#check GaussianActivation.Gaussian
#print axioms GaussianActivation.Gaussian
#check GaussianActivation.Gaussian.V
#print axioms GaussianActivation.Gaussian.V
#check GaussianActivation.Gaussian.C
#print axioms GaussianActivation.Gaussian.C
#check GaussianActivation.Gaussian.G
#print axioms GaussianActivation.Gaussian.G
#check GaussianActivation.Gaussian.Gt
#print axioms GaussianActivation.Gaussian.Gt
#check GaussianActivation.Gaussian.CP
#print axioms GaussianActivation.Gaussian.CP
#check GaussianActivation.Gaussian.PPT
#print axioms GaussianActivation.Gaussian.PPT
#check GaussianActivation.Gaussian.V_apply
#print axioms GaussianActivation.Gaussian.V_apply
#check GaussianActivation.Gaussian.C_re
#print axioms GaussianActivation.Gaussian.C_re
#check GaussianActivation.Gaussian.C_im
#print axioms GaussianActivation.Gaussian.C_im
#check GaussianActivation.Gaussian.C_diag
#print axioms GaussianActivation.Gaussian.C_diag
#check GaussianActivation.Gaussian.cp_iff
#print axioms GaussianActivation.Gaussian.cp_iff
#check GaussianActivation.Gaussian.ppt_iff
#print axioms GaussianActivation.Gaussian.ppt_iff
#check GaussianActivation.Gaussian.trans_noise
#print axioms GaussianActivation.Gaussian.trans_noise
#check GaussianActivation.Gaussian.npt_direction
#print axioms GaussianActivation.Gaussian.npt_direction
#check GaussianActivation.Gaussian.weylMul
#print axioms GaussianActivation.Gaussian.weylMul
#check GaussianActivation.Gaussian.weylVac
#print axioms GaussianActivation.Gaussian.weylVac
#check GaussianActivation.Gaussian.adjointAtom
#print axioms GaussianActivation.Gaussian.adjointAtom
#check GaussianActivation.Gaussian.readAtom
#print axioms GaussianActivation.Gaussian.readAtom
#check GaussianActivation.Gaussian.weyl_kernel
#print axioms GaussianActivation.Gaussian.weyl_kernel
#check GaussianActivation.control
#print axioms GaussianActivation.control
#check GaussianActivation.inputGram
#print axioms GaussianActivation.inputGram
#check GaussianActivation.inputEnergy
#print axioms GaussianActivation.inputEnergy
#check GaussianActivation.ctrl_pos
#print axioms GaussianActivation.ctrl_pos
#check GaussianActivation.ctrl_trace
#print axioms GaussianActivation.ctrl_trace
#check GaussianActivation.Gaussian.ctrl_ppt
#print axioms GaussianActivation.Gaussian.ctrl_ppt
#check GaussianActivation.Gaussian.realization
#print axioms GaussianActivation.Gaussian.realization
#check GaussianActivation.Gaussian.alphabet
#print axioms GaussianActivation.Gaussian.alphabet
#check GaussianActivation.Gaussian.ppt_all
#print axioms GaussianActivation.Gaussian.ppt_all
#check GaussianActivation.Gaussian.zero
#print axioms GaussianActivation.Gaussian.zero

-- GaussianActivation.GaussianKey
#check GaussianActivation.OneWay.PPTState.forward_success
#print axioms GaussianActivation.OneWay.PPTState.forward_success
#check GaussianActivation.OneWay.PPTState.reverse_success
#print axioms GaussianActivation.OneWay.PPTState.reverse_success
#check GaussianActivation.OneWay.PPTState.forward_bound
#print axioms GaussianActivation.OneWay.PPTState.forward_bound
#check GaussianActivation.OneWay.PPTState.reverse_bound
#print axioms GaussianActivation.OneWay.PPTState.reverse_bound
#check GaussianActivation.OneWay.PPTState.forward_eventually_one
#print axioms GaussianActivation.OneWay.PPTState.forward_eventually_one
#check GaussianActivation.OneWay.PPTState.reverse_eventually_one
#print axioms GaussianActivation.OneWay.PPTState.reverse_eventually_one
#check GaussianActivation.OneWay.PPTState.forward_zero
#print axioms GaussianActivation.OneWay.PPTState.forward_zero
#check GaussianActivation.OneWay.PPTState.reverse_zero
#print axioms GaussianActivation.OneWay.PPTState.reverse_zero
#check GaussianActivation.OneWay.PPTState.one_way_zero
#print axioms GaussianActivation.OneWay.PPTState.one_way_zero

-- GaussianActivation.GramExtension
#check GaussianActivation.Boson.PositiveKernel.linear_ip
#print axioms GaussianActivation.Boson.PositiveKernel.linear_ip
#check GaussianActivation.Boson.PositiveKernel.isometry
#print axioms GaussianActivation.Boson.PositiveKernel.isometry
#check GaussianActivation.Boson.PositiveKernel.ray_induction
#print axioms GaussianActivation.Boson.PositiveKernel.ray_induction
#check GaussianActivation.Boson.PositiveKernel.by_rays
#print axioms GaussianActivation.Boson.PositiveKernel.by_rays
#check GaussianActivation.Boson.PositiveKernel.continuous_action
#print axioms GaussianActivation.Boson.PositiveKernel.continuous_action

-- GaussianActivation.GroupedInputs
#check GaussianActivation.Excitation.Layer
#print axioms GaussianActivation.Excitation.Layer
#check GaussianActivation.Excitation.base
#print axioms GaussianActivation.Excitation.base
#check GaussianActivation.Excitation.base_unit
#print axioms GaussianActivation.Excitation.base_unit
#check GaussianActivation.Excitation.seed
#print axioms GaussianActivation.Excitation.seed
#check GaussianActivation.Excitation.added
#print axioms GaussianActivation.Excitation.added
#check GaussianActivation.Excitation.extend
#print axioms GaussianActivation.Excitation.extend
#check GaussianActivation.Excitation.layer
#print axioms GaussianActivation.Excitation.layer
#check GaussianActivation.Excitation.circuit
#print axioms GaussianActivation.Excitation.circuit
#check GaussianActivation.Excitation.uses
#print axioms GaussianActivation.Excitation.uses
#check GaussianActivation.Excitation.adjoint
#print axioms GaussianActivation.Excitation.adjoint
#check GaussianActivation.Excitation.Layer.X
#print axioms GaussianActivation.Excitation.Layer.X
#check GaussianActivation.Excitation.Layer.Y
#print axioms GaussianActivation.Excitation.Layer.Y
#check GaussianActivation.Excitation.Layer.X0
#print axioms GaussianActivation.Excitation.Layer.X0
#check GaussianActivation.Excitation.Layer.Xs
#print axioms GaussianActivation.Excitation.Layer.Xs
#check GaussianActivation.Excitation.Layer.Y0
#print axioms GaussianActivation.Excitation.Layer.Y0
#check GaussianActivation.Excitation.Layer.Ys
#print axioms GaussianActivation.Excitation.Layer.Ys
#check GaussianActivation.Excitation.Layer.seedY
#print axioms GaussianActivation.Excitation.Layer.seedY
#check GaussianActivation.Excitation.count
#print axioms GaussianActivation.Excitation.count
#check GaussianActivation.Excitation.count_zero
#print axioms GaussianActivation.Excitation.count_zero
#check GaussianActivation.Excitation.count_zero_succ
#print axioms GaussianActivation.Excitation.count_zero_succ
#check GaussianActivation.Excitation.count_succ
#print axioms GaussianActivation.Excitation.count_succ
#check GaussianActivation.Excitation.balance
#print axioms GaussianActivation.Excitation.balance
#check GaussianActivation.Excitation.balance_c
#print axioms GaussianActivation.Excitation.balance_c
#check GaussianActivation.Excitation.count_pos
#print axioms GaussianActivation.Excitation.count_pos
#check GaussianActivation.Excitation.orth
#print axioms GaussianActivation.Excitation.orth

-- GaussianActivation.HalfStrength
#check GaussianActivation.Boson.Receiver.Chart.decoder
#print axioms GaussianActivation.Boson.Receiver.Chart.decoder
#check GaussianActivation.Boson.helper_implements
#print axioms GaussianActivation.Boson.helper_implements
#check GaussianActivation.Boson.product_implements
#print axioms GaussianActivation.Boson.product_implements
#check GaussianActivation.Boson.half_strength
#print axioms GaussianActivation.Boson.half_strength

-- GaussianActivation.Improvement
#check GaussianActivation.Strength.boost
#print axioms GaussianActivation.Strength.boost
#check GaussianActivation.Strength.boost_gt
#print axioms GaussianActivation.Strength.boost_gt
#check GaussianActivation.Strength.boost_one
#print axioms GaussianActivation.Strength.boost_one
#check GaussianActivation.Strength.choose_levels
#print axioms GaussianActivation.Strength.choose_levels
#check GaussianActivation.Strength.slack
#print axioms GaussianActivation.Strength.slack
#check GaussianActivation.Strength.improve_ratio
#print axioms GaussianActivation.Strength.improve_ratio
#check GaussianActivation.Strength.iterate
#print axioms GaussianActivation.Strength.iterate

-- GaussianActivation.Intertwining
#check GaussianActivation.Boson.Dilates.gram
#print axioms GaussianActivation.Boson.Dilates.gram
#check GaussianActivation.Boson.Minimal.onto
#print axioms GaussianActivation.Boson.Minimal.onto
#check GaussianActivation.Boson.Minimal.embed
#print axioms GaussianActivation.Boson.Minimal.embed

-- GaussianActivation.JointFlags
#check GaussianActivation.WaveSpace.branchGram
#print axioms GaussianActivation.WaveSpace.branchGram
#check GaussianActivation.WaveSpace.branch_pos
#print axioms GaussianActivation.WaveSpace.branch_pos
#check GaussianActivation.WaveSpace.both
#print axioms GaussianActivation.WaveSpace.both
#check GaussianActivation.WaveSpace.left
#print axioms GaussianActivation.WaveSpace.left
#check GaussianActivation.WaveSpace.right
#print axioms GaussianActivation.WaveSpace.right
#check GaussianActivation.WaveSpace.neither
#print axioms GaussianActivation.WaveSpace.neither
#check GaussianActivation.WaveSpace.joint
#print axioms GaussianActivation.WaveSpace.joint
#check GaussianActivation.WaveSpace.joint_pos
#print axioms GaussianActivation.WaveSpace.joint_pos
#check GaussianActivation.WaveSpace.marginal
#print axioms GaussianActivation.WaveSpace.marginal
#check GaussianActivation.WaveSpace.lifted
#print axioms GaussianActivation.WaveSpace.lifted
#check GaussianActivation.WaveSpace.joint_first
#print axioms GaussianActivation.WaveSpace.joint_first
#check GaussianActivation.WaveSpace.joint_second
#print axioms GaussianActivation.WaveSpace.joint_second
#check GaussianActivation.WaveSpace.compatible
#print axioms GaussianActivation.WaveSpace.compatible

-- GaussianActivation.JointForm
#check GaussianActivation.Cross
#print axioms GaussianActivation.Cross
#check GaussianActivation.Form.reLin
#print axioms GaussianActivation.Form.reLin
#check GaussianActivation.Form.imLin
#print axioms GaussianActivation.Form.imLin
#check GaussianActivation.Form.block
#print axioms GaussianActivation.Form.block
#check GaussianActivation.Form.block_apply
#print axioms GaussianActivation.Form.block_apply
#check GaussianActivation.Form.block_fst
#print axioms GaussianActivation.Form.block_fst
#check GaussianActivation.Form.block_snd
#print axioms GaussianActivation.Form.block_snd
#check GaussianActivation.jointGain
#print axioms GaussianActivation.jointGain
#check GaussianActivation.jointGain_apply
#print axioms GaussianActivation.jointGain_apply
#check GaussianActivation.joint_left
#print axioms GaussianActivation.joint_left
#check GaussianActivation.joint_right
#print axioms GaussianActivation.joint_right
#check GaussianActivation.joint_right_transpose
#print axioms GaussianActivation.joint_right_transpose
#check GaussianActivation.Coupled
#print axioms GaussianActivation.Coupled
#check GaussianActivation.compatible_controls
#print axioms GaussianActivation.compatible_controls
#check GaussianActivation.Gaussian.extend_all
#print axioms GaussianActivation.Gaussian.extend_all
#check GaussianActivation.Gaussian.jointNoise
#print axioms GaussianActivation.Gaussian.jointNoise
#check GaussianActivation.Gaussian.joint_entry
#print axioms GaussianActivation.Gaussian.joint_entry
#check GaussianActivation.Gaussian.joint_diag
#print axioms GaussianActivation.Gaussian.joint_diag
#check GaussianActivation.Gaussian.joint_im
#print axioms GaussianActivation.Gaussian.joint_im
#check GaussianActivation.noiseForm
#print axioms GaussianActivation.noiseForm
#check GaussianActivation.phase
#print axioms GaussianActivation.phase
#check GaussianActivation.Phase.v
#print axioms GaussianActivation.Phase.v
#check GaussianActivation.Phase.moment
#print axioms GaussianActivation.Phase.moment
#check GaussianActivation.Phase.noise
#print axioms GaussianActivation.Phase.noise
#check GaussianActivation.Phase.vacuum
#print axioms GaussianActivation.Phase.vacuum
#check GaussianActivation.Phase.conjugate
#print axioms GaussianActivation.Phase.conjugate
#check GaussianActivation.Phase.nn
#print axioms GaussianActivation.Phase.nn
#check GaussianActivation.Phase.cp_iff
#print axioms GaussianActivation.Phase.cp_iff
#check GaussianActivation.Phase.ppt_iff
#print axioms GaussianActivation.Phase.ppt_iff

-- GaussianActivation.JointWave
#check GaussianActivation.Schmidt.slope
#print axioms GaussianActivation.Schmidt.slope
#check GaussianActivation.Schmidt.noise
#print axioms GaussianActivation.Schmidt.noise
#check GaussianActivation.Schmidt.share
#print axioms GaussianActivation.Schmidt.share
#check GaussianActivation.Schmidt.adjust
#print axioms GaussianActivation.Schmidt.adjust
#check GaussianActivation.Schmidt.center
#print axioms GaussianActivation.Schmidt.center
#check GaussianActivation.Schmidt.tail
#print axioms GaussianActivation.Schmidt.tail
#check GaussianActivation.Schmidt.joint
#print axioms GaussianActivation.Schmidt.joint
#check GaussianActivation.Schmidt.dual_dual
#print axioms GaussianActivation.Schmidt.dual_dual
#check GaussianActivation.Schmidt.noise_flip
#print axioms GaussianActivation.Schmidt.noise_flip
#check GaussianActivation.Schmidt.share_flip
#print axioms GaussianActivation.Schmidt.share_flip
#check GaussianActivation.Schmidt.adjust_flip
#print axioms GaussianActivation.Schmidt.adjust_flip
#check GaussianActivation.Schmidt.large
#print axioms GaussianActivation.Schmidt.large
#check GaussianActivation.Schmidt.slope_id
#print axioms GaussianActivation.Schmidt.slope_id
#check GaussianActivation.Schmidt.slope_lt
#print axioms GaussianActivation.Schmidt.slope_lt
#check GaussianActivation.Schmidt.noise_pos
#print axioms GaussianActivation.Schmidt.noise_pos
#check GaussianActivation.Schmidt.share_pos
#print axioms GaussianActivation.Schmidt.share_pos
#check GaussianActivation.Schmidt.adjust_pos
#print axioms GaussianActivation.Schmidt.adjust_pos
#check GaussianActivation.Schmidt.tail_flip
#print axioms GaussianActivation.Schmidt.tail_flip
#check GaussianActivation.Schmidt.centered_delta
#print axioms GaussianActivation.Schmidt.centered_delta
#check GaussianActivation.Schmidt.tail_delta
#print axioms GaussianActivation.Schmidt.tail_delta
#check GaussianActivation.Schmidt.center_sq
#print axioms GaussianActivation.Schmidt.center_sq
#check GaussianActivation.Schmidt.swap_exponent
#print axioms GaussianActivation.Schmidt.swap_exponent
#check GaussianActivation.Schmidt.joint_flip
#print axioms GaussianActivation.Schmidt.joint_flip
#check GaussianActivation.Schmidt.marginal
#print axioms GaussianActivation.Schmidt.marginal

-- GaussianActivation.KernelSpace
#check GaussianActivation.Boson.PositiveKernel
#print axioms GaussianActivation.Boson.PositiveKernel
#check GaussianActivation.Boson.PositiveKernel.hermitian
#print axioms GaussianActivation.Boson.PositiveKernel.hermitian
#check GaussianActivation.Boson.PositiveKernel.re_sum
#print axioms GaussianActivation.Boson.PositiveKernel.re_sum
#check GaussianActivation.Boson.PositiveKernel.Pre
#print axioms GaussianActivation.Boson.PositiveKernel.Pre
#check GaussianActivation.Boson.PositiveKernel.geom
#print axioms GaussianActivation.Boson.PositiveKernel.geom
#check GaussianActivation.Boson.PositiveKernel.preNorm
#print axioms GaussianActivation.Boson.PositiveKernel.preNorm
#check GaussianActivation.Boson.PositiveKernel.preIP
#print axioms GaussianActivation.Boson.PositiveKernel.preIP
#check GaussianActivation.Boson.PositiveKernel.Hilbert
#print axioms GaussianActivation.Boson.PositiveKernel.Hilbert
#check GaussianActivation.Boson.PositiveKernel.ray
#print axioms GaussianActivation.Boson.PositiveKernel.ray
#check GaussianActivation.Boson.PositiveKernel.ray_ip
#print axioms GaussianActivation.Boson.PositiveKernel.ray_ip

-- GaussianActivation.KeyDisclosure
#check GaussianActivation.OneWay.announced
#print axioms GaussianActivation.OneWay.announced
#check GaussianActivation.OneWay.announced_distance
#print axioms GaussianActivation.OneWay.announced_distance

-- GaussianActivation.KeyEffects
#check GaussianActivation.OneWay.Effect
#print axioms GaussianActivation.OneWay.Effect
#check GaussianActivation.OneWay.Effect.eval
#print axioms GaussianActivation.OneWay.Effect.eval
#check GaussianActivation.OneWay.Effect.bounds
#print axioms GaussianActivation.OneWay.Effect.bounds
#check GaussianActivation.OneWay.Effect.none
#print axioms GaussianActivation.OneWay.Effect.none
#check GaussianActivation.OneWay.POVM
#print axioms GaussianActivation.OneWay.POVM
#check GaussianActivation.OneWay.POVM.mass
#print axioms GaussianActivation.OneWay.POVM.mass
#check GaussianActivation.OneWay.represent_effect
#print axioms GaussianActivation.OneWay.represent_effect

-- GaussianActivation.KeyExamples
#check GaussianActivation.OneWay.Effect.yes
#print axioms GaussianActivation.OneWay.Effect.yes
#check GaussianActivation.OneWay.publicGuess
#print axioms GaussianActivation.OneWay.publicGuess
#check GaussianActivation.OneWay.Register.public_key
#print axioms GaussianActivation.OneWay.Register.public_key
#check GaussianActivation.OneWay.deterministic
#print axioms GaussianActivation.OneWay.deterministic
#check GaussianActivation.OneWay.constant_distance
#print axioms GaussianActivation.OneWay.constant_distance
#check GaussianActivation.OneWay.silent
#print axioms GaussianActivation.OneWay.silent
#check GaussianActivation.OneWay.trivial_attains
#print axioms GaussianActivation.OneWay.trivial_attains
#check GaussianActivation.OneWay.zero_achieves
#print axioms GaussianActivation.OneWay.zero_achieves
#check GaussianActivation.OneWay.PPTState.nonvacuous
#print axioms GaussianActivation.OneWay.PPTState.nonvacuous

-- GaussianActivation.KeyFinite
#check GaussianActivation.OneWay.Instrument
#print axioms GaussianActivation.OneWay.Instrument
#check GaussianActivation.OneWay.Branches
#print axioms GaussianActivation.OneWay.Branches
#check GaussianActivation.OneWay.Instrument.branches
#print axioms GaussianActivation.OneWay.Instrument.branches
#check GaussianActivation.OneWay.Branches.mass
#print axioms GaussianActivation.OneWay.Branches.mass
#check GaussianActivation.OneWay.Branches.supported
#print axioms GaussianActivation.OneWay.Branches.supported
#check GaussianActivation.OneWay.Branches.ideal
#print axioms GaussianActivation.OneWay.Branches.ideal
#check GaussianActivation.OneWay.Branches.secret
#print axioms GaussianActivation.OneWay.Branches.secret
#check GaussianActivation.OneWay.Branches.success
#print axioms GaussianActivation.OneWay.Branches.success
#check GaussianActivation.OneWay.Branches.ideal_povm
#print axioms GaussianActivation.OneWay.Branches.ideal_povm
#check GaussianActivation.OneWay.Extends.finite_simulation
#print axioms GaussianActivation.OneWay.Extends.finite_simulation
#check GaussianActivation.OneWay.Extends.finite_bound
#print axioms GaussianActivation.OneWay.Extends.finite_bound

-- GaussianActivation.KeyGuessing
#check GaussianActivation.OneWay.Guess
#print axioms GaussianActivation.OneWay.Guess
#check GaussianActivation.OneWay.Guess.event
#print axioms GaussianActivation.OneWay.Guess.event
#check GaussianActivation.OneWay.Source.hit
#print axioms GaussianActivation.OneWay.Source.hit
#check GaussianActivation.OneWay.Source.success
#print axioms GaussianActivation.OneWay.Source.success
#check GaussianActivation.OneWay.Source.error
#print axioms GaussianActivation.OneWay.Source.error
#check GaussianActivation.OneWay.Source.measurable_hit
#print axioms GaussianActivation.OneWay.Source.measurable_hit
#check GaussianActivation.OneWay.Source.hit_bounds
#print axioms GaussianActivation.OneWay.Source.hit_bounds
#check GaussianActivation.OneWay.Source.integrable_hit
#print axioms GaussianActivation.OneWay.Source.integrable_hit
#check GaussianActivation.OneWay.Source.success_bounds
#print axioms GaussianActivation.OneWay.Source.success_bounds
#check GaussianActivation.OneWay.Source.ideal_guess
#print axioms GaussianActivation.OneWay.Source.ideal_guess
#check GaussianActivation.OneWay.Source.guess_bound
#print axioms GaussianActivation.OneWay.Source.guess_bound
#check GaussianActivation.OneWay.Extends.simulation
#print axioms GaussianActivation.OneWay.Extends.simulation
#check GaussianActivation.OneWay.Extends.events
#print axioms GaussianActivation.OneWay.Extends.events
#check GaussianActivation.OneWay.Extends.bound
#print axioms GaussianActivation.OneWay.Extends.bound

-- GaussianActivation.KeyMeasurement
#check GaussianActivation.OneWay.readKernel
#print axioms GaussianActivation.OneWay.readKernel
#check GaussianActivation.OneWay.readKernel_pos
#print axioms GaussianActivation.OneWay.readKernel_pos
#check GaussianActivation.OneWay.readKernel_nn
#print axioms GaussianActivation.OneWay.readKernel_nn
#check GaussianActivation.OneWay.readKernel_sum
#print axioms GaussianActivation.OneWay.readKernel_sum
#check GaussianActivation.OneWay.readKernel_le
#print axioms GaussianActivation.OneWay.readKernel_le
#check GaussianActivation.OneWay.realize_povm
#print axioms GaussianActivation.OneWay.realize_povm

-- GaussianActivation.KeyObservables
#check GaussianActivation.OneWay.Field
#print axioms GaussianActivation.OneWay.Field
#check GaussianActivation.OneWay.fixed
#print axioms GaussianActivation.OneWay.fixed
#check GaussianActivation.OneWay.Observable
#print axioms GaussianActivation.OneWay.Observable
#check GaussianActivation.OneWay.Observable.const
#print axioms GaussianActivation.OneWay.Observable.const
#check GaussianActivation.OneWay.Observable.sub
#print axioms GaussianActivation.OneWay.Observable.sub
#check GaussianActivation.OneWay.Observable.scale
#print axioms GaussianActivation.OneWay.Observable.scale
#check GaussianActivation.OneWay.Observable.continuous
#print axioms GaussianActivation.OneWay.Observable.continuous
#check GaussianActivation.OneWay.Register
#print axioms GaussianActivation.OneWay.Register
#check GaussianActivation.OneWay.Register.mono
#print axioms GaussianActivation.OneWay.Register.mono

-- GaussianActivation.KeyRegister
#check GaussianActivation.OneWay.Test.actual
#print axioms GaussianActivation.OneWay.Test.actual
#check GaussianActivation.OneWay.Test.marginal
#print axioms GaussianActivation.OneWay.Test.marginal
#check GaussianActivation.OneWay.Effect.commutes_left
#print axioms GaussianActivation.OneWay.Effect.commutes_left
#check GaussianActivation.OneWay.Test.actual_obs
#print axioms GaussianActivation.OneWay.Test.actual_obs
#check GaussianActivation.OneWay.Test.marginal_obs
#print axioms GaussianActivation.OneWay.Test.marginal_obs
#check GaussianActivation.OneWay.Receiver.correct
#print axioms GaussianActivation.OneWay.Receiver.correct
#check GaussianActivation.OneWay.Receiver.correct_obs
#print axioms GaussianActivation.OneWay.Receiver.correct_obs
#check GaussianActivation.OneWay.Register.success
#print axioms GaussianActivation.OneWay.Register.success
#check GaussianActivation.OneWay.Register.error
#print axioms GaussianActivation.OneWay.Register.error
#check GaussianActivation.OneWay.Register.advantage
#print axioms GaussianActivation.OneWay.Register.advantage
#check GaussianActivation.OneWay.Register.distance
#print axioms GaussianActivation.OneWay.Register.distance
#check GaussianActivation.OneWay.Register.le_unit
#print axioms GaussianActivation.OneWay.Register.le_unit
#check GaussianActivation.OneWay.Register.success_bounds
#print axioms GaussianActivation.OneWay.Register.success_bounds
#check GaussianActivation.OneWay.Register.advantage_le
#print axioms GaussianActivation.OneWay.Register.advantage_le
#check GaussianActivation.OneWay.Register.distance_le_iff
#print axioms GaussianActivation.OneWay.Register.distance_le_iff
#check GaussianActivation.OneWay.Register.ideal_guess
#print axioms GaussianActivation.OneWay.Register.ideal_guess
#check GaussianActivation.OneWay.Register.guess_bound
#print axioms GaussianActivation.OneWay.Register.guess_bound

-- GaussianActivation.KeySimulation
#check GaussianActivation.OneWay.received
#print axioms GaussianActivation.OneWay.received
#check GaussianActivation.OneWay.prob
#print axioms GaussianActivation.OneWay.prob
#check GaussianActivation.OneWay.received_positive
#print axioms GaussianActivation.OneWay.received_positive
#check GaussianActivation.OneWay.prob_nn
#print axioms GaussianActivation.OneWay.prob_nn
#check GaussianActivation.OneWay.prob_mass
#print axioms GaussianActivation.OneWay.prob_mass
#check GaussianActivation.OneWay.prob_le
#print axioms GaussianActivation.OneWay.prob_le
#check GaussianActivation.OneWay.reflected
#print axioms GaussianActivation.OneWay.reflected
#check GaussianActivation.OneWay.reflected_positive
#print axioms GaussianActivation.OneWay.reflected_positive
#check GaussianActivation.OneWay.Extends.simulates
#print axioms GaussianActivation.OneWay.Extends.simulates
#check GaussianActivation.OneWay.transpose_povm
#print axioms GaussianActivation.OneWay.transpose_povm
#check GaussianActivation.OneWay.Extends.measurements
#print axioms GaussianActivation.OneWay.Extends.measurements

-- GaussianActivation.KeySource
#check GaussianActivation.OneWay.Source
#print axioms GaussianActivation.OneWay.Source
#check GaussianActivation.OneWay.Source.integrable_op
#print axioms GaussianActivation.OneWay.Source.integrable_op
#check GaussianActivation.OneWay.Source.supported
#print axioms GaussianActivation.OneWay.Source.supported
#check GaussianActivation.OneWay.Source.score
#print axioms GaussianActivation.OneWay.Source.score
#check GaussianActivation.OneWay.Source.score_measurable
#print axioms GaussianActivation.OneWay.Source.score_measurable
#check GaussianActivation.OneWay.Source.score_bounds
#print axioms GaussianActivation.OneWay.Source.score_bounds
#check GaussianActivation.OneWay.Source.integrable_score
#print axioms GaussianActivation.OneWay.Source.integrable_score
#check GaussianActivation.OneWay.Source.realTest
#print axioms GaussianActivation.OneWay.Source.realTest
#check GaussianActivation.OneWay.Source.idealTest
#print axioms GaussianActivation.OneWay.Source.idealTest
#check GaussianActivation.OneWay.Source.ideal_integrable
#print axioms GaussianActivation.OneWay.Source.ideal_integrable
#check GaussianActivation.OneWay.Source.real_bounds
#print axioms GaussianActivation.OneWay.Source.real_bounds
#check GaussianActivation.OneWay.Source.ideal_nonneg
#print axioms GaussianActivation.OneWay.Source.ideal_nonneg
#check GaussianActivation.OneWay.Source.advantage
#print axioms GaussianActivation.OneWay.Source.advantage
#check GaussianActivation.OneWay.Source.distance
#print axioms GaussianActivation.OneWay.Source.distance
#check GaussianActivation.OneWay.Source.advantage_le
#print axioms GaussianActivation.OneWay.Source.advantage_le
#check GaussianActivation.OneWay.Source.distance_le_iff
#print axioms GaussianActivation.OneWay.Source.distance_le_iff
#check GaussianActivation.OneWay.Source.distance_nonneg
#print axioms GaussianActivation.OneWay.Source.distance_nonneg

-- GaussianActivation.Kinematics
#check GaussianActivation.Boson.System
#print axioms GaussianActivation.Boson.System
#check GaussianActivation.Boson.System.prod
#print axioms GaussianActivation.Boson.System.prod
#check GaussianActivation.Boson.System.opp
#print axioms GaussianActivation.Boson.System.opp
#check GaussianActivation.Boson.System.unit
#print axioms GaussianActivation.Boson.System.unit
#check GaussianActivation.Boson.System.twist
#print axioms GaussianActivation.Boson.System.twist
#check GaussianActivation.Boson.System.twist_true
#print axioms GaussianActivation.Boson.System.twist_true
#check GaussianActivation.Boson.System.twist_false
#print axioms GaussianActivation.Boson.System.twist_false
#check GaussianActivation.Boson.Family
#print axioms GaussianActivation.Boson.Family
#check GaussianActivation.Boson.Normal
#print axioms GaussianActivation.Boson.Normal
#check GaussianActivation.Boson.Normal.trace
#print axioms GaussianActivation.Boson.Normal.trace
#check GaussianActivation.Boson.Normal.restrict
#print axioms GaussianActivation.Boson.Normal.restrict
#check GaussianActivation.Boson.Normal.reverse
#print axioms GaussianActivation.Boson.Normal.reverse
#check GaussianActivation.Boson.Normal.tensor
#print axioms GaussianActivation.Boson.Normal.tensor
#check GaussianActivation.Boson.prepare
#print axioms GaussianActivation.Boson.prepare
#check GaussianActivation.Boson.Normal.prepare
#print axioms GaussianActivation.Boson.Normal.prepare
#check GaussianActivation.Boson.prepare_eval
#print axioms GaussianActivation.Boson.prepare_eval
#check GaussianActivation.Boson.Normal.sum
#print axioms GaussianActivation.Boson.Normal.sum
#check GaussianActivation.Boson.Wire
#print axioms GaussianActivation.Boson.Wire
#check GaussianActivation.Boson.Wire.act
#print axioms GaussianActivation.Boson.Wire.act
#check GaussianActivation.Boson.Wire.run
#print axioms GaussianActivation.Boson.Wire.run
#check GaussianActivation.Boson.Wire.prod
#print axioms GaussianActivation.Boson.Wire.prod
#check GaussianActivation.Boson.Wire.idle
#print axioms GaussianActivation.Boson.Wire.idle
#check GaussianActivation.Boson.Wire.Factor
#print axioms GaussianActivation.Boson.Wire.Factor
#check GaussianActivation.Boson.Wire.Valid
#print axioms GaussianActivation.Boson.Wire.Valid
#check GaussianActivation.Boson.Wire.Valid.zero
#print axioms GaussianActivation.Boson.Wire.Valid.zero
#check GaussianActivation.Boson.Wire.Valid.unital
#print axioms GaussianActivation.Boson.Wire.Valid.unital
#check GaussianActivation.Boson.Wire.Valid.apply
#print axioms GaussianActivation.Boson.Wire.Valid.apply
#check GaussianActivation.Boson.Wire.Valid.prod
#print axioms GaussianActivation.Boson.Wire.Valid.prod
#check GaussianActivation.Boson.Wire.idle_valid
#print axioms GaussianActivation.Boson.Wire.idle_valid

-- GaussianActivation.LabEnergy
#check GaussianActivation.Boson.Lab.linearTerm
#print axioms GaussianActivation.Boson.Lab.linearTerm
#check GaussianActivation.Boson.Lab.quadraticTerm
#print axioms GaussianActivation.Boson.Lab.quadraticTerm
#check GaussianActivation.Boson.Lab.letter_line
#print axioms GaussianActivation.Boson.Lab.letter_line
#check GaussianActivation.Boson.Lab.axis
#print axioms GaussianActivation.Boson.Lab.axis
#check GaussianActivation.Boson.Lab.zeroAxis
#print axioms GaussianActivation.Boson.Lab.zeroAxis
#check GaussianActivation.Boson.Lab.q_axis
#print axioms GaussianActivation.Boson.Lab.q_axis
#check GaussianActivation.Boson.Lab.i_axis
#print axioms GaussianActivation.Boson.Lab.i_axis
#check GaussianActivation.Boson.Lab.pointVal
#print axioms GaussianActivation.Boson.Lab.pointVal
#check GaussianActivation.Boson.Lab.dot_axis
#print axioms GaussianActivation.Boson.Lab.dot_axis
#check GaussianActivation.Boson.Lab.linear_axis
#print axioms GaussianActivation.Boson.Lab.linear_axis
#check GaussianActivation.Boson.Lab.quadratic_axis
#print axioms GaussianActivation.Boson.Lab.quadratic_axis
#check GaussianActivation.Boson.Lab.squeeze_inverse
#print axioms GaussianActivation.Boson.Lab.squeeze_inverse
#check GaussianActivation.Boson.Lab.photon_sum
#print axioms GaussianActivation.Boson.Lab.photon_sum
#check GaussianActivation.Boson.Lab.letter_energy
#print axioms GaussianActivation.Boson.Lab.letter_energy

-- GaussianActivation.LabInput
#check GaussianActivation.Boson.Lab.Port
#print axioms GaussianActivation.Boson.Lab.Port
#check GaussianActivation.Boson.Lab.coords
#print axioms GaussianActivation.Boson.Lab.coords
#check GaussianActivation.Boson.Lab.device
#print axioms GaussianActivation.Boson.Lab.device
#check GaussianActivation.Boson.Lab.phase_value
#print axioms GaussianActivation.Boson.Lab.phase_value
#check GaussianActivation.Boson.Lab.preserve
#print axioms GaussianActivation.Boson.Lab.preserve
#check GaussianActivation.Boson.Lab.chart
#print axioms GaussianActivation.Boson.Lab.chart
#check GaussianActivation.Boson.Lab.scale
#print axioms GaussianActivation.Boson.Lab.scale
#check GaussianActivation.Boson.Lab.shift
#print axioms GaussianActivation.Boson.Lab.shift
#check GaussianActivation.Boson.Lab.letter
#print axioms GaussianActivation.Boson.Lab.letter
#check GaussianActivation.Boson.Lab.letter_normal
#print axioms GaussianActivation.Boson.Lab.letter_normal
#check GaussianActivation.Boson.Lab.ip_modes
#print axioms GaussianActivation.Boson.Lab.ip_modes
#check GaussianActivation.Boson.Lab.real_coherent
#print axioms GaussianActivation.Boson.Lab.real_coherent
#check GaussianActivation.Boson.Lab.scaled_coherent
#print axioms GaussianActivation.Boson.Lab.scaled_coherent
#check GaussianActivation.Boson.Lab.lambda
#print axioms GaussianActivation.Boson.Lab.lambda
#check GaussianActivation.Boson.Lab.squeeze_lambda
#print axioms GaussianActivation.Boson.Lab.squeeze_lambda
#check GaussianActivation.Boson.Lab.letter_value
#print axioms GaussianActivation.Boson.Lab.letter_value
#check GaussianActivation.Boson.Lab.letter_zero
#print axioms GaussianActivation.Boson.Lab.letter_zero

-- GaussianActivation.LastComparison
#check GaussianActivation.Strength.terminal_choice
#print axioms GaussianActivation.Strength.terminal_choice
#check GaussianActivation.Strength.terminal
#print axioms GaussianActivation.Strength.terminal
#check GaussianActivation.Strength.witness
#print axioms GaussianActivation.Strength.witness
#check GaussianActivation.Strength.finite_code
#print axioms GaussianActivation.Strength.finite_code

-- GaussianActivation.LimBlocks
#check GaussianActivation.Lim.M₂
#print axioms GaussianActivation.Lim.M₂
#check GaussianActivation.Lim.a
#print axioms GaussianActivation.Lim.a
#check GaussianActivation.Lim.b
#print axioms GaussianActivation.Lim.b
#check GaussianActivation.Lim.parameters
#print axioms GaussianActivation.Lim.parameters
#check GaussianActivation.Lim.substituted
#print axioms GaussianActivation.Lim.substituted
#check GaussianActivation.Lim.xBlock
#print axioms GaussianActivation.Lim.xBlock
#check GaussianActivation.Lim.zBlock
#print axioms GaussianActivation.Lim.zBlock
#check GaussianActivation.Lim.blocks
#print axioms GaussianActivation.Lim.blocks
#check GaussianActivation.Lim.x₁
#print axioms GaussianActivation.Lim.x₁
#check GaussianActivation.Lim.x₂
#print axioms GaussianActivation.Lim.x₂
#check GaussianActivation.Lim.rot
#print axioms GaussianActivation.Lim.rot
#check GaussianActivation.Lim.y₁
#print axioms GaussianActivation.Lim.y₁
#check GaussianActivation.Lim.y₂
#print axioms GaussianActivation.Lim.y₂
#check GaussianActivation.Lim.gains
#print axioms GaussianActivation.Lim.gains
#check GaussianActivation.Lim.noise
#print axioms GaussianActivation.Lim.noise

-- GaussianActivation.LimEquivalence
#check GaussianActivation.Lim.interleave
#print axioms GaussianActivation.Lim.interleave
#check GaussianActivation.Lim.il_mul
#print axioms GaussianActivation.Lim.il_mul
#check GaussianActivation.Lim.il_trans
#print axioms GaussianActivation.Lim.il_trans
#check GaussianActivation.Lim.canonical
#print axioms GaussianActivation.Lim.canonical
#check GaussianActivation.Lim.r
#print axioms GaussianActivation.Lim.r
#check GaussianActivation.Lim.r_pos
#print axioms GaussianActivation.Lim.r_pos
#check GaussianActivation.Lim.r_sq
#print axioms GaussianActivation.Lim.r_sq
#check GaussianActivation.Lim.r_four
#print axioms GaussianActivation.Lim.r_four
#check GaussianActivation.Lim.G
#print axioms GaussianActivation.Lim.G
#check GaussianActivation.Lim.Gp
#print axioms GaussianActivation.Lim.Gp
#check GaussianActivation.Lim.U
#print axioms GaussianActivation.Lim.U
#check GaussianActivation.Lim.Up
#print axioms GaussianActivation.Lim.Up
#check GaussianActivation.Lim.canonical_blocks
#print axioms GaussianActivation.Lim.canonical_blocks
#check GaussianActivation.Lim.signal
#print axioms GaussianActivation.Lim.signal
#check GaussianActivation.Lim.thermal
#print axioms GaussianActivation.Lim.thermal
#check GaussianActivation.Lim.X
#print axioms GaussianActivation.Lim.X
#check GaussianActivation.Lim.Z
#print axioms GaussianActivation.Lim.Z
#check GaussianActivation.Lim.Y
#print axioms GaussianActivation.Lim.Y
#check GaussianActivation.Lim.input
#print axioms GaussianActivation.Lim.input
#check GaussianActivation.Lim.output
#print axioms GaussianActivation.Lim.output
#check GaussianActivation.Lim.identification
#print axioms GaussianActivation.Lim.identification

-- GaussianActivation.LinearFilters
#check GaussianActivation.Strength.Collection.packet
#print axioms GaussianActivation.Strength.Collection.packet
#check GaussianActivation.Strength.Collection.leading
#print axioms GaussianActivation.Strength.Collection.leading
#check GaussianActivation.Strength.Collection.leading_sq
#print axioms GaussianActivation.Strength.Collection.leading_sq
#check GaussianActivation.Strength.Collection.selected
#print axioms GaussianActivation.Strength.Collection.selected
#check GaussianActivation.Strength.Collection.expand
#print axioms GaussianActivation.Strength.Collection.expand
#check GaussianActivation.Strength.Collection.part_bound
#print axioms GaussianActivation.Strength.Collection.part_bound
#check GaussianActivation.Strength.Collection.bound
#print axioms GaussianActivation.Strength.Collection.bound

-- GaussianActivation.LocalAxes
#check GaussianActivation.Strength.wire
#print axioms GaussianActivation.Strength.wire
#check GaussianActivation.Strength.wire_valid
#print axioms GaussianActivation.Strength.wire_valid
#check GaussianActivation.Strength.viewScale
#print axioms GaussianActivation.Strength.viewScale
#check GaussianActivation.Strength.viewScale_pos
#print axioms GaussianActivation.Strength.viewScale_pos
#check GaussianActivation.Strength.view
#print axioms GaussianActivation.Strength.view
#check GaussianActivation.Strength.view_gain
#print axioms GaussianActivation.Strength.view_gain
#check GaussianActivation.Strength.view_noise
#print axioms GaussianActivation.Strength.view_noise
#check GaussianActivation.Strength.coeff
#print axioms GaussianActivation.Strength.coeff
#check GaussianActivation.Strength.shift_snd
#print axioms GaussianActivation.Strength.shift_snd
#check GaussianActivation.Strength.coeff_eq
#print axioms GaussianActivation.Strength.coeff_eq
#check GaussianActivation.Strength.normal_variance
#print axioms GaussianActivation.Strength.normal_variance
#check GaussianActivation.Strength.quad_view
#print axioms GaussianActivation.Strength.quad_view
#check GaussianActivation.Strength.label
#print axioms GaussianActivation.Strength.label
#check GaussianActivation.Strength.linear_view
#print axioms GaussianActivation.Strength.linear_view
#check GaussianActivation.Strength.inputOverlap
#print axioms GaussianActivation.Strength.inputOverlap
#check GaussianActivation.Strength.scaled_overlap
#print axioms GaussianActivation.Strength.scaled_overlap
#check GaussianActivation.Strength.outgoing
#print axioms GaussianActivation.Strength.outgoing
#check GaussianActivation.Strength.physical
#print axioms GaussianActivation.Strength.physical

-- GaussianActivation.LocalSupport
#check GaussianActivation.OneWay.Commutes
#print axioms GaussianActivation.OneWay.Commutes
#check GaussianActivation.OneWay.Support
#print axioms GaussianActivation.OneWay.Support
#check GaussianActivation.OneWay.Purifies.support
#print axioms GaussianActivation.OneWay.Purifies.support

-- GaussianActivation.LocalView
#check GaussianActivation.Boson.Lab.root_pos
#print axioms GaussianActivation.Boson.Lab.root_pos
#check GaussianActivation.Boson.Lab.testScale
#print axioms GaussianActivation.Boson.Lab.testScale
#check GaussianActivation.Boson.Lab.testScale_pos
#print axioms GaussianActivation.Boson.Lab.testScale_pos
#check GaussianActivation.Boson.Lab.view
#print axioms GaussianActivation.Boson.Lab.view
#check GaussianActivation.Boson.Lab.view_gain
#print axioms GaussianActivation.Boson.Lab.view_gain
#check GaussianActivation.Boson.Lab.view_noise
#print axioms GaussianActivation.Boson.Lab.view_noise
#check GaussianActivation.Boson.Lab.coeff
#print axioms GaussianActivation.Boson.Lab.coeff
#check GaussianActivation.Boson.Lab.shift_snd
#print axioms GaussianActivation.Boson.Lab.shift_snd
#check GaussianActivation.Boson.Lab.coeff_eq
#print axioms GaussianActivation.Boson.Lab.coeff_eq
#check GaussianActivation.Boson.Lab.normal_variance
#print axioms GaussianActivation.Boson.Lab.normal_variance
#check GaussianActivation.Boson.Lab.linear_view
#print axioms GaussianActivation.Boson.Lab.linear_view
#check GaussianActivation.Boson.Lab.quad_view
#print axioms GaussianActivation.Boson.Lab.quad_view
#check GaussianActivation.Boson.Lab.outgoing
#print axioms GaussianActivation.Boson.Lab.outgoing
#check GaussianActivation.Boson.Lab.physical
#print axioms GaussianActivation.Boson.Lab.physical

-- GaussianActivation.Marginals
#check GaussianActivation.Boson.Regular.left
#print axioms GaussianActivation.Boson.Regular.left
#check GaussianActivation.Boson.Regular.right
#print axioms GaussianActivation.Boson.Regular.right
#check GaussianActivation.Boson.Regular.commute
#print axioms GaussianActivation.Boson.Regular.commute

-- GaussianActivation.MatrixUnit
#check GaussianActivation.Boson.Receiver.factor
#print axioms GaussianActivation.Boson.Receiver.factor
#check GaussianActivation.Boson.Receiver.mid
#print axioms GaussianActivation.Boson.Receiver.mid
#check GaussianActivation.Boson.Receiver.argument
#print axioms GaussianActivation.Boson.Receiver.argument
#check GaussianActivation.Boson.Receiver.complete
#print axioms GaussianActivation.Boson.Receiver.complete
#check GaussianActivation.Boson.Receiver.remainder
#print axioms GaussianActivation.Boson.Receiver.remainder
#check GaussianActivation.Boson.Receiver.sandwich
#print axioms GaussianActivation.Boson.Receiver.sandwich
#check GaussianActivation.Boson.Receiver.sandwich_int
#print axioms GaussianActivation.Boson.Receiver.sandwich_int
#check GaussianActivation.Boson.Receiver.sandwich_cont
#print axioms GaussianActivation.Boson.Receiver.sandwich_cont
#check GaussianActivation.Boson.Receiver.sandwich_norm
#print axioms GaussianActivation.Boson.Receiver.sandwich_norm
#check GaussianActivation.Boson.Receiver.shift_fubini
#print axioms GaussianActivation.Boson.Receiver.shift_fubini
#check GaussianActivation.Boson.Receiver.unitValue
#print axioms GaussianActivation.Boson.Receiver.unitValue
#check GaussianActivation.Boson.Receiver.matrix_unit
#print axioms GaussianActivation.Boson.Receiver.matrix_unit

-- GaussianActivation.Minimum
#check GaussianActivation.Gaussian.eb_coupling
#print axioms GaussianActivation.Gaussian.eb_coupling
#check GaussianActivation.Boson.one_mode_criterion
#print axioms GaussianActivation.Boson.one_mode_criterion
#check GaussianActivation.Boson.ssy_one_mode_criterion
#print axioms GaussianActivation.Boson.ssy_one_mode_criterion
#check GaussianActivation.Boson.eb_with_noise
#print axioms GaussianActivation.Boson.eb_with_noise
#check GaussianActivation.Boson.minimum_size
#print axioms GaussianActivation.Boson.minimum_size

-- GaussianActivation.Normalized
#check GaussianActivation.Excitation.invRoot
#print axioms GaussianActivation.Excitation.invRoot
#check GaussianActivation.Excitation.invRoot_pos
#print axioms GaussianActivation.Excitation.invRoot_pos
#check GaussianActivation.Excitation.invRoot_sq
#print axioms GaussianActivation.Excitation.invRoot_sq
#check GaussianActivation.Excitation.vector
#print axioms GaussianActivation.Excitation.vector
#check GaussianActivation.Excitation.test
#print axioms GaussianActivation.Excitation.test
#check GaussianActivation.Excitation.adjoint_test
#print axioms GaussianActivation.Excitation.adjoint_test
#check GaussianActivation.Excitation.image
#print axioms GaussianActivation.Excitation.image
#check GaussianActivation.Excitation.acted
#print axioms GaussianActivation.Excitation.acted
#check GaussianActivation.Excitation.real_smul_sq
#print axioms GaussianActivation.Excitation.real_smul_sq
#check GaussianActivation.Excitation.unit
#print axioms GaussianActivation.Excitation.unit
#check GaussianActivation.Excitation.distinct
#print axioms GaussianActivation.Excitation.distinct
#check GaussianActivation.Excitation.sqAt
#print axioms GaussianActivation.Excitation.sqAt
#check GaussianActivation.Excitation.normalized_sq
#print axioms GaussianActivation.Excitation.normalized_sq
#check GaussianActivation.Excitation.link
#print axioms GaussianActivation.Excitation.link
#check GaussianActivation.Excitation.link_eq
#print axioms GaussianActivation.Excitation.link_eq
#check GaussianActivation.Excitation.normalized_link
#print axioms GaussianActivation.Excitation.normalized_link
#check GaussianActivation.Excitation.lead
#print axioms GaussianActivation.Excitation.lead
#check GaussianActivation.Excitation.errAt
#print axioms GaussianActivation.Excitation.errAt
#check GaussianActivation.Excitation.normalized_err
#print axioms GaussianActivation.Excitation.normalized_err

-- GaussianActivation.Observable
#check GaussianActivation.Boson.Receiver.Bounded
#print axioms GaussianActivation.Boson.Receiver.Bounded
#check GaussianActivation.Boson.Receiver.testSpace
#print axioms GaussianActivation.Boson.Receiver.testSpace
#check GaussianActivation.Boson.Receiver.test_integrable
#print axioms GaussianActivation.Boson.Receiver.test_integrable
#check GaussianActivation.Boson.Receiver.observable
#print axioms GaussianActivation.Boson.Receiver.observable
#check GaussianActivation.Boson.Receiver.unitRead
#print axioms GaussianActivation.Boson.Receiver.unitRead
#check GaussianActivation.Boson.Receiver.unit_exact
#print axioms GaussianActivation.Boson.Receiver.unit_exact
#check GaussianActivation.Boson.Receiver.unit_continuous
#print axioms GaussianActivation.Boson.Receiver.unit_continuous
#check GaussianActivation.Boson.Receiver.entry
#print axioms GaussianActivation.Boson.Receiver.entry
#check GaussianActivation.Boson.Receiver.flagged
#print axioms GaussianActivation.Boson.Receiver.flagged
#check GaussianActivation.Boson.Receiver.readout
#print axioms GaussianActivation.Boson.Receiver.readout
#check GaussianActivation.Boson.Receiver.read_trace
#print axioms GaussianActivation.Boson.Receiver.read_trace
#check GaussianActivation.Boson.Receiver.continuous_entry
#print axioms GaussianActivation.Boson.Receiver.continuous_entry

-- GaussianActivation.Obstruction
#check GaussianActivation.choi
#print axioms GaussianActivation.choi
#check GaussianActivation.factor
#print axioms GaussianActivation.factor
#check GaussianActivation.realize
#print axioms GaussianActivation.realize
#check GaussianActivation.choi_tp
#print axioms GaussianActivation.choi_tp
#check GaussianActivation.pull_choi
#print axioms GaussianActivation.pull_choi
#check GaussianActivation.Device.PPT
#print axioms GaussianActivation.Device.PPT
#check GaussianActivation.Device.PPT.holds
#print axioms GaussianActivation.Device.PPT.holds
#check GaussianActivation.Device.choi_prod
#print axioms GaussianActivation.Device.choi_prod
#check GaussianActivation.Device.choi_power
#print axioms GaussianActivation.Device.choi_power
#check GaussianActivation.Device.PPT.prod
#print axioms GaussianActivation.Device.PPT.prod
#check GaussianActivation.Device.psd_power
#print axioms GaussianActivation.Device.psd_power
#check GaussianActivation.Device.PPT.power
#print axioms GaussianActivation.Device.PPT.power
#check GaussianActivation.partner
#print axioms GaussianActivation.partner
#check GaussianActivation.Compatible
#print axioms GaussianActivation.Compatible
#check GaussianActivation.Device.Extend
#print axioms GaussianActivation.Device.Extend
#check GaussianActivation.Device.Extend.kraus
#print axioms GaussianActivation.Device.Extend.kraus
#check GaussianActivation.Device.Extend.holds
#print axioms GaussianActivation.Device.Extend.holds
#check GaussianActivation.Device.Extend.prod
#print axioms GaussianActivation.Device.Extend.prod
#check GaussianActivation.Device.Extend.power
#print axioms GaussianActivation.Device.Extend.power
#check GaussianActivation.ppt_holds
#print axioms GaussianActivation.ppt_holds
#check GaussianActivation.ppt_zero
#print axioms GaussianActivation.ppt_zero
#check GaussianActivation.joint_holds
#print axioms GaussianActivation.joint_holds
#check GaussianActivation.joint_zero
#print axioms GaussianActivation.joint_zero
#check GaussianActivation.ppt_parallel
#print axioms GaussianActivation.ppt_parallel
#check GaussianActivation.Fe
#print axioms GaussianActivation.Fe
#check GaussianActivation.upper_diag
#print axioms GaussianActivation.upper_diag
#check GaussianActivation.entry_lower
#print axioms GaussianActivation.entry_lower
#check GaussianActivation.fidelity_of_worst
#print axioms GaussianActivation.fidelity_of_worst
#check GaussianActivation.entry_upper
#print axioms GaussianActivation.entry_upper
#check GaussianActivation.fidelity_bound
#print axioms GaussianActivation.fidelity_bound
#check GaussianActivation.entSends
#print axioms GaussianActivation.entSends
#check GaussianActivation.worst_to_ent
#print axioms GaussianActivation.worst_to_ent
#check GaussianActivation.ent_failure
#print axioms GaussianActivation.ent_failure
#check GaussianActivation.EntPositive
#print axioms GaussianActivation.EntPositive
#check GaussianActivation.Positive.ent
#print axioms GaussianActivation.Positive.ent
#check GaussianActivation.ent_zero
#print axioms GaussianActivation.ent_zero

-- GaussianActivation.OneMode
#check GaussianActivation.mode_simple
#print axioms GaussianActivation.mode_simple
#check GaussianActivation.Gaussian.EB
#print axioms GaussianActivation.Gaussian.EB
#check GaussianActivation.Gaussian.eb_ppt
#print axioms GaussianActivation.Gaussian.eb_ppt
#check GaussianActivation.Gaussian.ppt_both
#print axioms GaussianActivation.Gaussian.ppt_both
#check GaussianActivation.Gaussian.one_mode
#print axioms GaussianActivation.Gaussian.one_mode

-- GaussianActivation.OneWayKey
#check GaussianActivation.OneWay.GaussianPPT.extension
#print axioms GaussianActivation.OneWay.GaussianPPT.extension
#check GaussianActivation.OneWay.GaussianPPT.finite_block
#print axioms GaussianActivation.OneWay.GaussianPPT.finite_block
#check GaussianActivation.OneWay.GaussianPPT.eventually_one
#print axioms GaussianActivation.OneWay.GaussianPPT.eventually_one
#check GaussianActivation.OneWay.GaussianPPT.one_way_zero
#print axioms GaussianActivation.OneWay.GaussianPPT.one_way_zero

-- GaussianActivation.OneWayRate
#check GaussianActivation.OneWay.Attains
#print axioms GaussianActivation.OneWay.Attains
#check GaussianActivation.OneWay.bitsPerCopy
#print axioms GaussianActivation.OneWay.bitsPerCopy
#check GaussianActivation.OneWay.Achieves
#print axioms GaussianActivation.OneWay.Achieves
#check GaussianActivation.OneWay.keyRate
#print axioms GaussianActivation.OneWay.keyRate
#check GaussianActivation.OneWay.Attains.bound
#print axioms GaussianActivation.OneWay.Attains.bound
#check GaussianActivation.OneWay.vanishing
#print axioms GaussianActivation.OneWay.vanishing
#check GaussianActivation.OneWay.zero_of_eventually_one
#print axioms GaussianActivation.OneWay.zero_of_eventually_one

-- GaussianActivation.Operational
#check GaussianActivation.Boson.photon
#print axioms GaussianActivation.Boson.photon
#check GaussianActivation.Boson.HasEnergy
#print axioms GaussianActivation.Boson.HasEnergy
#check GaussianActivation.Boson.Within
#print axioms GaussianActivation.Boson.Within
#check GaussianActivation.Boson.Block
#print axioms GaussianActivation.Boson.Block
#check GaussianActivation.Boson.Block.valid
#print axioms GaussianActivation.Boson.Block.valid
#check GaussianActivation.Boson.idle_twin
#print axioms GaussianActivation.Boson.idle_twin
#check GaussianActivation.Boson.Block.twin
#print axioms GaussianActivation.Boson.Block.twin
#check GaussianActivation.Boson.Budget
#print axioms GaussianActivation.Boson.Budget
#check GaussianActivation.Boson.QuantumCode
#print axioms GaussianActivation.Boson.QuantumCode
#check GaussianActivation.Boson.PrivateCode
#print axioms GaussianActivation.Boson.PrivateCode
#check GaussianActivation.Boson.Task
#print axioms GaussianActivation.Boson.Task
#check GaussianActivation.Boson.Rate
#print axioms GaussianActivation.Boson.Rate
#check GaussianActivation.Boson.FreeRate
#print axioms GaussianActivation.Boson.FreeRate
#check GaussianActivation.Boson.capacity
#print axioms GaussianActivation.Boson.capacity
#check GaussianActivation.Boson.Q
#print axioms GaussianActivation.Boson.Q
#check GaussianActivation.Boson.P
#print axioms GaussianActivation.Boson.P
#check GaussianActivation.Boson.capacity_pos
#print axioms GaussianActivation.Boson.capacity_pos
#check GaussianActivation.Boson.positive_dimension
#print axioms GaussianActivation.Boson.positive_dimension
#check GaussianActivation.Boson.Twin.no_transmission
#print axioms GaussianActivation.Boson.Twin.no_transmission
#check GaussianActivation.Boson.Twin.no_secret
#print axioms GaussianActivation.Boson.Twin.no_secret
#check GaussianActivation.Boson.Obstructed
#print axioms GaussianActivation.Boson.Obstructed
#check GaussianActivation.Boson.no_rate
#print axioms GaussianActivation.Boson.no_rate
#check GaussianActivation.Boson.Twin.zero
#print axioms GaussianActivation.Boson.Twin.zero

-- GaussianActivation.Outcome
#check GaussianActivation.Excitation.Outcome.improve
#print axioms GaussianActivation.Excitation.Outcome.improve
#check GaussianActivation.Excitation.Outcome.finish
#print axioms GaussianActivation.Excitation.Outcome.finish

-- GaussianActivation.PPTOverlap
#check GaussianActivation.Boson.re_off_diag
#print axioms GaussianActivation.Boson.re_off_diag
#check GaussianActivation.Boson.compatible_swap
#print axioms GaussianActivation.Boson.compatible_swap
#check GaussianActivation.Boson.swap_bound
#print axioms GaussianActivation.Boson.swap_bound
#check GaussianActivation.Boson.Twin.ppt_overlap
#print axioms GaussianActivation.Boson.Twin.ppt_overlap

-- GaussianActivation.Packets
#check GaussianActivation.Excitation.Packet
#print axioms GaussianActivation.Excitation.Packet
#check GaussianActivation.Excitation.Packet.source
#print axioms GaussianActivation.Excitation.Packet.source
#check GaussianActivation.Excitation.Packet.target
#print axioms GaussianActivation.Excitation.Packet.target
#check GaussianActivation.Excitation.Packet.obs
#print axioms GaussianActivation.Excitation.Packet.obs
#check GaussianActivation.Excitation.Packet.direct
#print axioms GaussianActivation.Excitation.Packet.direct
#check GaussianActivation.Excitation.Packet.extra
#print axioms GaussianActivation.Excitation.Packet.extra
#check GaussianActivation.Excitation.Packet.back
#print axioms GaussianActivation.Excitation.Packet.back
#check GaussianActivation.Excitation.Packet.residual
#print axioms GaussianActivation.Excitation.Packet.residual
#check GaussianActivation.Excitation.Packet.lowered
#print axioms GaussianActivation.Excitation.Packet.lowered
#check GaussianActivation.Excitation.Packet.rest
#print axioms GaussianActivation.Excitation.Packet.rest
#check GaussianActivation.Excitation.Packet.penalty
#print axioms GaussianActivation.Excitation.Packet.penalty
#check GaussianActivation.Excitation.Packet.errors
#print axioms GaussianActivation.Excitation.Packet.errors
#check GaussianActivation.Excitation.Packet.target_unit
#print axioms GaussianActivation.Excitation.Packet.target_unit
#check GaussianActivation.Excitation.Packet.lower_zero
#print axioms GaussianActivation.Excitation.Packet.lower_zero
#check GaussianActivation.Excitation.Packet.shift_right
#print axioms GaussianActivation.Excitation.Packet.shift_right
#check GaussianActivation.Excitation.Packet.cancel
#print axioms GaussianActivation.Excitation.Packet.cancel
#check GaussianActivation.Excitation.Packet.apply_range
#print axioms GaussianActivation.Excitation.Packet.apply_range
#check GaussianActivation.Excitation.Packet.expansion
#print axioms GaussianActivation.Excitation.Packet.expansion
#check GaussianActivation.Excitation.Packet.adjoint_action
#print axioms GaussianActivation.Excitation.Packet.adjoint_action
#check GaussianActivation.Excitation.Packet.adjoint_expansion
#print axioms GaussianActivation.Excitation.Packet.adjoint_expansion
#check GaussianActivation.Excitation.Packet.rest_zero
#print axioms GaussianActivation.Excitation.Packet.rest_zero
#check GaussianActivation.Excitation.Packet.leading
#print axioms GaussianActivation.Excitation.Packet.leading
#check GaussianActivation.Excitation.Packet.direct_norm
#print axioms GaussianActivation.Excitation.Packet.direct_norm

-- GaussianActivation.PhaseSpace
#check GaussianActivation.Boson.PositiveKernel.features
#print axioms GaussianActivation.Boson.PositiveKernel.features
#check GaussianActivation.Boson.Normal.bounded
#print axioms GaussianActivation.Boson.Normal.bounded
#check GaussianActivation.Boson.Receiver.Phase
#print axioms GaussianActivation.Boson.Receiver.Phase
#check GaussianActivation.Boson.Receiver.osc
#print axioms GaussianActivation.Boson.Receiver.osc
#check GaussianActivation.Boson.Receiver.size
#print axioms GaussianActivation.Boson.Receiver.size
#check GaussianActivation.Boson.Receiver.area
#print axioms GaussianActivation.Boson.Receiver.area
#check GaussianActivation.Boson.Receiver.cocycle
#print axioms GaussianActivation.Boson.Receiver.cocycle
#check GaussianActivation.Boson.Receiver.move
#print axioms GaussianActivation.Boson.Receiver.move
#check GaussianActivation.Boson.Receiver.weight
#print axioms GaussianActivation.Boson.Receiver.weight
#check GaussianActivation.Boson.Receiver.base
#print axioms GaussianActivation.Boson.Receiver.base
#check GaussianActivation.Boson.Receiver.normalizer
#print axioms GaussianActivation.Boson.Receiver.normalizer
#check GaussianActivation.Boson.Receiver.osc_mul
#print axioms GaussianActivation.Boson.Receiver.osc_mul
#check GaussianActivation.Boson.Receiver.osc_star
#print axioms GaussianActivation.Boson.Receiver.osc_star
#check GaussianActivation.Boson.Receiver.osc_norm
#print axioms GaussianActivation.Boson.Receiver.osc_norm
#check GaussianActivation.Boson.Receiver.osc_real
#print axioms GaussianActivation.Boson.Receiver.osc_real
#check GaussianActivation.Boson.Receiver.weight_norm
#print axioms GaussianActivation.Boson.Receiver.weight_norm
#check GaussianActivation.Boson.Receiver.cocycle_norm
#print axioms GaussianActivation.Boson.Receiver.cocycle_norm
#check GaussianActivation.Boson.Receiver.cocycle_zero
#print axioms GaussianActivation.Boson.Receiver.cocycle_zero
#check GaussianActivation.Boson.Receiver.cocycle_self
#print axioms GaussianActivation.Boson.Receiver.cocycle_self
#check GaussianActivation.Boson.Receiver.weight_cont
#print axioms GaussianActivation.Boson.Receiver.weight_cont
#check GaussianActivation.Boson.Receiver.base_cont
#print axioms GaussianActivation.Boson.Receiver.base_cont
#check GaussianActivation.Boson.Receiver.cocycle_cont
#print axioms GaussianActivation.Boson.Receiver.cocycle_cont
#check GaussianActivation.Boson.Receiver.base_integrable
#print axioms GaussianActivation.Boson.Receiver.base_integrable
#check GaussianActivation.Boson.Receiver.weight_integrable
#print axioms GaussianActivation.Boson.Receiver.weight_integrable
#check GaussianActivation.Boson.Receiver.normalizer_conj
#print axioms GaussianActivation.Boson.Receiver.normalizer_conj
#check GaussianActivation.Boson.Receiver.cancel
#print axioms GaussianActivation.Boson.Receiver.cancel
#check GaussianActivation.Boson.Receiver.window
#print axioms GaussianActivation.Boson.Receiver.window
#check GaussianActivation.Boson.Receiver.window_sep
#print axioms GaussianActivation.Boson.Receiver.window_sep
#check GaussianActivation.Boson.Receiver.window_eval
#print axioms GaussianActivation.Boson.Receiver.window_eval

-- GaussianActivation.Photon
#check GaussianActivation.Boson.slope_exp
#print axioms GaussianActivation.Boson.slope_exp
#check GaussianActivation.Boson.slope_square
#print axioms GaussianActivation.Boson.slope_square
#check GaussianActivation.Boson.gaussianLine
#print axioms GaussianActivation.Boson.gaussianLine
#check GaussianActivation.Boson.difference
#print axioms GaussianActivation.Boson.difference
#check GaussianActivation.Boson.difference_id
#print axioms GaussianActivation.Boson.difference_id
#check GaussianActivation.Boson.line_limit
#print axioms GaussianActivation.Boson.line_limit
#check GaussianActivation.Boson.HasEnergy.unique
#print axioms GaussianActivation.Boson.HasEnergy.unique
#check GaussianActivation.Boson.HasEnergy.scale
#print axioms GaussianActivation.Boson.HasEnergy.scale
#check GaussianActivation.Boson.HasEnergy.sum
#print axioms GaussianActivation.Boson.HasEnergy.sum
#check GaussianActivation.Boson.HasEnergy.prod
#print axioms GaussianActivation.Boson.HasEnergy.prod
#check GaussianActivation.Boson.energy_gaussian
#print axioms GaussianActivation.Boson.energy_gaussian

-- GaussianActivation.Physical
#check GaussianActivation.dotR
#print axioms GaussianActivation.dotR
#check GaussianActivation.dotR_self
#print axioms GaussianActivation.dotR_self
#check GaussianActivation.dotR_comm
#print axioms GaussianActivation.dotR_comm
#check GaussianActivation.act_fst
#print axioms GaussianActivation.act_fst
#check GaussianActivation.act_snd
#print axioms GaussianActivation.act_snd
#check GaussianActivation.act_zero
#print axioms GaussianActivation.act_zero
#check GaussianActivation.act_add
#print axioms GaussianActivation.act_add
#check GaussianActivation.act_sub
#print axioms GaussianActivation.act_sub
#check GaussianActivation.act_smul
#print axioms GaussianActivation.act_smul
#check GaussianActivation.dotR_act
#print axioms GaussianActivation.dotR_act
#check GaussianActivation.sq_act
#print axioms GaussianActivation.sq_act
#check GaussianActivation.sq_smul
#print axioms GaussianActivation.sq_smul
#check GaussianActivation.sq_nn
#print axioms GaussianActivation.sq_nn
#check GaussianActivation.sq_zero
#print axioms GaussianActivation.sq_zero
#check GaussianActivation.sq_dist
#print axioms GaussianActivation.sq_dist
#check GaussianActivation.sq_dist_comm
#print axioms GaussianActivation.sq_dist_comm
#check GaussianActivation.dotR_act_self
#print axioms GaussianActivation.dotR_act_self
#check GaussianActivation.act_comp
#print axioms GaussianActivation.act_comp
#check GaussianActivation.Fixed.Modes
#print axioms GaussianActivation.Fixed.Modes
#check GaussianActivation.Fixed.q
#print axioms GaussianActivation.Fixed.q
#check GaussianActivation.Fixed.p
#print axioms GaussianActivation.Fixed.p
#check GaussianActivation.Fixed.join
#print axioms GaussianActivation.Fixed.join
#check GaussianActivation.Fixed.q_join
#print axioms GaussianActivation.Fixed.q_join
#check GaussianActivation.Fixed.p_join
#print axioms GaussianActivation.Fixed.p_join
#check GaussianActivation.Fixed.eq_of_qp
#print axioms GaussianActivation.Fixed.eq_of_qp
#check GaussianActivation.Fixed.q_add
#print axioms GaussianActivation.Fixed.q_add
#check GaussianActivation.Fixed.p_add
#print axioms GaussianActivation.Fixed.p_add
#check GaussianActivation.Fixed.q_smul
#print axioms GaussianActivation.Fixed.q_smul
#check GaussianActivation.Fixed.p_smul
#print axioms GaussianActivation.Fixed.p_smul
#check GaussianActivation.Fixed.mode_re
#print axioms GaussianActivation.Fixed.mode_re
#check GaussianActivation.Fixed.mode_im
#print axioms GaussianActivation.Fixed.mode_im
#check GaussianActivation.Fixed.axes
#print axioms GaussianActivation.Fixed.axes
#check GaussianActivation.Fixed.q_axes
#print axioms GaussianActivation.Fixed.q_axes
#check GaussianActivation.Fixed.p_axes
#print axioms GaussianActivation.Fixed.p_axes
#check GaussianActivation.Fixed.kappa
#print axioms GaussianActivation.Fixed.kappa
#check GaussianActivation.Fixed.root
#print axioms GaussianActivation.Fixed.root
#check GaussianActivation.Fixed.envScale
#print axioms GaussianActivation.Fixed.envScale
#check GaussianActivation.Fixed.root_sq
#print axioms GaussianActivation.Fixed.root_sq
#check GaussianActivation.Fixed.envScale_sq
#print axioms GaussianActivation.Fixed.envScale_sq
#check GaussianActivation.Fixed.envScale_pos
#print axioms GaussianActivation.Fixed.envScale_pos
#check GaussianActivation.Fixed.gain
#print axioms GaussianActivation.Fixed.gain
#check GaussianActivation.Fixed.reservoir
#print axioms GaussianActivation.Fixed.reservoir
#check GaussianActivation.Fixed.envGain
#print axioms GaussianActivation.Fixed.envGain
#check GaussianActivation.Fixed.envReservoir
#print axioms GaussianActivation.Fixed.envReservoir
#check GaussianActivation.Fixed.H
#print axioms GaussianActivation.Fixed.H
#check GaussianActivation.Fixed.H_gain
#print axioms GaussianActivation.Fixed.H_gain
#check GaussianActivation.Fixed.reservoir_re
#print axioms GaussianActivation.Fixed.reservoir_re
#check GaussianActivation.Fixed.noise
#print axioms GaussianActivation.Fixed.noise
#check GaussianActivation.Fixed.reservoir_im
#print axioms GaussianActivation.Fixed.reservoir_im
#check GaussianActivation.Fixed.receiver_ccr
#print axioms GaussianActivation.Fixed.receiver_ccr
#check GaussianActivation.Fixed.environment_ccr
#print axioms GaussianActivation.Fixed.environment_ccr
#check GaussianActivation.Fixed.cross_ccr
#print axioms GaussianActivation.Fixed.cross_ccr
#check GaussianActivation.Fixed.cp
#print axioms GaussianActivation.Fixed.cp
#check GaussianActivation.Fixed.ppt
#print axioms GaussianActivation.Fixed.ppt
#check GaussianActivation.Fixed.nu
#print axioms GaussianActivation.Fixed.nu
#check GaussianActivation.Fixed.gamma
#print axioms GaussianActivation.Fixed.gamma
#check GaussianActivation.Fixed.nu_pos
#print axioms GaussianActivation.Fixed.nu_pos
#check GaussianActivation.Fixed.gamma_pos
#print axioms GaussianActivation.Fixed.gamma_pos
#check GaussianActivation.Fixed.pure
#print axioms GaussianActivation.Fixed.pure
#check GaussianActivation.Fixed.alpha_eq
#print axioms GaussianActivation.Fixed.alpha_eq
#check GaussianActivation.Fixed.az
#print axioms GaussianActivation.Fixed.az
#check GaussianActivation.Fixed.ratio_sq
#print axioms GaussianActivation.Fixed.ratio_sq
#check GaussianActivation.Fixed.nu_inv
#print axioms GaussianActivation.Fixed.nu_inv
#check GaussianActivation.Fixed.nu_sq
#print axioms GaussianActivation.Fixed.nu_sq
#check GaussianActivation.Fixed.local_variance
#print axioms GaussianActivation.Fixed.local_variance
#check GaussianActivation.Fixed.shift_relation
#print axioms GaussianActivation.Fixed.shift_relation
#check GaussianActivation.Fixed.shift_norm
#print axioms GaussianActivation.Fixed.shift_norm
#check GaussianActivation.Fixed.shift_scale
#print axioms GaussianActivation.Fixed.shift_scale
#check GaussianActivation.Fixed.overlap_scale
#print axioms GaussianActivation.Fixed.overlap_scale
#check GaussianActivation.Fixed.squeeze
#print axioms GaussianActivation.Fixed.squeeze
#check GaussianActivation.Fixed.squeeze_pos
#print axioms GaussianActivation.Fixed.squeeze_pos
#check GaussianActivation.Fixed.squeeze_sq
#print axioms GaussianActivation.Fixed.squeeze_sq
#check GaussianActivation.Fixed.cross_scale
#print axioms GaussianActivation.Fixed.cross_scale
#check GaussianActivation.Fixed.environmentRotation
#print axioms GaussianActivation.Fixed.environmentRotation
#check GaussianActivation.Fixed.orthogonal_rotation
#print axioms GaussianActivation.Fixed.orthogonal_rotation
#check GaussianActivation.Fixed.dual
#print axioms GaussianActivation.Fixed.dual
#check GaussianActivation.Fixed.dual_sq
#print axioms GaussianActivation.Fixed.dual_sq
#check GaussianActivation.Fixed.dual_dot
#print axioms GaussianActivation.Fixed.dual_dot
#check GaussianActivation.Fixed.localB
#print axioms GaussianActivation.Fixed.localB
#check GaussianActivation.Fixed.localE
#print axioms GaussianActivation.Fixed.localE
#check GaussianActivation.Fixed.local_positions
#print axioms GaussianActivation.Fixed.local_positions
#check GaussianActivation.Fixed.position
#print axioms GaussianActivation.Fixed.position
#check GaussianActivation.Fixed.covariance_B
#print axioms GaussianActivation.Fixed.covariance_B
#check GaussianActivation.Fixed.dot_scaled
#print axioms GaussianActivation.Fixed.dot_scaled
#check GaussianActivation.Fixed.covariance_E
#print axioms GaussianActivation.Fixed.covariance_E
#check GaussianActivation.Fixed.cross_vector
#print axioms GaussianActivation.Fixed.cross_vector
#check GaussianActivation.Fixed.covariance_BE
#print axioms GaussianActivation.Fixed.covariance_BE
#check GaussianActivation.Fixed.displacement
#print axioms GaussianActivation.Fixed.displacement
#check GaussianActivation.Fixed.wave
#print axioms GaussianActivation.Fixed.wave
#check GaussianActivation.Fixed.axis
#print axioms GaussianActivation.Fixed.axis
#check GaussianActivation.Fixed.complete_square
#print axioms GaussianActivation.Fixed.complete_square
#check GaussianActivation.Fixed.wave_integrable
#print axioms GaussianActivation.Fixed.wave_integrable
#check GaussianActivation.Fixed.wave_integral
#print axioms GaussianActivation.Fixed.wave_integral
#check GaussianActivation.Fixed.axis_psd
#print axioms GaussianActivation.Fixed.axis_psd
#check GaussianActivation.Fixed.planeWave
#print axioms GaussianActivation.Fixed.planeWave
#check GaussianActivation.Fixed.plane_psd
#print axioms GaussianActivation.Fixed.plane_psd
#check GaussianActivation.Fixed.width
#print axioms GaussianActivation.Fixed.width
#check GaussianActivation.Fixed.Packet
#print axioms GaussianActivation.Fixed.Packet
#check GaussianActivation.Fixed.packetGram
#print axioms GaussianActivation.Fixed.packetGram
#check GaussianActivation.Fixed.packet_psd
#print axioms GaussianActivation.Fixed.packet_psd
#check GaussianActivation.Fixed.dyadPacket
#print axioms GaussianActivation.Fixed.dyadPacket
#check GaussianActivation.Fixed.outputPacket
#print axioms GaussianActivation.Fixed.outputPacket
#check GaussianActivation.Fixed.coherent
#print axioms GaussianActivation.Fixed.coherent
#check GaussianActivation.Fixed.coherent_self
#print axioms GaussianActivation.Fixed.coherent_self
#check GaussianActivation.Fixed.coherent_pos
#print axioms GaussianActivation.Fixed.coherent_pos
#check GaussianActivation.Fixed.coherent_comm
#print axioms GaussianActivation.Fixed.coherent_comm
#check GaussianActivation.Fixed.dyad_gram
#print axioms GaussianActivation.Fixed.dyad_gram
#check GaussianActivation.Fixed.width_form
#print axioms GaussianActivation.Fixed.width_form
#check GaussianActivation.Fixed.same_plane
#print axioms GaussianActivation.Fixed.same_plane
#check GaussianActivation.Fixed.mixed_plane
#print axioms GaussianActivation.Fixed.mixed_plane
#check GaussianActivation.Fixed.q0
#print axioms GaussianActivation.Fixed.q0
#check GaussianActivation.Fixed.amp
#print axioms GaussianActivation.Fixed.amp
#check GaussianActivation.Fixed.env
#print axioms GaussianActivation.Fixed.env
#check GaussianActivation.Fixed.contracted
#print axioms GaussianActivation.Fixed.contracted
#check GaussianActivation.Fixed.inputOverlap
#print axioms GaussianActivation.Fixed.inputOverlap
#check GaussianActivation.Fixed.output_gram
#print axioms GaussianActivation.Fixed.output_gram
#check GaussianActivation.Fixed.photonEntry
#print axioms GaussianActivation.Fixed.photonEntry
#check GaussianActivation.Fixed.inputOverlap_self
#print axioms GaussianActivation.Fixed.inputOverlap_self
#check GaussianActivation.Fixed.photon_diag
#print axioms GaussianActivation.Fixed.photon_diag
#check GaussianActivation.Fixed.input
#print axioms GaussianActivation.Fixed.input
#check GaussianActivation.Fixed.energy
#print axioms GaussianActivation.Fixed.energy
#check GaussianActivation.Fixed.probes
#print axioms GaussianActivation.Fixed.probes
#check GaussianActivation.Fixed.input_pos
#print axioms GaussianActivation.Fixed.input_pos
#check GaussianActivation.Fixed.probes_pos
#print axioms GaussianActivation.Fixed.probes_pos
#check GaussianActivation.Fixed.residual
#print axioms GaussianActivation.Fixed.residual
#check GaussianActivation.Fixed.residual_identity
#print axioms GaussianActivation.Fixed.residual_identity
#check GaussianActivation.Fixed.lift_gram
#print axioms GaussianActivation.Fixed.lift_gram

-- GaussianActivation.PhysicalRead
#check GaussianActivation.Boson.Lab.pick
#print axioms GaussianActivation.Boson.Lab.pick
#check GaussianActivation.Boson.Lab.pick_value
#print axioms GaussianActivation.Boson.Lab.pick_value
#check GaussianActivation.Boson.Lab.some_entry
#print axioms GaussianActivation.Boson.Lab.some_entry
#check GaussianActivation.Boson.Lab.pick_zero
#print axioms GaussianActivation.Boson.Lab.pick_zero
#check GaussianActivation.Boson.Lab.flagged_eq
#print axioms GaussianActivation.Boson.Lab.flagged_eq
#check GaussianActivation.Boson.Lab.realize
#print axioms GaussianActivation.Boson.Lab.realize

-- GaussianActivation.PhysicalZero
#check GaussianActivation.Boson.axes
#print axioms GaussianActivation.Boson.axes
#check GaussianActivation.Boson.helper
#print axioms GaussianActivation.Boson.helper
#check GaussianActivation.Boson.helper_valid
#print axioms GaussianActivation.Boson.helper_valid
#check GaussianActivation.Boson.helper_twin
#print axioms GaussianActivation.Boson.helper_twin
#check GaussianActivation.Boson.process
#print axioms GaussianActivation.Boson.process
#check GaussianActivation.Boson.ZeroRates
#print axioms GaussianActivation.Boson.ZeroRates
#check GaussianActivation.Boson.helper_zero
#print axioms GaussianActivation.Boson.helper_zero
#check GaussianActivation.Boson.gaussian_zero
#print axioms GaussianActivation.Boson.gaussian_zero
#check GaussianActivation.Boson.fixed_zero
#print axioms GaussianActivation.Boson.fixed_zero
#check GaussianActivation.Boson.strip_zero
#print axioms GaussianActivation.Boson.strip_zero
#check GaussianActivation.Boson.upper_zero
#print axioms GaussianActivation.Boson.upper_zero

-- GaussianActivation.Placement
#check GaussianActivation.Boson.trivialDevice
#print axioms GaussianActivation.Boson.trivialDevice
#check GaussianActivation.Boson.trivial_choi
#print axioms GaussianActivation.Boson.trivial_choi
#check GaussianActivation.Boson.discard
#print axioms GaussianActivation.Boson.discard
#check GaussianActivation.Boson.HasVacuum
#print axioms GaussianActivation.Boson.HasVacuum
#check GaussianActivation.Boson.vacant
#print axioms GaussianActivation.Boson.vacant
#check GaussianActivation.Boson.empty_vacuum
#print axioms GaussianActivation.Boson.empty_vacuum
#check GaussianActivation.Boson.Gate.left
#print axioms GaussianActivation.Boson.Gate.left
#check GaussianActivation.Boson.Gate.right
#print axioms GaussianActivation.Boson.Gate.right
#check GaussianActivation.Boson.Placed
#print axioms GaussianActivation.Boson.Placed
#check GaussianActivation.Boson.Placed.tensor
#print axioms GaussianActivation.Boson.Placed.tensor
#check GaussianActivation.Boson.Placed.power
#print axioms GaussianActivation.Boson.Placed.power
#check GaussianActivation.Boson.Implements
#print axioms GaussianActivation.Boson.Implements
#check GaussianActivation.Boson.Implements.parallel
#print axioms GaussianActivation.Boson.Implements.parallel
#check GaussianActivation.Boson.Implements.place
#print axioms GaussianActivation.Boson.Implements.place

-- GaussianActivation.PrivateCode
#check GaussianActivation.Private.Kraus
#print axioms GaussianActivation.Private.Kraus
#check GaussianActivation.Private.serial
#print axioms GaussianActivation.Private.serial
#check GaussianActivation.Private.Kraus.pullback
#print axioms GaussianActivation.Private.Kraus.pullback
#check GaussianActivation.Private.Kraus.comp
#print axioms GaussianActivation.Private.Kraus.comp
#check GaussianActivation.Private.Kraus.positive
#print axioms GaussianActivation.Private.Kraus.positive
#check GaussianActivation.Private.Binary
#print axioms GaussianActivation.Private.Binary
#check GaussianActivation.Private.Side
#print axioms GaussianActivation.Private.Side
#check GaussianActivation.Private.Binary.pre
#print axioms GaussianActivation.Private.Binary.pre
#check GaussianActivation.Private.Binary.post
#print axioms GaussianActivation.Private.Binary.post
#check GaussianActivation.Private.Side.sandwich
#print axioms GaussianActivation.Private.Side.sandwich
#check GaussianActivation.Private.row
#print axioms GaussianActivation.Private.row
#check GaussianActivation.Private.pull_row
#print axioms GaussianActivation.Private.pull_row
#check GaussianActivation.Private.Effect
#print axioms GaussianActivation.Private.Effect
#check GaussianActivation.Private.Effect.transpose
#print axioms GaussianActivation.Private.Effect.transpose
#check GaussianActivation.Private.left_kron
#print axioms GaussianActivation.Private.left_kron
#check GaussianActivation.Private.right_kron
#print axioms GaussianActivation.Private.right_kron
#check GaussianActivation.Private.simulate
#print axioms GaussianActivation.Private.simulate
#check GaussianActivation.Private.entry
#print axioms GaussianActivation.Private.entry
#check GaussianActivation.Private.defect
#print axioms GaussianActivation.Private.defect
#check GaussianActivation.Private.prob
#print axioms GaussianActivation.Private.prob
#check GaussianActivation.Private.projector
#print axioms GaussianActivation.Private.projector
#check GaussianActivation.Private.Kraus.prob_bounds
#print axioms GaussianActivation.Private.Kraus.prob_bounds
#check GaussianActivation.Private.Kraus.separate
#print axioms GaussianActivation.Private.Kraus.separate
#check GaussianActivation.Private.Kraus.defect_nonneg
#print axioms GaussianActivation.Private.Kraus.defect_nonneg
#check GaussianActivation.Private.prob_one
#print axioms GaussianActivation.Private.prob_one
#check GaussianActivation.Private.entry_sub
#print axioms GaussianActivation.Private.entry_sub
#check GaussianActivation.Private.prob_sub
#print axioms GaussianActivation.Private.prob_sub
#check GaussianActivation.Private.defect_sub
#print axioms GaussianActivation.Private.defect_sub
#check GaussianActivation.Private.Binary.bounds
#print axioms GaussianActivation.Private.Binary.bounds
#check GaussianActivation.Private.hide
#print axioms GaussianActivation.Private.hide
#check GaussianActivation.Private.chance
#print axioms GaussianActivation.Private.chance
#check GaussianActivation.Private.Secret
#print axioms GaussianActivation.Private.Secret
#check GaussianActivation.Private.Correct
#print axioms GaussianActivation.Private.Correct
#check GaussianActivation.Private.Sends
#print axioms GaussianActivation.Private.Sends
#check GaussianActivation.Private.Achieves
#print axioms GaussianActivation.Private.Achieves
#check GaussianActivation.Private.Positive
#print axioms GaussianActivation.Private.Positive
#check GaussianActivation.Private.Free
#print axioms GaussianActivation.Private.Free
#check GaussianActivation.Private.Positive.free
#print axioms GaussianActivation.Private.Positive.free
#check GaussianActivation.Private.from_worst
#print axioms GaussianActivation.Private.from_worst

-- GaussianActivation.PrivateUniversal
#check GaussianActivation.Fixed.all_extend
#print axioms GaussianActivation.Fixed.all_extend
#check GaussianActivation.Fixed.private_zero
#print axioms GaussianActivation.Fixed.private_zero
#check GaussianActivation.Gaussian.private_obstruction
#print axioms GaussianActivation.Gaussian.private_obstruction
#check GaussianActivation.Gaussian.private_universal
#print axioms GaussianActivation.Gaussian.private_universal
#check GaussianActivation.Gaussian.private_free_iff
#print axioms GaussianActivation.Gaussian.private_free_iff
#check GaussianActivation.P
#print axioms GaussianActivation.P
#check GaussianActivation.Pfin
#print axioms GaussianActivation.Pfin
#check GaussianActivation.P_pos
#print axioms GaussianActivation.P_pos
#check GaussianActivation.Pfin_pos
#print axioms GaussianActivation.Pfin_pos
#check GaussianActivation.Pfin_zero
#print axioms GaussianActivation.Pfin_zero
#check GaussianActivation.Fixed.Pfin_zero
#print axioms GaussianActivation.Fixed.Pfin_zero
#check GaussianActivation.Gaussian.Pfin_zero
#print axioms GaussianActivation.Gaussian.Pfin_zero
#check GaussianActivation.universal_private_helper
#print axioms GaussianActivation.universal_private_helper
#check GaussianActivation.Phase.private_product_iff
#print axioms GaussianActivation.Phase.private_product_iff
#check GaussianActivation.Phase.private_past_upper
#print axioms GaussianActivation.Phase.private_past_upper
#check GaussianActivation.Private.Superactivation
#print axioms GaussianActivation.Private.Superactivation
#check GaussianActivation.private_strip
#print axioms GaussianActivation.private_strip
#check GaussianActivation.private_amplifier
#print axioms GaussianActivation.private_amplifier
#check GaussianActivation.private_additive
#print axioms GaussianActivation.private_additive
#check GaussianActivation.private_one_one
#print axioms GaussianActivation.private_one_one
#check GaussianActivation.private_two_two
#print axioms GaussianActivation.private_two_two
#check GaussianActivation.private_additive_sigma
#print axioms GaussianActivation.private_additive_sigma
#check GaussianActivation.private_sigma_lower
#print axioms GaussianActivation.private_sigma_lower
#check GaussianActivation.private_sigma_upper
#print axioms GaussianActivation.private_sigma_upper

-- GaussianActivation.PrivateZero
#check GaussianActivation.Private.no_code
#print axioms GaussianActivation.Private.no_code
#check GaussianActivation.Private.zero
#print axioms GaussianActivation.Private.zero
#check GaussianActivation.Private.private_of_quantum
#print axioms GaussianActivation.Private.private_of_quantum
#check GaussianActivation.Private.parallel_extension
#print axioms GaussianActivation.Private.parallel_extension
#check GaussianActivation.Gaussian.private_zero
#print axioms GaussianActivation.Gaussian.private_zero
#check GaussianActivation.Phase.private_zero
#print axioms GaussianActivation.Phase.private_zero
#check GaussianActivation.Gaussian.private_activate
#print axioms GaussianActivation.Gaussian.private_activate

-- GaussianActivation.ProbeBasis
#check GaussianActivation.WaveSpace.combine
#print axioms GaussianActivation.WaveSpace.combine
#check GaussianActivation.WaveSpace.combine_ip
#print axioms GaussianActivation.WaveSpace.combine_ip
#check GaussianActivation.WaveSpace.pair_combine
#print axioms GaussianActivation.WaveSpace.pair_combine
#check GaussianActivation.WaveSpace.select_combine
#print axioms GaussianActivation.WaveSpace.select_combine
#check GaussianActivation.WaveSpace.combine_gram
#print axioms GaussianActivation.WaveSpace.combine_gram
#check GaussianActivation.WaveSpace.combine_swap
#print axioms GaussianActivation.WaveSpace.combine_swap
#check GaussianActivation.WaveSpace.basisReal
#print axioms GaussianActivation.WaveSpace.basisReal
#check GaussianActivation.WaveSpace.basisConj
#print axioms GaussianActivation.WaveSpace.basisConj
#check GaussianActivation.WaveSpace.basisReal_on
#print axioms GaussianActivation.WaveSpace.basisReal_on
#check GaussianActivation.WaveSpace.basisConj_on
#print axioms GaussianActivation.WaveSpace.basisConj_on
#check GaussianActivation.WaveSpace.select_basis
#print axioms GaussianActivation.WaveSpace.select_basis
#check GaussianActivation.WaveSpace.select_transpose
#print axioms GaussianActivation.WaveSpace.select_transpose

-- GaussianActivation.ProbeValue
#check GaussianActivation.Boson.Lab.thermal_eq
#print axioms GaussianActivation.Boson.Lab.thermal_eq
#check GaussianActivation.Boson.Lab.sq_difference
#print axioms GaussianActivation.Boson.Lab.sq_difference
#check GaussianActivation.Boson.Lab.gap
#print axioms GaussianActivation.Boson.Lab.gap
#check GaussianActivation.Boson.Lab.coeff_sq
#print axioms GaussianActivation.Boson.Lab.coeff_sq
#check GaussianActivation.Boson.Lab.coeff_gap
#print axioms GaussianActivation.Boson.Lab.coeff_gap
#check GaussianActivation.Boson.Lab.env_eq
#print axioms GaussianActivation.Boson.Lab.env_eq
#check GaussianActivation.Boson.Lab.paral
#print axioms GaussianActivation.Boson.Lab.paral
#check GaussianActivation.Boson.Lab.bilinear
#print axioms GaussianActivation.Boson.Lab.bilinear
#check GaussianActivation.Boson.Lab.exponents
#print axioms GaussianActivation.Boson.Lab.exponents
#check GaussianActivation.Boson.Lab.integral_value
#print axioms GaussianActivation.Boson.Lab.integral_value

-- GaussianActivation.Projected
#check GaussianActivation.Boson.Receiver.Input
#print axioms GaussianActivation.Boson.Receiver.Input
#check GaussianActivation.Boson.Receiver.IsGram
#print axioms GaussianActivation.Boson.Receiver.IsGram
#check GaussianActivation.Boson.Receiver.Input.gram
#print axioms GaussianActivation.Boson.Receiver.Input.gram
#check GaussianActivation.Boson.Receiver.IsGram.const_norm
#print axioms GaussianActivation.Boson.Receiver.IsGram.const_norm
#check GaussianActivation.Boson.Receiver.IsGram.cont
#print axioms GaussianActivation.Boson.Receiver.IsGram.cont
#check GaussianActivation.Boson.Receiver.Input.bounded
#print axioms GaussianActivation.Boson.Receiver.Input.bounded
#check GaussianActivation.Boson.Receiver.projected
#print axioms GaussianActivation.Boson.Receiver.projected
#check GaussianActivation.Boson.Receiver.IsGram.integrable
#print axioms GaussianActivation.Boson.Receiver.IsGram.integrable
#check GaussianActivation.Boson.Receiver.integral_first
#print axioms GaussianActivation.Boson.Receiver.integral_first
#check GaussianActivation.Boson.Receiver.IsGram.mixed
#print axioms GaussianActivation.Boson.Receiver.IsGram.mixed
#check GaussianActivation.Boson.Receiver.IsGram.project
#print axioms GaussianActivation.Boson.Receiver.IsGram.project

-- GaussianActivation.Purification
#check GaussianActivation.Schmidt.continuous_of_kernel
#print axioms GaussianActivation.Schmidt.continuous_of_kernel
#check GaussianActivation.Schmidt.packet_mem
#print axioms GaussianActivation.Schmidt.packet_mem
#check GaussianActivation.Schmidt.realKet
#print axioms GaussianActivation.Schmidt.realKet
#check GaussianActivation.Schmidt.realKet_ae
#print axioms GaussianActivation.Schmidt.realKet_ae
#check GaussianActivation.Schmidt.realKet_gram
#print axioms GaussianActivation.Schmidt.realKet_gram
#check GaussianActivation.Schmidt.realKet_unit
#print axioms GaussianActivation.Schmidt.realKet_unit
#check GaussianActivation.Schmidt.realKet_continuous
#print axioms GaussianActivation.Schmidt.realKet_continuous
#check GaussianActivation.Schmidt.triple
#print axioms GaussianActivation.Schmidt.triple
#check GaussianActivation.Schmidt.triple_norm
#print axioms GaussianActivation.Schmidt.triple_norm
#check GaussianActivation.Schmidt.triple_inner
#print axioms GaussianActivation.Schmidt.triple_inner
#check GaussianActivation.Schmidt.triple_continuous
#print axioms GaussianActivation.Schmidt.triple_continuous
#check GaussianActivation.Schmidt.triple_mem
#print axioms GaussianActivation.Schmidt.triple_mem
#check GaussianActivation.Schmidt.sectionAt
#print axioms GaussianActivation.Schmidt.sectionAt
#check GaussianActivation.Schmidt.section_ae
#print axioms GaussianActivation.Schmidt.section_ae
#check GaussianActivation.Schmidt.section_inner
#print axioms GaussianActivation.Schmidt.section_inner
#check GaussianActivation.Schmidt.section_norm
#print axioms GaussianActivation.Schmidt.section_norm
#check GaussianActivation.Schmidt.section_continuous
#print axioms GaussianActivation.Schmidt.section_continuous
#check GaussianActivation.Schmidt.section_mem
#print axioms GaussianActivation.Schmidt.section_mem
#check GaussianActivation.Schmidt.state
#print axioms GaussianActivation.Schmidt.state
#check GaussianActivation.Schmidt.state_ae
#print axioms GaussianActivation.Schmidt.state_ae
#check GaussianActivation.Schmidt.state_gram
#print axioms GaussianActivation.Schmidt.state_gram
#check GaussianActivation.Schmidt.projected
#print axioms GaussianActivation.Schmidt.projected
#check GaussianActivation.Schmidt.triple_swap
#print axioms GaussianActivation.Schmidt.triple_swap
#check GaussianActivation.Schmidt.product_square
#print axioms GaussianActivation.Schmidt.product_square
#check GaussianActivation.Schmidt.basis_product
#print axioms GaussianActivation.Schmidt.basis_product
#check GaussianActivation.Schmidt.triple_L2
#print axioms GaussianActivation.Schmidt.triple_L2
#check GaussianActivation.Schmidt.test_integrable
#print axioms GaussianActivation.Schmidt.test_integrable
#check GaussianActivation.Schmidt.two_select
#print axioms GaussianActivation.Schmidt.two_select
#check GaussianActivation.Schmidt.exchange
#print axioms GaussianActivation.Schmidt.exchange
#check GaussianActivation.Schmidt.reverse_select
#print axioms GaussianActivation.Schmidt.reverse_select

-- GaussianActivation.ReadChannels
#check GaussianActivation.Boson.liftRead
#print axioms GaussianActivation.Boson.liftRead
#check GaussianActivation.Boson.Decoder
#print axioms GaussianActivation.Boson.Decoder
#check GaussianActivation.Boson.Normal.swap
#print axioms GaussianActivation.Boson.Normal.swap
#check GaussianActivation.Boson.Normal.assoc
#print axioms GaussianActivation.Boson.Normal.assoc
#check GaussianActivation.Boson.Normal.unit_left
#print axioms GaussianActivation.Boson.Normal.unit_left
#check GaussianActivation.Boson.Decoder.output
#print axioms GaussianActivation.Boson.Decoder.output
#check GaussianActivation.Boson.Decoder.pos
#print axioms GaussianActivation.Boson.Decoder.pos
#check GaussianActivation.Boson.Decoder.trace
#print axioms GaussianActivation.Boson.Decoder.trace
#check GaussianActivation.Boson.Decoder.tensor
#print axioms GaussianActivation.Boson.Decoder.tensor
#check GaussianActivation.Boson.Decoder.transpose
#print axioms GaussianActivation.Boson.Decoder.transpose
#check GaussianActivation.Boson.Decoder.first
#print axioms GaussianActivation.Boson.Decoder.first
#check GaussianActivation.Boson.Decoder.second
#print axioms GaussianActivation.Boson.Decoder.second
#check GaussianActivation.Boson.Decoder.twist
#print axioms GaussianActivation.Boson.Decoder.twist
#check GaussianActivation.Boson.Decoder.twisted
#print axioms GaussianActivation.Boson.Decoder.twisted
#check GaussianActivation.Boson.Twin.compatible
#print axioms GaussianActivation.Boson.Twin.compatible

-- GaussianActivation.ReadTests
#check GaussianActivation.Strength.Setup.ket
#print axioms GaussianActivation.Strength.Setup.ket
#check GaussianActivation.Strength.Setup.ket_unit
#print axioms GaussianActivation.Strength.Setup.ket_unit
#check GaussianActivation.Strength.Setup.probe_unit
#print axioms GaussianActivation.Strength.Setup.probe_unit
#check GaussianActivation.Strength.Setup.image_unit
#print axioms GaussianActivation.Strength.Setup.image_unit
#check GaussianActivation.Strength.Setup.image_eq
#print axioms GaussianActivation.Strength.Setup.image_eq
#check GaussianActivation.Strength.Setup.test
#print axioms GaussianActivation.Strength.Setup.test
#check GaussianActivation.Strength.Setup.test_star
#print axioms GaussianActivation.Strength.Setup.test_star
#check GaussianActivation.Strength.Setup.test_ev
#print axioms GaussianActivation.Strength.Setup.test_ev
#check GaussianActivation.Strength.Setup.test_norm
#print axioms GaussianActivation.Strength.Setup.test_norm
#check GaussianActivation.Strength.Setup.leading_ip
#print axioms GaussianActivation.Strength.Setup.leading_ip

-- GaussianActivation.ReadoutCP
#check GaussianActivation.Boson.Receiver.columnImage
#print axioms GaussianActivation.Boson.Receiver.columnImage
#check GaussianActivation.Boson.Receiver.component
#print axioms GaussianActivation.Boson.Receiver.component
#check GaussianActivation.Boson.Receiver.kept
#print axioms GaussianActivation.Boson.Receiver.kept
#check GaussianActivation.Boson.Receiver.lost
#print axioms GaussianActivation.Boson.Receiver.lost
#check GaussianActivation.Boson.Receiver.columns
#print axioms GaussianActivation.Boson.Receiver.columns
#check GaussianActivation.Boson.Receiver.component_mixed
#print axioms GaussianActivation.Boson.Receiver.component_mixed
#check GaussianActivation.Boson.Receiver.components
#print axioms GaussianActivation.Boson.Receiver.components
#check GaussianActivation.Boson.Receiver.kept_ip
#print axioms GaussianActivation.Boson.Receiver.kept_ip
#check GaussianActivation.Boson.Receiver.mixed
#print axioms GaussianActivation.Boson.Receiver.mixed
#check GaussianActivation.Boson.Receiver.lost_ip
#print axioms GaussianActivation.Boson.Receiver.lost_ip
#check GaussianActivation.Boson.Receiver.Input.psd
#print axioms GaussianActivation.Boson.Receiver.Input.psd

-- GaussianActivation.Realization
#check GaussianActivation.Strength.realize
#print axioms GaussianActivation.Strength.realize

-- GaussianActivation.Reference
#check GaussianActivation.Boson.Receiver.Chart
#print axioms GaussianActivation.Boson.Receiver.Chart
#check GaussianActivation.Boson.Receiver.Chart.zero
#print axioms GaussianActivation.Boson.Receiver.Chart.zero
#check GaussianActivation.Boson.Receiver.Chart.pull
#print axioms GaussianActivation.Boson.Receiver.Chart.pull
#check GaussianActivation.Boson.Receiver.Chart.test
#print axioms GaussianActivation.Boson.Receiver.Chart.test
#check GaussianActivation.Boson.Receiver.Chart.pos
#print axioms GaussianActivation.Boson.Receiver.Chart.pos
#check GaussianActivation.Boson.Receiver.Chart.read_cont
#print axioms GaussianActivation.Boson.Receiver.Chart.read_cont

-- GaussianActivation.ReflectCode
#check GaussianActivation.Boson.Related
#print axioms GaussianActivation.Boson.Related
#check GaussianActivation.Boson.Related.refl
#print axioms GaussianActivation.Boson.Related.refl
#check GaussianActivation.Boson.Related.symm
#print axioms GaussianActivation.Boson.Related.symm
#check GaussianActivation.Boson.Related.prod
#print axioms GaussianActivation.Boson.Related.prod
#check GaussianActivation.Boson.Related.blocks
#print axioms GaussianActivation.Boson.Related.blocks
#check GaussianActivation.Boson.Related.acted
#print axioms GaussianActivation.Boson.Related.acted
#check GaussianActivation.Boson.Related.split
#print axioms GaussianActivation.Boson.Related.split
#check GaussianActivation.Boson.Related.Stable
#print axioms GaussianActivation.Boson.Related.Stable
#check GaussianActivation.Boson.Related.quantum
#print axioms GaussianActivation.Boson.Related.quantum
#check GaussianActivation.Boson.Related.privateCode
#print axioms GaussianActivation.Boson.Related.privateCode

-- GaussianActivation.ReflectRate
#check GaussianActivation.Boson.Related.rate
#print axioms GaussianActivation.Boson.Related.rate
#check GaussianActivation.Boson.Related.freeRate
#print axioms GaussianActivation.Boson.Related.freeRate
#check GaussianActivation.Boson.Related.capacity_eq
#print axioms GaussianActivation.Boson.Related.capacity_eq
#check GaussianActivation.Boson.Related.same_budget
#print axioms GaussianActivation.Boson.Related.same_budget
#check GaussianActivation.Boson.Related.zeros
#print axioms GaussianActivation.Boson.Related.zeros

-- GaussianActivation.Reflection
#check GaussianActivation.Boson.Reflection
#print axioms GaussianActivation.Boson.Reflection
#check GaussianActivation.Boson.Reflection.zero
#print axioms GaussianActivation.Boson.Reflection.zero
#check GaussianActivation.Boson.Reflection.identity
#print axioms GaussianActivation.Boson.Reflection.identity
#check GaussianActivation.Boson.Reflection.prod
#print axioms GaussianActivation.Boson.Reflection.prod
#check GaussianActivation.Boson.Reflection.pull
#print axioms GaussianActivation.Boson.Reflection.pull
#check GaussianActivation.Boson.Reflection.pull_apply
#print axioms GaussianActivation.Boson.Reflection.pull_apply
#check GaussianActivation.Boson.Reflection.normal
#print axioms GaussianActivation.Boson.Reflection.normal
#check GaussianActivation.Boson.Reflection.photon_eq
#print axioms GaussianActivation.Boson.Reflection.photon_eq
#check GaussianActivation.Boson.Reflection.energy
#print axioms GaussianActivation.Boson.Reflection.energy
#check GaussianActivation.Boson.Reflection.budget
#print axioms GaussianActivation.Boson.Reflection.budget

-- GaussianActivation.Register
#check GaussianActivation.Boson.phaseWeight
#print axioms GaussianActivation.Boson.phaseWeight
#check GaussianActivation.Boson.weight_gram
#print axioms GaussianActivation.Boson.weight_gram
#check GaussianActivation.Boson.controlRead
#print axioms GaussianActivation.Boson.controlRead
#check GaussianActivation.Boson.register
#print axioms GaussianActivation.Boson.register
#check GaussianActivation.Boson.readWeyl
#print axioms GaussianActivation.Boson.readWeyl
#check GaussianActivation.Boson.ctrl_value
#print axioms GaussianActivation.Boson.ctrl_value
#check GaussianActivation.Boson.register_gram
#print axioms GaussianActivation.Boson.register_gram
#check GaussianActivation.Boson.Decoder.prepare_choi
#print axioms GaussianActivation.Boson.Decoder.prepare_choi
#check GaussianActivation.Boson.prepare_zero
#print axioms GaussianActivation.Boson.prepare_zero
#check GaussianActivation.Boson.implement_frame
#print axioms GaussianActivation.Boson.implement_frame
#check GaussianActivation.Boson.ordinary
#print axioms GaussianActivation.Boson.ordinary

-- GaussianActivation.RegisterBound
#check GaussianActivation.OneWay.selectEvent
#print axioms GaussianActivation.OneWay.selectEvent
#check GaussianActivation.OneWay.Observable.select
#print axioms GaussianActivation.OneWay.Observable.select
#check GaussianActivation.OneWay.Extends.guess
#print axioms GaussianActivation.OneWay.Extends.guess
#check GaussianActivation.OneWay.Extends.register_simulation
#print axioms GaussianActivation.OneWay.Extends.register_simulation
#check GaussianActivation.OneWay.Extends.register_bound
#print axioms GaussianActivation.OneWay.Extends.register_bound

-- GaussianActivation.RegisterDistance
#check GaussianActivation.OneWay.Register.zero
#print axioms GaussianActivation.OneWay.Register.zero
#check GaussianActivation.OneWay.Register.normalized
#print axioms GaussianActivation.OneWay.Register.normalized
#check GaussianActivation.OneWay.Register.alphabet
#print axioms GaussianActivation.OneWay.Register.alphabet
#check GaussianActivation.OneWay.Register.distance_nonneg
#print axioms GaussianActivation.OneWay.Register.distance_nonneg
#check GaussianActivation.OneWay.Register.distance_upper
#print axioms GaussianActivation.OneWay.Register.distance_upper
#check GaussianActivation.OneWay.Register.one_symbol
#print axioms GaussianActivation.OneWay.Register.one_symbol
#check GaussianActivation.OneWay.Register.disclosed
#print axioms GaussianActivation.OneWay.Register.disclosed

-- GaussianActivation.RegisterModels
#check GaussianActivation.OneWay.Source.integrable_observable
#print axioms GaussianActivation.OneWay.Source.integrable_observable
#check GaussianActivation.OneWay.Source.register
#print axioms GaussianActivation.OneWay.Source.register
#check GaussianActivation.OneWay.Source.register_success
#print axioms GaussianActivation.OneWay.Source.register_success
#check GaussianActivation.OneWay.Source.register_distance
#print axioms GaussianActivation.OneWay.Source.register_distance
#check GaussianActivation.OneWay.Branches.register
#print axioms GaussianActivation.OneWay.Branches.register
#check GaussianActivation.OneWay.Branches.register_success
#print axioms GaussianActivation.OneWay.Branches.register_success
#check GaussianActivation.OneWay.Branches.register_secret
#print axioms GaussianActivation.OneWay.Branches.register_secret

-- GaussianActivation.RegisterSupport
#check GaussianActivation.OneWay.Observable.along
#print axioms GaussianActivation.OneWay.Observable.along
#check GaussianActivation.OneWay.norm_along
#print axioms GaussianActivation.OneWay.norm_along
#check GaussianActivation.OneWay.Register.support_le_zero
#print axioms GaussianActivation.OneWay.Register.support_le_zero
#check GaussianActivation.OneWay.Register.support_eq
#print axioms GaussianActivation.OneWay.Register.support_eq

-- GaussianActivation.Regular
#check GaussianActivation.Boson.Regular
#print axioms GaussianActivation.Boson.Regular
#check GaussianActivation.Boson.Regular.inverse
#print axioms GaussianActivation.Boson.Regular.inverse
#check GaussianActivation.Boson.Regular.pairing
#print axioms GaussianActivation.Boson.Regular.pairing
#check GaussianActivation.Boson.Regular.normal
#print axioms GaussianActivation.Boson.Regular.normal
#check GaussianActivation.Boson.characteristicKernel
#print axioms GaussianActivation.Boson.characteristicKernel
#check GaussianActivation.Boson.Normal.positiveKernel
#print axioms GaussianActivation.Boson.Normal.positiveKernel
#check GaussianActivation.Boson.Law.translated
#print axioms GaussianActivation.Boson.Law.translated

-- GaussianActivation.Representation
#check GaussianActivation.Boson.Represented
#print axioms GaussianActivation.Boson.Represented
#check GaussianActivation.Boson.Normal.translation
#print axioms GaussianActivation.Boson.Normal.translation
#check GaussianActivation.Boson.Normal.represent
#print axioms GaussianActivation.Boson.Normal.represent
#check GaussianActivation.Boson.matrix_bochner
#print axioms GaussianActivation.Boson.matrix_bochner

-- GaussianActivation.SSYMatrix
#check GaussianActivation.SSY.X
#print axioms GaussianActivation.SSY.X
#check GaussianActivation.SSY.Y
#print axioms GaussianActivation.SSY.Y
#check GaussianActivation.SSY.phaseMatrix
#print axioms GaussianActivation.SSY.phaseMatrix
#check GaussianActivation.SSY.H1
#print axioms GaussianActivation.SSY.H1
#check GaussianActivation.SSY.matrix_equation
#print axioms GaussianActivation.SSY.matrix_equation
#check GaussianActivation.SSY.gain
#print axioms GaussianActivation.SSY.gain
#check GaussianActivation.SSY.channel
#print axioms GaussianActivation.SSY.channel
#check GaussianActivation.SSY.phaseShift
#print axioms GaussianActivation.SSY.phaseShift
#check GaussianActivation.SSY.shift₀
#print axioms GaussianActivation.SSY.shift₀
#check GaussianActivation.SSY.shift₁
#print axioms GaussianActivation.SSY.shift₁
#check GaussianActivation.SSY.involutive
#print axioms GaussianActivation.SSY.involutive
#check GaussianActivation.SSY.unitary
#print axioms GaussianActivation.SSY.unitary
#check GaussianActivation.SSY.q_phase
#print axioms GaussianActivation.SSY.q_phase
#check GaussianActivation.SSY.p_phase
#print axioms GaussianActivation.SSY.p_phase
#check GaussianActivation.SSY.gain_coords
#print axioms GaussianActivation.SSY.gain_coords
#check GaussianActivation.SSY.gain_phase
#print axioms GaussianActivation.SSY.gain_phase
#check GaussianActivation.SSY.noise
#print axioms GaussianActivation.SSY.noise
#check GaussianActivation.SSY.x_basis
#print axioms GaussianActivation.SSY.x_basis
#check GaussianActivation.SSY.y_basis
#print axioms GaussianActivation.SSY.y_basis
#check GaussianActivation.SSY.h_basis
#print axioms GaussianActivation.SSY.h_basis
#check GaussianActivation.SSY.cp
#print axioms GaussianActivation.SSY.cp
#check GaussianActivation.SSY.ppt
#print axioms GaussianActivation.SSY.ppt

-- GaussianActivation.SameCode
#check GaussianActivation.Boson.QuantumCode.to_private
#print axioms GaussianActivation.Boson.QuantumCode.to_private
#check GaussianActivation.Boson.Rate.private_of_quantum
#print axioms GaussianActivation.Boson.Rate.private_of_quantum
#check GaussianActivation.Boson.quantum_le_private
#print axioms GaussianActivation.Boson.quantum_le_private

-- GaussianActivation.Scalars
#check GaussianActivation.forward
#print axioms GaussianActivation.forward
#check GaussianActivation.reverseCost
#print axioms GaussianActivation.reverseCost
#check GaussianActivation.margin_identity
#print axioms GaussianActivation.margin_identity
#check GaussianActivation.gain_margin
#print axioms GaussianActivation.gain_margin
#check GaussianActivation.slack_exists
#print axioms GaussianActivation.slack_exists
#check GaussianActivation.terminal_margins
#print axioms GaussianActivation.terminal_margins
#check GaussianActivation.strict_test
#print axioms GaussianActivation.strict_test
#check GaussianActivation.reach_one
#print axioms GaussianActivation.reach_one
#check GaussianActivation.Point
#print axioms GaussianActivation.Point
#check GaussianActivation.sq
#print axioms GaussianActivation.sq
#check GaussianActivation.rot
#print axioms GaussianActivation.rot
#check GaussianActivation.act
#print axioms GaussianActivation.act
#check GaussianActivation.aim
#print axioms GaussianActivation.aim
#check GaussianActivation.signal
#print axioms GaussianActivation.signal
#check GaussianActivation.sampleX
#print axioms GaussianActivation.sampleX
#check GaussianActivation.sampleY
#print axioms GaussianActivation.sampleY
#check GaussianActivation.transfer
#print axioms GaussianActivation.transfer
#check GaussianActivation.Leg
#print axioms GaussianActivation.Leg
#check GaussianActivation.forwardCap
#print axioms GaussianActivation.forwardCap
#check GaussianActivation.reverseCap
#print axioms GaussianActivation.reverseCap
#check GaussianActivation.extra
#print axioms GaussianActivation.extra
#check GaussianActivation.bare
#print axioms GaussianActivation.bare
#check GaussianActivation.normal
#print axioms GaussianActivation.normal
#check GaussianActivation.cost
#print axioms GaussianActivation.cost
#check GaussianActivation.target
#print axioms GaussianActivation.target
#check GaussianActivation.edge
#print axioms GaussianActivation.edge
#check GaussianActivation.table_identity
#print axioms GaussianActivation.table_identity
#check GaussianActivation.table_continuous
#print axioms GaussianActivation.table_continuous
#check GaussianActivation.table_eventually
#print axioms GaussianActivation.table_eventually
#check GaussianActivation.scale
#print axioms GaussianActivation.scale
#check GaussianActivation.sq_gap
#print axioms GaussianActivation.sq_gap
#check GaussianActivation.scale_pos
#print axioms GaussianActivation.scale_pos
#check GaussianActivation.scale_cancel
#print axioms GaussianActivation.scale_cancel
#check GaussianActivation.smallOffset
#print axioms GaussianActivation.smallOffset
#check GaussianActivation.offsets_vanish
#print axioms GaussianActivation.offsets_vanish
#check GaussianActivation.offset_identity
#print axioms GaussianActivation.offset_identity
#check GaussianActivation.growth
#print axioms GaussianActivation.growth
#check GaussianActivation.growth_pos
#print axioms GaussianActivation.growth_pos
#check GaussianActivation.growth_mono
#print axioms GaussianActivation.growth_mono
#check GaussianActivation.growth_zero
#print axioms GaussianActivation.growth_zero
#check GaussianActivation.growth_add
#print axioms GaussianActivation.growth_add
#check GaussianActivation.growth_sq
#print axioms GaussianActivation.growth_sq
#check GaussianActivation.growth_absorb
#print axioms GaussianActivation.growth_absorb
#check GaussianActivation.growth_neg
#print axioms GaussianActivation.growth_neg
#check GaussianActivation.growth_small
#print axioms GaussianActivation.growth_small
#check GaussianActivation.mass
#print axioms GaussianActivation.mass
#check GaussianActivation.mass_pos
#print axioms GaussianActivation.mass_pos
#check GaussianActivation.mass_sq
#print axioms GaussianActivation.mass_sq
#check GaussianActivation.thermal
#print axioms GaussianActivation.thermal
#check GaussianActivation.ratio
#print axioms GaussianActivation.ratio
#check GaussianActivation.alpha
#print axioms GaussianActivation.alpha
#check GaussianActivation.shiftD
#print axioms GaussianActivation.shiftD
#check GaussianActivation.setting
#print axioms GaussianActivation.setting
#check GaussianActivation.thermal_range
#print axioms GaussianActivation.thermal_range
#check GaussianActivation.ratio_range
#print axioms GaussianActivation.ratio_range
#check GaussianActivation.thermal_zero
#print axioms GaussianActivation.thermal_zero
#check GaussianActivation.ratio_zero
#print axioms GaussianActivation.ratio_zero
#check GaussianActivation.setting_zero
#print axioms GaussianActivation.setting_zero
#check GaussianActivation.squeezing_limit
#print axioms GaussianActivation.squeezing_limit
#check GaussianActivation.choose_scale
#print axioms GaussianActivation.choose_scale
#check GaussianActivation.gain_ceilings
#print axioms GaussianActivation.gain_ceilings
#check GaussianActivation.end_ceilings
#print axioms GaussianActivation.end_ceilings
#check GaussianActivation.normalized_step
#print axioms GaussianActivation.normalized_step

-- GaussianActivation.Secrecy
#check GaussianActivation.Private.branch_bound
#print axioms GaussianActivation.Private.branch_bound
#check GaussianActivation.Private.binary_pair
#print axioms GaussianActivation.Private.binary_pair
#check GaussianActivation.Private.total_entry_le
#print axioms GaussianActivation.Private.total_entry_le
#check GaussianActivation.Private.defect_sum
#print axioms GaussianActivation.Private.defect_sum
#check GaussianActivation.Private.success_sum
#print axioms GaussianActivation.Private.success_sum
#check GaussianActivation.Private.side_secret
#print axioms GaussianActivation.Private.side_secret

-- GaussianActivation.Seed
#check GaussianActivation.Seed.Index
#print axioms GaussianActivation.Seed.Index
#check GaussianActivation.Seed.coeff
#print axioms GaussianActivation.Seed.coeff
#check GaussianActivation.Seed.coeff_sum
#print axioms GaussianActivation.Seed.coeff_sum
#check GaussianActivation.Seed.shifts
#print axioms GaussianActivation.Seed.shifts
#check GaussianActivation.Seed.value
#print axioms GaussianActivation.Seed.value
#check GaussianActivation.Seed.score
#print axioms GaussianActivation.Seed.score
#check GaussianActivation.Seed.value_at_zero
#print axioms GaussianActivation.Seed.value_at_zero
#check GaussianActivation.Seed.value_deriv
#print axioms GaussianActivation.Seed.value_deriv
#check GaussianActivation.Seed.slopeVal
#print axioms GaussianActivation.Seed.slopeVal
#check GaussianActivation.Seed.slope
#print axioms GaussianActivation.Seed.slope
#check GaussianActivation.Seed.scale_score
#print axioms GaussianActivation.Seed.scale_score
#check GaussianActivation.Seed.finite_directions
#print axioms GaussianActivation.Seed.finite_directions
#check GaussianActivation.Seed.Grid
#print axioms GaussianActivation.Seed.Grid
#check GaussianActivation.Seed.anchor
#print axioms GaussianActivation.Seed.anchor
#check GaussianActivation.Seed.anchor_inj
#print axioms GaussianActivation.Seed.anchor_inj
#check GaussianActivation.Seed.dest
#print axioms GaussianActivation.Seed.dest
#check GaussianActivation.Seed.amplitude
#print axioms GaussianActivation.Seed.amplitude
#check GaussianActivation.Seed.mass
#print axioms GaussianActivation.Seed.mass
#check GaussianActivation.Seed.fraction
#print axioms GaussianActivation.Seed.fraction
#check GaussianActivation.Seed.amp_sq
#print axioms GaussianActivation.Seed.amp_sq
#check GaussianActivation.Seed.amplitude_norm
#print axioms GaussianActivation.Seed.amplitude_norm
#check GaussianActivation.Seed.fraction_pos
#print axioms GaussianActivation.Seed.fraction_pos
#check GaussianActivation.Seed.grid_sum
#print axioms GaussianActivation.Seed.grid_sum
#check GaussianActivation.Seed.choose_grid
#print axioms GaussianActivation.Seed.choose_grid
#check GaussianActivation.Seed.coord
#print axioms GaussianActivation.Seed.coord
#check GaussianActivation.Seed.coord_dest
#print axioms GaussianActivation.Seed.coord_dest
#check GaussianActivation.Seed.weight
#print axioms GaussianActivation.Seed.weight
#check GaussianActivation.Seed.entry
#print axioms GaussianActivation.Seed.entry
#check GaussianActivation.Seed.slice_single
#print axioms GaussianActivation.Seed.slice_single
#check GaussianActivation.Seed.inner_single
#print axioms GaussianActivation.Seed.inner_single
#check GaussianActivation.Seed.sparse
#print axioms GaussianActivation.Seed.sparse
#check GaussianActivation.Seed.test_inner
#print axioms GaussianActivation.Seed.test_inner
#check GaussianActivation.Seed.slice_adds
#print axioms GaussianActivation.Seed.slice_adds
#check GaussianActivation.Seed.slice_sparse
#print axioms GaussianActivation.Seed.slice_sparse
#check GaussianActivation.Seed.test_sq
#print axioms GaussianActivation.Seed.test_sq
#check GaussianActivation.Seed.wt_pair
#print axioms GaussianActivation.Seed.wt_pair
#check GaussianActivation.Seed.wt_scale
#print axioms GaussianActivation.Seed.wt_scale
#check GaussianActivation.Seed.letters
#print axioms GaussianActivation.Seed.letters
#check GaussianActivation.Seed.letters_vac
#print axioms GaussianActivation.Seed.letters_vac
#check GaussianActivation.Seed.ctrl_vac
#print axioms GaussianActivation.Seed.ctrl_vac
#check GaussianActivation.Seed.ctrl_pull
#print axioms GaussianActivation.Seed.ctrl_pull
#check GaussianActivation.Seed.ctrl_zero
#print axioms GaussianActivation.Seed.ctrl_zero
#check GaussianActivation.Seed.letter_ip
#print axioms GaussianActivation.Seed.letter_ip
#check GaussianActivation.Seed.probes
#print axioms GaussianActivation.Seed.probes
#check GaussianActivation.Seed.grid_pair
#print axioms GaussianActivation.Seed.grid_pair
#check GaussianActivation.Seed.grid_entry
#print axioms GaussianActivation.Seed.grid_entry
#check GaussianActivation.Seed.trial
#print axioms GaussianActivation.Seed.trial
#check GaussianActivation.Seed.target
#print axioms GaussianActivation.Seed.target
#check GaussianActivation.Seed.trial_energy
#print axioms GaussianActivation.Seed.trial_energy
#check GaussianActivation.Seed.trial_entry
#print axioms GaussianActivation.Seed.trial_entry
#check GaussianActivation.Seed.target_energy
#print axioms GaussianActivation.Seed.target_energy
#check GaussianActivation.Seed.target_inner
#print axioms GaussianActivation.Seed.target_inner
#check GaussianActivation.Seed.ev_input_sum
#print axioms GaussianActivation.Seed.ev_input_sum
#check GaussianActivation.Seed.start
#print axioms GaussianActivation.Seed.start
#check GaussianActivation.Gaussian.seed
#print axioms GaussianActivation.Gaussian.seed

-- GaussianActivation.Separation
#check GaussianActivation.Short.Covers
#print axioms GaussianActivation.Short.Covers
#check GaussianActivation.Short.Covers.flip
#print axioms GaussianActivation.Short.Covers.flip
#check GaussianActivation.Short.scale_bound
#print axioms GaussianActivation.Short.scale_bound
#check GaussianActivation.Short.split
#print axioms GaussianActivation.Short.split

-- GaussianActivation.Shorting
#check GaussianActivation.Short.Symmetric
#print axioms GaussianActivation.Short.Symmetric
#check GaussianActivation.Short.Nonnegative
#print axioms GaussianActivation.Short.Nonnegative
#check GaussianActivation.Short.null
#print axioms GaussianActivation.Short.null
#check GaussianActivation.Short.short
#print axioms GaussianActivation.Short.short

-- GaussianActivation.Simulation
#check GaussianActivation.Form.Positive.null_im
#print axioms GaussianActivation.Form.Positive.null_im
#check GaussianActivation.Gaussian.G_re
#print axioms GaussianActivation.Gaussian.G_re
#check GaussianActivation.Gaussian.Gt_re
#print axioms GaussianActivation.Gaussian.Gt_re
#check GaussianActivation.Gaussian.G_im
#print axioms GaussianActivation.Gaussian.G_im
#check GaussianActivation.Gaussian.Gt_im
#print axioms GaussianActivation.Gaussian.Gt_im
#check GaussianActivation.Gaussian.noise_nn
#print axioms GaussianActivation.Gaussian.noise_nn
#check GaussianActivation.Gaussian.noise_null
#print axioms GaussianActivation.Gaussian.noise_null
#check GaussianActivation.Gaussian.noise_injective
#print axioms GaussianActivation.Gaussian.noise_injective
#check GaussianActivation.Gaussian.represent
#print axioms GaussianActivation.Gaussian.represent
#check GaussianActivation.Gaussian.transCross
#print axioms GaussianActivation.Gaussian.transCross
#check GaussianActivation.Gaussian.transCross_apply
#print axioms GaussianActivation.Gaussian.transCross_apply
#check GaussianActivation.Gaussian.cross_lower
#print axioms GaussianActivation.Gaussian.cross_lower
#check GaussianActivation.Gaussian.cross_imaginary
#print axioms GaussianActivation.Gaussian.cross_imaginary
#check GaussianActivation.Gaussian.cross_positive
#print axioms GaussianActivation.Gaussian.cross_positive
#check GaussianActivation.Gaussian.transpose_coupling
#print axioms GaussianActivation.Gaussian.transpose_coupling
#check GaussianActivation.Gaussian.transpose_extension
#print axioms GaussianActivation.Gaussian.transpose_extension

-- GaussianActivation.Simulator
#check GaussianActivation.Boson.Simulator
#print axioms GaussianActivation.Boson.Simulator
#check GaussianActivation.Boson.ip_ext
#print axioms GaussianActivation.Boson.ip_ext
#check GaussianActivation.Boson.retract
#print axioms GaussianActivation.Boson.retract
#check GaussianActivation.Boson.inner_retract
#print axioms GaussianActivation.Boson.inner_retract
#check GaussianActivation.Boson.retract_apply
#print axioms GaussianActivation.Boson.retract_apply
#check GaussianActivation.Boson.adjoint_intertwine
#print axioms GaussianActivation.Boson.adjoint_intertwine
#check GaussianActivation.Boson.compressTwin
#print axioms GaussianActivation.Boson.compressTwin
#check GaussianActivation.Boson.compressTwin_eval
#print axioms GaussianActivation.Boson.compressTwin_eval

-- GaussianActivation.SmithSmolinYard
#check GaussianActivation.Boson.twoModes
#print axioms GaussianActivation.Boson.twoModes
#check GaussianActivation.Boson.phase_axis_zero
#print axioms GaussianActivation.Boson.phase_axis_zero
#check GaussianActivation.Boson.phase_axis_one
#print axioms GaussianActivation.Boson.phase_axis_one
#check GaussianActivation.Boson.phase_scale
#print axioms GaussianActivation.Boson.phase_scale
#check GaussianActivation.Boson.phasePi
#print axioms GaussianActivation.Boson.phasePi
#check GaussianActivation.Boson.phasePi_photon
#print axioms GaussianActivation.Boson.phasePi_photon
#check GaussianActivation.Boson.smithSmolinYard
#print axioms GaussianActivation.Boson.smithSmolinYard
#check GaussianActivation.Boson.smithSmolinYard_valid
#print axioms GaussianActivation.Boson.smithSmolinYard_valid
#check GaussianActivation.Boson.smithSmolinYard_zero
#print axioms GaussianActivation.Boson.smithSmolinYard_zero
#check GaussianActivation.Boson.smithSmolinYard_phase
#print axioms GaussianActivation.Boson.smithSmolinYard_phase
#check GaussianActivation.Boson.smithSmolinYard_equation
#print axioms GaussianActivation.Boson.smithSmolinYard_equation
#check GaussianActivation.Boson.smithSmolinYard_same_budget
#print axioms GaussianActivation.Boson.smithSmolinYard_same_budget
#check GaussianActivation.Boson.same_budget_product
#print axioms GaussianActivation.Boson.same_budget_product
#check GaussianActivation.Boson.universal_smith_smolin_yard
#print axioms GaussianActivation.Boson.universal_smith_smolin_yard

-- GaussianActivation.StateCharacteristics
#check GaussianActivation.OneWay.PositiveState
#print axioms GaussianActivation.OneWay.PositiveState
#check GaussianActivation.OneWay.State
#print axioms GaussianActivation.OneWay.State
#check GaussianActivation.OneWay.Extends
#print axioms GaussianActivation.OneWay.Extends
#check GaussianActivation.OneWay.Extends.marginal
#print axioms GaussianActivation.OneWay.Extends.marginal
#check GaussianActivation.OneWay.Extends.transposed
#print axioms GaussianActivation.OneWay.Extends.transposed
#check GaussianActivation.OneWay.characteristic
#print axioms GaussianActivation.OneWay.characteristic
#check GaussianActivation.OneWay.gaussian_state
#print axioms GaussianActivation.OneWay.gaussian_state
#check GaussianActivation.OneWay.PPTState.pair
#print axioms GaussianActivation.OneWay.PPTState.pair
#check GaussianActivation.OneWay.PPTState.swap_pair
#print axioms GaussianActivation.OneWay.PPTState.swap_pair
#check GaussianActivation.OneWay.PPTState.triple
#print axioms GaussianActivation.OneWay.PPTState.triple
#check GaussianActivation.OneWay.PPTState.triple_left
#print axioms GaussianActivation.OneWay.PPTState.triple_left
#check GaussianActivation.OneWay.PPTState.triple_right
#print axioms GaussianActivation.OneWay.PPTState.triple_right
#check GaussianActivation.OneWay.PPTState.triple_phase
#print axioms GaussianActivation.OneWay.PPTState.triple_phase
#check GaussianActivation.OneWay.PPTState.extension
#print axioms GaussianActivation.OneWay.PPTState.extension
#check GaussianActivation.OneWay.PPTState.state
#print axioms GaussianActivation.OneWay.PPTState.state

-- GaussianActivation.StateExamples
#check GaussianActivation.OneWay.PPTState.thermalProduct
#print axioms GaussianActivation.OneWay.PPTState.thermalProduct

-- GaussianActivation.StateExtension
#check GaussianActivation.OneWay.PPTState.fold
#print axioms GaussianActivation.OneWay.PPTState.fold
#check GaussianActivation.OneWay.PPTState.joint
#print axioms GaussianActivation.OneWay.PPTState.joint
#check GaussianActivation.OneWay.PPTState.joint_entry
#print axioms GaussianActivation.OneWay.PPTState.joint_entry
#check GaussianActivation.OneWay.PPTState.joint_positive_of_coupled
#print axioms GaussianActivation.OneWay.PPTState.joint_positive_of_coupled
#check GaussianActivation.OneWay.PPTState.joint_positive
#print axioms GaussianActivation.OneWay.PPTState.joint_positive
#check GaussianActivation.OneWay.PPTState.joint_im
#print axioms GaussianActivation.OneWay.PPTState.joint_im
#check GaussianActivation.OneWay.PPTState.joint_left
#print axioms GaussianActivation.OneWay.PPTState.joint_left
#check GaussianActivation.OneWay.PPTState.joint_right
#print axioms GaussianActivation.OneWay.PPTState.joint_right

-- GaussianActivation.StateForms
#check GaussianActivation.OneWay.PPTState
#print axioms GaussianActivation.OneWay.PPTState
#check GaussianActivation.OneWay.finite_gram
#print axioms GaussianActivation.OneWay.finite_gram
#check GaussianActivation.OneWay.complexRange
#print axioms GaussianActivation.OneWay.complexRange
#check GaussianActivation.OneWay.projected
#print axioms GaussianActivation.OneWay.projected
#check GaussianActivation.OneWay.PPTState.swap
#print axioms GaussianActivation.OneWay.PPTState.swap

-- GaussianActivation.StateNecessity
#check GaussianActivation.OneWay.exponential_gram
#print axioms GaussianActivation.OneWay.exponential_gram
#check GaussianActivation.OneWay.uncertainty
#print axioms GaussianActivation.OneWay.uncertainty

-- GaussianActivation.StatePowers
#check GaussianActivation.OneWay.copies
#print axioms GaussianActivation.OneWay.copies
#check GaussianActivation.OneWay.copies_law
#print axioms GaussianActivation.OneWay.copies_law
#check GaussianActivation.OneWay.iid
#print axioms GaussianActivation.OneWay.iid
#check GaussianActivation.OneWay.iidJoint
#print axioms GaussianActivation.OneWay.iidJoint
#check GaussianActivation.OneWay.psd_finite_prod
#print axioms GaussianActivation.OneWay.psd_finite_prod
#check GaussianActivation.OneWay.Extends.copies
#print axioms GaussianActivation.OneWay.Extends.copies
#check GaussianActivation.OneWay.PPTState.block_extension
#print axioms GaussianActivation.OneWay.PPTState.block_extension
#check GaussianActivation.OneWay.PPTState.reverse_extension
#print axioms GaussianActivation.OneWay.PPTState.reverse_extension

-- GaussianActivation.StatePurification
#check GaussianActivation.OneWay.Purifies
#print axioms GaussianActivation.OneWay.Purifies
#check GaussianActivation.OneWay.State.purifies
#print axioms GaussianActivation.OneWay.State.purifies
#check GaussianActivation.OneWay.Purifies.state
#print axioms GaussianActivation.OneWay.Purifies.state
#check GaussianActivation.OneWay.gram
#print axioms GaussianActivation.OneWay.gram
#check GaussianActivation.OneWay.Purifies.embed
#print axioms GaussianActivation.OneWay.Purifies.embed
#check GaussianActivation.OneWay.outside
#print axioms GaussianActivation.OneWay.outside
#check GaussianActivation.OneWay.outside_apply
#print axioms GaussianActivation.OneWay.outside_apply
#check GaussianActivation.OneWay.outside_inner
#print axioms GaussianActivation.OneWay.outside_inner

-- GaussianActivation.StateShorting
#check GaussianActivation.OneWay.PPTState.receiver
#print axioms GaussianActivation.OneWay.PPTState.receiver
#check GaussianActivation.OneWay.PPTState.receiver_apply
#print axioms GaussianActivation.OneWay.PPTState.receiver_apply
#check GaussianActivation.OneWay.PPTState.receiver_im
#print axioms GaussianActivation.OneWay.PPTState.receiver_im
#check GaussianActivation.OneWay.PPTState.Shortens
#print axioms GaussianActivation.OneWay.PPTState.Shortens
#check GaussianActivation.OneWay.PPTState.shortens
#print axioms GaussianActivation.OneWay.PPTState.shortens
#check GaussianActivation.OneWay.PPTState.auxiliary
#print axioms GaussianActivation.OneWay.PPTState.auxiliary
#check GaussianActivation.OneWay.PPTState.auxiliary_Y
#print axioms GaussianActivation.OneWay.PPTState.auxiliary_Y
#check GaussianActivation.OneWay.PPTState.auxiliary_C
#print axioms GaussianActivation.OneWay.PPTState.auxiliary_C
#check GaussianActivation.OneWay.PPTState.cancelled
#print axioms GaussianActivation.OneWay.PPTState.cancelled
#check GaussianActivation.OneWay.PPTState.auxiliary_tests
#print axioms GaussianActivation.OneWay.PPTState.auxiliary_tests

-- GaussianActivation.StateSimulator
#check GaussianActivation.OneWay.inflate
#print axioms GaussianActivation.OneWay.inflate
#check GaussianActivation.OneWay.inflate_apply
#print axioms GaussianActivation.OneWay.inflate_apply
#check GaussianActivation.OneWay.regular_pair
#print axioms GaussianActivation.OneWay.regular_pair
#check GaussianActivation.OneWay.State.simulator
#print axioms GaussianActivation.OneWay.State.simulator

-- GaussianActivation.StateTests
#check GaussianActivation.OneWay.withCCR
#print axioms GaussianActivation.OneWay.withCCR
#check GaussianActivation.OneWay.withCCR_diag
#print axioms GaussianActivation.OneWay.withCCR_diag
#check GaussianActivation.OneWay.withCCR_im
#print axioms GaussianActivation.OneWay.withCCR_im
#check GaussianActivation.OneWay.GaussianPPT
#print axioms GaussianActivation.OneWay.GaussianPPT
#check GaussianActivation.OneWay.physical_test
#print axioms GaussianActivation.OneWay.physical_test
#check GaussianActivation.OneWay.transpose_test
#print axioms GaussianActivation.OneWay.transpose_test
#check GaussianActivation.OneWay.GaussianPPT.covariance
#print axioms GaussianActivation.OneWay.GaussianPPT.covariance
#check GaussianActivation.OneWay.gaussianPPT_iff
#print axioms GaussianActivation.OneWay.gaussianPPT_iff
#check GaussianActivation.OneWay.GaussianPPT.swap
#print axioms GaussianActivation.OneWay.GaussianPPT.swap

-- GaussianActivation.Stinespring
#check GaussianActivation.Boson.linear_of_ip
#print axioms GaussianActivation.Boson.linear_of_ip
#check GaussianActivation.Boson.Law.twist
#print axioms GaussianActivation.Boson.Law.twist
#check GaussianActivation.Boson.matrixInput
#print axioms GaussianActivation.Boson.matrixInput
#check GaussianActivation.Boson.Dilates
#print axioms GaussianActivation.Boson.Dilates
#check GaussianActivation.Boson.Minimal
#print axioms GaussianActivation.Boson.Minimal
#check GaussianActivation.Boson.stinespring
#print axioms GaussianActivation.Boson.stinespring

-- GaussianActivation.SumSquare
#check GaussianActivation.Excitation.g
#print axioms GaussianActivation.Excitation.g
#check GaussianActivation.Excitation.j
#print axioms GaussianActivation.Excitation.j
#check GaussianActivation.Excitation.h2
#print axioms GaussianActivation.Excitation.h2
#check GaussianActivation.Excitation.q2
#print axioms GaussianActivation.Excitation.q2
#check GaussianActivation.Excitation.exactSq
#print axioms GaussianActivation.Excitation.exactSq
#check GaussianActivation.Excitation.recursion
#print axioms GaussianActivation.Excitation.recursion
#check GaussianActivation.Excitation.factor
#print axioms GaussianActivation.Excitation.factor
#check GaussianActivation.Excitation.tailPart
#print axioms GaussianActivation.Excitation.tailPart
#check GaussianActivation.Excitation.headPart
#print axioms GaussianActivation.Excitation.headPart
#check GaussianActivation.Excitation.cross_sq
#print axioms GaussianActivation.Excitation.cross_sq
#check GaussianActivation.Excitation.addSq
#print axioms GaussianActivation.Excitation.addSq
#check GaussianActivation.Excitation.X_sq
#print axioms GaussianActivation.Excitation.X_sq
#check GaussianActivation.Excitation.tail_sq
#print axioms GaussianActivation.Excitation.tail_sq
#check GaussianActivation.Excitation.head_sq
#print axioms GaussianActivation.Excitation.head_sq
#check GaussianActivation.Excitation.sum_sq
#print axioms GaussianActivation.Excitation.sum_sq

-- GaussianActivation.Thermal
#check GaussianActivation.Strength.thermal
#print axioms GaussianActivation.Strength.thermal
#check GaussianActivation.Strength.z
#print axioms GaussianActivation.Strength.z
#check GaussianActivation.Strength.D
#print axioms GaussianActivation.Strength.D
#check GaussianActivation.Strength.setting
#print axioms GaussianActivation.Strength.setting
#check GaussianActivation.Strength.edge
#print axioms GaussianActivation.Strength.edge
#check GaussianActivation.Strength.thermal_range
#print axioms GaussianActivation.Strength.thermal_range
#check GaussianActivation.Strength.z_range
#print axioms GaussianActivation.Strength.z_range
#check GaussianActivation.Strength.thermal_zero
#print axioms GaussianActivation.Strength.thermal_zero
#check GaussianActivation.Strength.z_zero
#print axioms GaussianActivation.Strength.z_zero
#check GaussianActivation.Strength.setting_zero
#print axioms GaussianActivation.Strength.setting_zero
#check GaussianActivation.Strength.squeezing_limit
#print axioms GaussianActivation.Strength.squeezing_limit
#check GaussianActivation.Strength.z_sq
#print axioms GaussianActivation.Strength.z_sq
#check GaussianActivation.Strength.nu_inv
#print axioms GaussianActivation.Strength.nu_inv
#check GaussianActivation.Strength.nu_sq
#print axioms GaussianActivation.Strength.nu_sq
#check GaussianActivation.Strength.local_variance
#print axioms GaussianActivation.Strength.local_variance
#check GaussianActivation.Strength.shift_relation
#print axioms GaussianActivation.Strength.shift_relation
#check GaussianActivation.Strength.shift_norm
#print axioms GaussianActivation.Strength.shift_norm
#check GaussianActivation.Strength.shift_scale
#print axioms GaussianActivation.Strength.shift_scale
#check GaussianActivation.Strength.overlap
#print axioms GaussianActivation.Strength.overlap
#check GaussianActivation.Strength.overlap_scale
#print axioms GaussianActivation.Strength.overlap_scale
#check GaussianActivation.Strength.squeeze
#print axioms GaussianActivation.Strength.squeeze
#check GaussianActivation.Strength.squeeze_pos
#print axioms GaussianActivation.Strength.squeeze_pos
#check GaussianActivation.Strength.squeeze_sq
#print axioms GaussianActivation.Strength.squeeze_sq
#check GaussianActivation.Strength.squeeze_overlap
#print axioms GaussianActivation.Strength.squeeze_overlap

-- GaussianActivation.TranscriptMeasurability
#check GaussianActivation.OneWay.measurable_choice
#print axioms GaussianActivation.OneWay.measurable_choice
#check GaussianActivation.OneWay.measurable_eval
#print axioms GaussianActivation.OneWay.measurable_eval
#check GaussianActivation.OneWay.Effect.continuous
#print axioms GaussianActivation.OneWay.Effect.continuous
#check GaussianActivation.OneWay.direct
#print axioms GaussianActivation.OneWay.direct
#check GaussianActivation.OneWay.prob_continuous
#print axioms GaussianActivation.OneWay.prob_continuous
#check GaussianActivation.OneWay.Receiver
#print axioms GaussianActivation.OneWay.Receiver
#check GaussianActivation.OneWay.Test
#print axioms GaussianActivation.OneWay.Test
#check GaussianActivation.OneWay.Test.none
#print axioms GaussianActivation.OneWay.Test.none
#check GaussianActivation.OneWay.integral_unit
#print axioms GaussianActivation.OneWay.integral_unit

-- GaussianActivation.Transform
#check GaussianActivation.Boson.Lab.field
#print axioms GaussianActivation.Boson.Lab.field
#check GaussianActivation.Boson.Lab.separate
#print axioms GaussianActivation.Boson.Lab.separate
#check GaussianActivation.Boson.Lab.exponent
#print axioms GaussianActivation.Boson.Lab.exponent
#check GaussianActivation.Boson.Lab.complete_exp
#print axioms GaussianActivation.Boson.Lab.complete_exp
#check GaussianActivation.Boson.Lab.prefactor
#print axioms GaussianActivation.Boson.Lab.prefactor
#check GaussianActivation.Boson.Lab.integrate
#print axioms GaussianActivation.Boson.Lab.integrate
#check GaussianActivation.Boson.Lab.scaled_unit
#print axioms GaussianActivation.Boson.Lab.scaled_unit

-- GaussianActivation.Transport
#check GaussianActivation.Boson.assemble
#print axioms GaussianActivation.Boson.assemble
#check GaussianActivation.Boson.sum_blocks
#print axioms GaussianActivation.Boson.sum_blocks
#check GaussianActivation.Boson.Normal.assemble
#print axioms GaussianActivation.Boson.Normal.assemble
#check GaussianActivation.Boson.dualAction
#print axioms GaussianActivation.Boson.dualAction
#check GaussianActivation.Boson.dual_apply
#print axioms GaussianActivation.Boson.dual_apply
#check GaussianActivation.Boson.dual_kraus
#print axioms GaussianActivation.Boson.dual_kraus
#check GaussianActivation.Boson.dual_trace
#print axioms GaussianActivation.Boson.dual_trace
#check GaussianActivation.Boson.Decoder.post
#print axioms GaussianActivation.Boson.Decoder.post
#check GaussianActivation.Boson.Decoder.after
#print axioms GaussianActivation.Boson.Decoder.after
#check GaussianActivation.Boson.eval_encode
#print axioms GaussianActivation.Boson.eval_encode
#check GaussianActivation.Boson.evalRead
#print axioms GaussianActivation.Boson.evalRead
#check GaussianActivation.Boson.Decoder.before
#print axioms GaussianActivation.Boson.Decoder.before

-- GaussianActivation.Twin
#check GaussianActivation.Boson.orient
#print axioms GaussianActivation.Boson.orient
#check GaussianActivation.Boson.Twin
#print axioms GaussianActivation.Boson.Twin
#check GaussianActivation.Boson.shuffle
#print axioms GaussianActivation.Boson.shuffle
#check GaussianActivation.Boson.shuffle_phase
#print axioms GaussianActivation.Boson.shuffle_phase
#check GaussianActivation.Boson.Twin.prod
#print axioms GaussianActivation.Boson.Twin.prod

-- GaussianActivation.Uniform
#check GaussianActivation.Boson.vectorInput
#print axioms GaussianActivation.Boson.vectorInput
#check GaussianActivation.Boson.vector_energy
#print axioms GaussianActivation.Boson.vector_energy
#check GaussianActivation.Boson.UniformCode
#print axioms GaussianActivation.Boson.UniformCode
#check GaussianActivation.Boson.uniform_quantum
#print axioms GaussianActivation.Boson.uniform_quantum
#check GaussianActivation.Boson.Gate.uniform
#print axioms GaussianActivation.Boson.Gate.uniform
#check GaussianActivation.Boson.Implements.uniform
#print axioms GaussianActivation.Boson.Implements.uniform
#check GaussianActivation.Boson.Related.uniform
#print axioms GaussianActivation.Boson.Related.uniform
#check GaussianActivation.Boson.positive_uniform_quantum
#print axioms GaussianActivation.Boson.positive_uniform_quantum
#check GaussianActivation.Boson.universal_uniform
#print axioms GaussianActivation.Boson.universal_uniform
#check GaussianActivation.Boson.ssy_uniform
#print axioms GaussianActivation.Boson.ssy_uniform

-- GaussianActivation.Universal
#check GaussianActivation.Fixed.zero_ent
#print axioms GaussianActivation.Fixed.zero_ent
#check GaussianActivation.Gaussian.withHelper
#print axioms GaussianActivation.Gaussian.withHelper
#check GaussianActivation.Gaussian.witness
#print axioms GaussianActivation.Gaussian.witness
#check GaussianActivation.Gaussian.activate
#print axioms GaussianActivation.Gaussian.activate
#check GaussianActivation.Gaussian.obstruction
#print axioms GaussianActivation.Gaussian.obstruction
#check GaussianActivation.Gaussian.obstruction_ent
#print axioms GaussianActivation.Gaussian.obstruction_ent
#check GaussianActivation.Gaussian.universal
#print axioms GaussianActivation.Gaussian.universal
#check GaussianActivation.Gaussian.universal_ent
#print axioms GaussianActivation.Gaussian.universal_ent
#check GaussianActivation.Gaussian.universal_free
#print axioms GaussianActivation.Gaussian.universal_free
#check GaussianActivation.Gaussian.finite_modes
#print axioms GaussianActivation.Gaussian.finite_modes

-- GaussianActivation.WaveGram
#check GaussianActivation.Strength.outputPacket
#print axioms GaussianActivation.Strength.outputPacket
#check GaussianActivation.Strength.contracted
#print axioms GaussianActivation.Strength.contracted
#check GaussianActivation.Strength.output_gram
#print axioms GaussianActivation.Strength.output_gram

-- GaussianActivation.WaveIntegrals
#check GaussianActivation.Schmidt.bell2
#print axioms GaussianActivation.Schmidt.bell2
#check GaussianActivation.Schmidt.wave
#print axioms GaussianActivation.Schmidt.wave
#check GaussianActivation.Schmidt.bell2_split
#print axioms GaussianActivation.Schmidt.bell2_split
#check GaussianActivation.Schmidt.bell2_integrable
#print axioms GaussianActivation.Schmidt.bell2_integrable
#check GaussianActivation.Schmidt.bell2_integral
#print axioms GaussianActivation.Schmidt.bell2_integral
#check GaussianActivation.Schmidt.bell_product
#print axioms GaussianActivation.Schmidt.bell_product
#check GaussianActivation.Schmidt.wave_nonneg
#print axioms GaussianActivation.Schmidt.wave_nonneg
#check GaussianActivation.Schmidt.wave_continuous
#print axioms GaussianActivation.Schmidt.wave_continuous
#check GaussianActivation.Schmidt.wave_mul
#print axioms GaussianActivation.Schmidt.wave_mul
#check GaussianActivation.Schmidt.overlap_integrable
#print axioms GaussianActivation.Schmidt.overlap_integrable
#check GaussianActivation.Schmidt.overlap
#print axioms GaussianActivation.Schmidt.overlap
#check GaussianActivation.Schmidt.overlap_coherent
#print axioms GaussianActivation.Schmidt.overlap_coherent
#check GaussianActivation.Schmidt.wave_unit
#print axioms GaussianActivation.Schmidt.wave_unit
#check GaussianActivation.Schmidt.h
#print axioms GaussianActivation.Schmidt.h
#check GaussianActivation.Schmidt.kernel
#print axioms GaussianActivation.Schmidt.kernel
#check GaussianActivation.Schmidt.same_position
#print axioms GaussianActivation.Schmidt.same_position
#check GaussianActivation.Schmidt.length_diff
#print axioms GaussianActivation.Schmidt.length_diff
#check GaussianActivation.Schmidt.trace_formula
#print axioms GaussianActivation.Schmidt.trace_formula
#check GaussianActivation.Schmidt.trace_input
#print axioms GaussianActivation.Schmidt.trace_input
#check GaussianActivation.Schmidt.dens
#print axioms GaussianActivation.Schmidt.dens
#check GaussianActivation.Schmidt.square_affine
#print axioms GaussianActivation.Schmidt.square_affine
#check GaussianActivation.Schmidt.smooth
#print axioms GaussianActivation.Schmidt.smooth
#check GaussianActivation.Schmidt.smooth_twice
#print axioms GaussianActivation.Schmidt.smooth_twice
#check GaussianActivation.Schmidt.prec
#print axioms GaussianActivation.Schmidt.prec
#check GaussianActivation.Schmidt.middle
#print axioms GaussianActivation.Schmidt.middle
#check GaussianActivation.Schmidt.prec_pos
#print axioms GaussianActivation.Schmidt.prec_pos
#check GaussianActivation.Schmidt.weight
#print axioms GaussianActivation.Schmidt.weight
#check GaussianActivation.Schmidt.midpoint
#print axioms GaussianActivation.Schmidt.midpoint
#check GaussianActivation.Schmidt.weight_identity
#print axioms GaussianActivation.Schmidt.weight_identity
#check GaussianActivation.Schmidt.variance_identity
#print axioms GaussianActivation.Schmidt.variance_identity
#check GaussianActivation.Schmidt.probe_gram
#print axioms GaussianActivation.Schmidt.probe_gram

-- GaussianActivation.WaveProjection
#check GaussianActivation.WaveSpace.ON
#print axioms GaussianActivation.WaveSpace.ON
#check GaussianActivation.WaveSpace.discard
#print axioms GaussianActivation.WaveSpace.discard
#check GaussianActivation.WaveSpace.discard_eq
#print axioms GaussianActivation.WaveSpace.discard_eq
#check GaussianActivation.WaveSpace.discard_select
#print axioms GaussianActivation.WaveSpace.discard_select
#check GaussianActivation.WaveSpace.discard_ip
#print axioms GaussianActivation.WaveSpace.discard_ip
#check GaussianActivation.WaveSpace.split_ip
#print axioms GaussianActivation.WaveSpace.split_ip
#check GaussianActivation.WaveSpace.discard_lift
#print axioms GaussianActivation.WaveSpace.discard_lift
#check GaussianActivation.WaveSpace.lift_sum
#print axioms GaussianActivation.WaveSpace.lift_sum
#check GaussianActivation.WaveSpace.split_lift
#print axioms GaussianActivation.WaveSpace.split_lift

-- GaussianActivation.WaveSpace
#check GaussianActivation.WaveSpace.Vec
#print axioms GaussianActivation.WaveSpace.Vec
#check GaussianActivation.WaveSpace.Scalar
#print axioms GaussianActivation.WaveSpace.Scalar
#check GaussianActivation.WaveSpace.pair
#print axioms GaussianActivation.WaveSpace.pair
#check GaussianActivation.WaveSpace.pair_ae
#print axioms GaussianActivation.WaveSpace.pair_ae
#check GaussianActivation.WaveSpace.ip
#print axioms GaussianActivation.WaveSpace.ip
#check GaussianActivation.WaveSpace.pair_ip
#print axioms GaussianActivation.WaveSpace.pair_ip
#check GaussianActivation.WaveSpace.pair_norm
#print axioms GaussianActivation.WaveSpace.pair_norm
#check GaussianActivation.WaveSpace.includeAt
#print axioms GaussianActivation.WaveSpace.includeAt
#check GaussianActivation.WaveSpace.select
#print axioms GaussianActivation.WaveSpace.select
#check GaussianActivation.WaveSpace.select_ip
#print axioms GaussianActivation.WaveSpace.select_ip
#check GaussianActivation.WaveSpace.ip_select
#print axioms GaussianActivation.WaveSpace.ip_select
#check GaussianActivation.WaveSpace.select_pair
#print axioms GaussianActivation.WaveSpace.select_pair
#check GaussianActivation.WaveSpace.select_lift
#print axioms GaussianActivation.WaveSpace.select_lift
#check GaussianActivation.WaveSpace.select_eq
#print axioms GaussianActivation.WaveSpace.select_eq
#check GaussianActivation.WaveSpace.select_eq'
#print axioms GaussianActivation.WaveSpace.select_eq'
#check GaussianActivation.WaveSpace.select_ext
#print axioms GaussianActivation.WaveSpace.select_ext

-- GaussianActivation.WeylLaw
#check GaussianActivation.Boson.Law
#print axioms GaussianActivation.Boson.Law
#check GaussianActivation.Boson.modes_law
#print axioms GaussianActivation.Boson.modes_law
#check GaussianActivation.Boson.Law.prod
#print axioms GaussianActivation.Boson.Law.prod
#check GaussianActivation.Boson.Law.unit
#print axioms GaussianActivation.Boson.Law.unit
#check GaussianActivation.Boson.Block.law
#print axioms GaussianActivation.Boson.Block.law
#check GaussianActivation.Boson.Law.collapse
#print axioms GaussianActivation.Boson.Law.collapse
#check GaussianActivation.Boson.Law.right_zero
#print axioms GaussianActivation.Boson.Law.right_zero
#check GaussianActivation.Boson.Law.left_zero
#print axioms GaussianActivation.Boson.Law.left_zero
#check GaussianActivation.Boson.Law.subtract
#print axioms GaussianActivation.Boson.Law.subtract

-- GaussianActivation.Zoo
#check GaussianActivation.additiveNoise
#print axioms GaussianActivation.additiveNoise
#check GaussianActivation.scale_noise
#print axioms GaussianActivation.scale_noise
#check GaussianActivation.noise_lower_value
#print axioms GaussianActivation.noise_lower_value
#check GaussianActivation.noise_interval
#print axioms GaussianActivation.noise_interval
#check GaussianActivation.additive_sigma
#print axioms GaussianActivation.additive_sigma
#check GaussianActivation.sigma_lower
#print axioms GaussianActivation.sigma_lower
#check GaussianActivation.sigma_upper
#print axioms GaussianActivation.sigma_upper
#check GaussianActivation.entRate
#print axioms GaussianActivation.entRate
#check GaussianActivation.Q
#print axioms GaussianActivation.Q
#check GaussianActivation.Qfin
#print axioms GaussianActivation.Qfin
#check GaussianActivation.Q_pos
#print axioms GaussianActivation.Q_pos
#check GaussianActivation.Qfin_pos
#print axioms GaussianActivation.Qfin_pos
#check GaussianActivation.Qfin_zero
#print axioms GaussianActivation.Qfin_zero
#check GaussianActivation.Fixed.Qfin_zero
#print axioms GaussianActivation.Fixed.Qfin_zero
#check GaussianActivation.Phase.Qfin_zero
#print axioms GaussianActivation.Phase.Qfin_zero
#check GaussianActivation.universal_fixed_helper
#print axioms GaussianActivation.universal_fixed_helper
#check GaussianActivation.Zoo.M₄
#print axioms GaussianActivation.Zoo.M₄
#check GaussianActivation.Zoo.X
#print axioms GaussianActivation.Zoo.X
#check GaussianActivation.Zoo.Y
#print axioms GaussianActivation.Zoo.Y
#check GaussianActivation.Zoo.Ω
#print axioms GaussianActivation.Zoo.Ω
#check GaussianActivation.Zoo.basis
#print axioms GaussianActivation.Zoo.basis
#check GaussianActivation.Zoo.standard
#print axioms GaussianActivation.Zoo.standard
#check GaussianActivation.Zoo.standard_re
#print axioms GaussianActivation.Zoo.standard_re
#check GaussianActivation.Zoo.Y_symm
#print axioms GaussianActivation.Zoo.Y_symm
#check GaussianActivation.Zoo.Y_realizes
#print axioms GaussianActivation.Zoo.Y_realizes
#check GaussianActivation.Zoo.X_realizes
#print axioms GaussianActivation.Zoo.X_realizes
#check GaussianActivation.Zoo.pullback
#print axioms GaussianActivation.Zoo.pullback
#check GaussianActivation.Zoo.test
#print axioms GaussianActivation.Zoo.test
#check GaussianActivation.Zoo.eq_cp
#print axioms GaussianActivation.Zoo.eq_cp
#check GaussianActivation.Zoo.eq_ppt
#print axioms GaussianActivation.Zoo.eq_ppt
#check GaussianActivation.Zoo.tests
#print axioms GaussianActivation.Zoo.tests
#check GaussianActivation.Zoo.one_mode
#print axioms GaussianActivation.Zoo.one_mode
#check GaussianActivation.Zoo.answer
#print axioms GaussianActivation.Zoo.answer

-- GaussianActivation.ZooConditions
#check GaussianActivation.Zoo.gainAt
#print axioms GaussianActivation.Zoo.gainAt
#check GaussianActivation.Zoo.noiseAt
#print axioms GaussianActivation.Zoo.noiseAt
#check GaussianActivation.Zoo.hermitianTest
#print axioms GaussianActivation.Zoo.hermitianTest
#check GaussianActivation.Zoo.Conditions
#print axioms GaussianActivation.Zoo.Conditions
#check GaussianActivation.Zoo.conditions
#print axioms GaussianActivation.Zoo.conditions
#check GaussianActivation.Zoo.conditions_ssy
#print axioms GaussianActivation.Zoo.conditions_ssy
#check GaussianActivation.Zoo.conditions_all
#print axioms GaussianActivation.Zoo.conditions_all

-- GaussianActivation.ZooOperational
#check GaussianActivation.Boson.Qsup
#print axioms GaussianActivation.Boson.Qsup
#check GaussianActivation.Boson.Psup
#print axioms GaussianActivation.Boson.Psup
#check GaussianActivation.Boson.FiniteBudgetResult
#print axioms GaussianActivation.Boson.FiniteBudgetResult
#check GaussianActivation.Boson.ZeroRates.suprema
#print axioms GaussianActivation.Boson.ZeroRates.suprema
#check GaussianActivation.Boson.Superactivates.suprema
#print axioms GaussianActivation.Boson.Superactivates.suprema
#check GaussianActivation.Zoo.Partner
#print axioms GaussianActivation.Zoo.Partner
#check GaussianActivation.Zoo.partner
#print axioms GaussianActivation.Zoo.partner
#check GaussianActivation.Zoo.operational_all
#print axioms GaussianActivation.Zoo.operational_all
#check GaussianActivation.Zoo.operational_ssy
#print axioms GaussianActivation.Zoo.operational_ssy
