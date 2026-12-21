module

import GaussianActivationFull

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

-- GaussianActivationFull.CCR
#check GaussianActivation.Oscillator.gaussian
#print axioms GaussianActivation.Oscillator.gaussian
#check GaussianActivation.Oscillator.phase
#print axioms GaussianActivation.Oscillator.phase
#check GaussianActivation.Oscillator.phase_std
#print axioms GaussianActivation.Oscillator.phase_std
#check GaussianActivation.Oscillator.gaussian_zero
#print axioms GaussianActivation.Oscillator.gaussian_zero
#check GaussianActivation.Oscillator.gaussian_conj
#print axioms GaussianActivation.Oscillator.gaussian_conj
#check GaussianActivation.Oscillator.phase_norm
#print axioms GaussianActivation.Oscillator.phase_norm
#check GaussianActivation.Oscillator.quarter
#print axioms GaussianActivation.Oscillator.quarter
#check GaussianActivation.Oscillator.gaussian_integrable
#print axioms GaussianActivation.Oscillator.gaussian_integrable
#check GaussianActivation.Oscillator.mass
#print axioms GaussianActivation.Oscillator.mass
#check GaussianActivation.Oscillator.window
#print axioms GaussianActivation.Oscillator.window
#check GaussianActivation.Oscillator.kernel
#print axioms GaussianActivation.Oscillator.kernel
#check GaussianActivation.Oscillator.complete
#print axioms GaussianActivation.Oscillator.complete
#check GaussianActivation.Oscillator.kernel_int
#print axioms GaussianActivation.Oscillator.kernel_int
#check GaussianActivation.Oscillator.translate_swap
#print axioms GaussianActivation.Oscillator.translate_swap
#check GaussianActivation.Oscillator.sandwich
#print axioms GaussianActivation.Oscillator.sandwich
#check GaussianActivation.Oscillator.mass_conj
#print axioms GaussianActivation.Oscillator.mass_conj
#check GaussianActivation.Oscillator.mass_ne_zero
#print axioms GaussianActivation.Oscillator.mass_ne_zero
#check GaussianActivation.Oscillator.Chart
#print axioms GaussianActivation.Oscillator.Chart
#check GaussianActivation.Oscillator.standard
#print axioms GaussianActivation.Oscillator.standard
#check GaussianActivation.Oscillator.Chart.project
#print axioms GaussianActivation.Oscillator.Chart.project
#check GaussianActivation.Oscillator.Chart.integrable
#print axioms GaussianActivation.Oscillator.Chart.integrable
#check GaussianActivation.Oscillator.Chart.pairing
#print axioms GaussianActivation.Oscillator.Chart.pairing
#check GaussianActivation.Oscillator.Chart.integral_first
#print axioms GaussianActivation.Oscillator.Chart.integral_first
#check GaussianActivation.Oscillator.Chart.compression
#print axioms GaussianActivation.Oscillator.Chart.compression
#check GaussianActivation.Oscillator.Chart.projection
#print axioms GaussianActivation.Oscillator.Chart.projection
#check GaussianActivation.Oscillator.Chart.vacuum_pair
#print axioms GaussianActivation.Oscillator.Chart.vacuum_pair
#check GaussianActivation.Oscillator.Chart.boosted
#print axioms GaussianActivation.Oscillator.Chart.boosted
#check GaussianActivation.Oscillator.Chart.phase_fourier
#print axioms GaussianActivation.Oscillator.Chart.phase_fourier
#check GaussianActivation.Oscillator.Chart.total
#print axioms GaussianActivation.Oscillator.Chart.total
#check GaussianActivation.Oscillator.Chart.ground
#print axioms GaussianActivation.Oscillator.Chart.ground
#check GaussianActivation.Oscillator.Chart.ground_closed
#print axioms GaussianActivation.Oscillator.Chart.ground_closed
#check GaussianActivation.Oscillator.Chart.instCompleteSpaceSubtypeMemSubmoduleComplexGround
#print axioms GaussianActivation.Oscillator.Chart.instCompleteSpaceSubtypeMemSubmoduleComplexGround
#check GaussianActivation.Oscillator.Chart.symmetric
#print axioms GaussianActivation.Oscillator.Chart.symmetric
#check GaussianActivation.Oscillator.Chart.fixed
#print axioms GaussianActivation.Oscillator.Chart.fixed
#check GaussianActivation.Oscillator.Chart.projected_mem
#print axioms GaussianActivation.Oscillator.Chart.projected_mem
#check GaussianActivation.Oscillator.Chart.ground_gram
#print axioms GaussianActivation.Oscillator.Chart.ground_gram
#check GaussianActivation.Oscillator.Chart.vac
#print axioms GaussianActivation.Oscillator.Chart.vac
#check GaussianActivation.Oscillator.Chart.vacuum_normal
#print axioms GaussianActivation.Oscillator.Chart.vacuum_normal
#check GaussianActivation.Oscillator.Chart.gram
#print axioms GaussianActivation.Oscillator.Chart.gram
#check GaussianActivation.Oscillator.Chart.positive
#print axioms GaussianActivation.Oscillator.Chart.positive
#check GaussianActivation.Oscillator.Chart.Space
#print axioms GaussianActivation.Oscillator.Chart.Space
#check GaussianActivation.Oscillator.Chart.ket
#print axioms GaussianActivation.Oscillator.Chart.ket
#check GaussianActivation.Oscillator.Chart.ket_inner
#print axioms GaussianActivation.Oscillator.Chart.ket_inner
#check GaussianActivation.Oscillator.Chart.ket_self
#print axioms GaussianActivation.Oscillator.Chart.ket_self
#check GaussianActivation.Oscillator.Chart.by_kets
#print axioms GaussianActivation.Oscillator.Chart.by_kets
#check GaussianActivation.Oscillator.Chart.weyl
#print axioms GaussianActivation.Oscillator.Chart.weyl
#check GaussianActivation.Oscillator.Chart.generate
#print axioms GaussianActivation.Oscillator.Chart.generate
#check GaussianActivation.Oscillator.Chart.weyl_ket
#print axioms GaussianActivation.Oscillator.Chart.weyl_ket
#check GaussianActivation.Oscillator.Chart.vac_eval
#print axioms GaussianActivation.Oscillator.Chart.vac_eval
#check GaussianActivation.Oscillator.Chart.ext_kets
#print axioms GaussianActivation.Oscillator.Chart.ext_kets
#check GaussianActivation.Oscillator.Chart.eq_on_kets
#print axioms GaussianActivation.Oscillator.Chart.eq_on_kets
#check GaussianActivation.Oscillator.Chart.copy
#print axioms GaussianActivation.Oscillator.Chart.copy
#check GaussianActivation.Oscillator.Chart.separate
#print axioms GaussianActivation.Oscillator.Chart.separate
#check GaussianActivation.Oscillator.Chart.ground_unit
#print axioms GaussianActivation.Oscillator.Chart.ground_unit
#check GaussianActivation.Oscillator.Chart.ground_total
#print axioms GaussianActivation.Oscillator.Chart.ground_total
#check GaussianActivation.Oscillator.Chart.sum_copies
#print axioms GaussianActivation.Oscillator.Chart.sum_copies
#check GaussianActivation.Oscillator.Tensor
#print axioms GaussianActivation.Oscillator.Tensor
#check GaussianActivation.Oscillator.transfer_inner
#print axioms GaussianActivation.Oscillator.transfer_inner
#check GaussianActivation.Oscillator.weyl_adjoint
#print axioms GaussianActivation.Oscillator.weyl_adjoint
#check GaussianActivation.Oscillator.stone_von_neumann
#print axioms GaussianActivation.Oscillator.stone_von_neumann
#check GaussianActivation.Oscillator.Chart.vacuum_overlap
#print axioms GaussianActivation.Oscillator.Chart.vacuum_overlap
#check GaussianActivation.Oscillator.Chart.vacuum_fixed
#print axioms GaussianActivation.Oscillator.Chart.vacuum_fixed
#check GaussianActivation.Oscillator.Chart.vacuum_rank_one
#print axioms GaussianActivation.Oscillator.Chart.vacuum_rank_one
#check GaussianActivation.Oscillator.Chart.scalar_commutant
#print axioms GaussianActivation.Oscillator.Chart.scalar_commutant
#check GaussianActivation.Oscillator.Op
#print axioms GaussianActivation.Oscillator.Op
#check GaussianActivation.Oscillator.Tensor.ext
#print axioms GaussianActivation.Oscillator.Tensor.ext
#check GaussianActivation.Oscillator.Tensor.mapped
#print axioms GaussianActivation.Oscillator.Tensor.mapped
#check GaussianActivation.Oscillator.Tensor.amplify
#print axioms GaussianActivation.Oscillator.Tensor.amplify
#check GaussianActivation.Oscillator.Tensor.apply_amp
#print axioms GaussianActivation.Oscillator.Tensor.apply_amp
#check GaussianActivation.Oscillator.Tensor.single
#print axioms GaussianActivation.Oscillator.Tensor.single
#check GaussianActivation.Oscillator.Tensor.incl
#print axioms GaussianActivation.Oscillator.Tensor.incl
#check GaussianActivation.Oscillator.Tensor.coord
#print axioms GaussianActivation.Oscillator.Tensor.coord
#check GaussianActivation.Oscillator.Tensor.coord_apply
#print axioms GaussianActivation.Oscillator.Tensor.coord_apply
#check GaussianActivation.Oscillator.Tensor.incl_apply
#print axioms GaussianActivation.Oscillator.Tensor.incl_apply
#check GaussianActivation.Oscillator.Tensor.inner_sum
#print axioms GaussianActivation.Oscillator.Tensor.inner_sum
#check GaussianActivation.Oscillator.Tensor.norm_sum
#print axioms GaussianActivation.Oscillator.Tensor.norm_sum
#check GaussianActivation.Oscillator.Tensor.lifts
#print axioms GaussianActivation.Oscillator.Tensor.lifts
#check GaussianActivation.Oscillator.Tensor.lifts_apply
#print axioms GaussianActivation.Oscillator.Tensor.lifts_apply
#check GaussianActivation.Oscillator.Tensor.ext_single
#print axioms GaussianActivation.Oscillator.Tensor.ext_single
#check GaussianActivation.Oscillator.Tensor.one
#print axioms GaussianActivation.Oscillator.Tensor.one
#check GaussianActivation.Oscillator.Tensor.add
#print axioms GaussianActivation.Oscillator.Tensor.add
#check GaussianActivation.Oscillator.Tensor.scale
#print axioms GaussianActivation.Oscillator.Tensor.scale
#check GaussianActivation.Oscillator.Tensor.comp
#print axioms GaussianActivation.Oscillator.Tensor.comp
#check GaussianActivation.Oscillator.commutant_blocks
#print axioms GaussianActivation.Oscillator.commutant_blocks
#check GaussianActivation.Oscillator.commutant
#print axioms GaussianActivation.Oscillator.commutant
#check GaussianActivation.Oscillator.Orbit.annihilator
#print axioms GaussianActivation.Oscillator.Orbit.annihilator
#check GaussianActivation.Oscillator.Orbit.closed
#print axioms GaussianActivation.Oscillator.Orbit.closed
#check GaussianActivation.Oscillator.Orbit.stable
#print axioms GaussianActivation.Oscillator.Orbit.stable
#check GaussianActivation.Oscillator.Orbit.complete
#print axioms GaussianActivation.Oscillator.Orbit.complete
#check GaussianActivation.Oscillator.Orbit.intertwines
#print axioms GaussianActivation.Oscillator.Orbit.intertwines
#check GaussianActivation.Oscillator.separates
#print axioms GaussianActivation.Oscillator.separates

-- GaussianActivationFull.Trace
#check GaussianActivation.Oscillator.pair
#print axioms GaussianActivation.Oscillator.pair
#check GaussianActivation.Oscillator.pair_eval
#print axioms GaussianActivation.Oscillator.pair_eval
#check GaussianActivation.Oscillator.pair_one
#print axioms GaussianActivation.Oscillator.pair_one
#check GaussianActivation.Oscillator.pair_scale
#print axioms GaussianActivation.Oscillator.pair_scale
#check GaussianActivation.Oscillator.Tensor.mem
#print axioms GaussianActivation.Oscillator.Tensor.mem
#check GaussianActivation.Oscillator.Tensor.cat
#print axioms GaussianActivation.Oscillator.Tensor.cat
#check GaussianActivation.Oscillator.pair_cat
#print axioms GaussianActivation.Oscillator.pair_cat
#check GaussianActivation.Oscillator.Trace
#print axioms GaussianActivation.Oscillator.Trace
#check GaussianActivation.Oscillator.dyad
#print axioms GaussianActivation.Oscillator.dyad
#check GaussianActivation.Oscillator.expansion
#print axioms GaussianActivation.Oscillator.expansion
#check GaussianActivation.Oscillator.tr
#print axioms GaussianActivation.Oscillator.tr
#check GaussianActivation.Oscillator.tr_dyad
#print axioms GaussianActivation.Oscillator.tr_dyad
#check GaussianActivation.Oscillator.PositiveBlock
#print axioms GaussianActivation.Oscillator.PositiveBlock
#check GaussianActivation.Oscillator.Chart.symbol
#print axioms GaussianActivation.Oscillator.Chart.symbol
#check GaussianActivation.Oscillator.Chart.symbol_dyad
#print axioms GaussianActivation.Oscillator.Chart.symbol_dyad
#check GaussianActivation.Oscillator.Chart.symbol_zero
#print axioms GaussianActivation.Oscillator.Chart.symbol_zero
#check GaussianActivation.Oscillator.Chart.injective
#print axioms GaussianActivation.Oscillator.Chart.injective
#check GaussianActivation.Oscillator.Chart.symbols
#print axioms GaussianActivation.Oscillator.Chart.symbols
#check GaussianActivation.Oscillator.Chart.normal
#print axioms GaussianActivation.Oscillator.Chart.normal
#check GaussianActivation.Oscillator.matrix_trace_bochner
#print axioms GaussianActivation.Oscillator.matrix_trace_bochner
#check GaussianActivation.Oscillator.nuclear_sum
#print axioms GaussianActivation.Oscillator.nuclear_sum
#check GaussianActivation.Oscillator.realization
#print axioms GaussianActivation.Oscillator.realization
#check GaussianActivation.Oscillator.operator
#print axioms GaussianActivation.Oscillator.operator
#check GaussianActivation.Oscillator.matrix_element
#print axioms GaussianActivation.Oscillator.matrix_element
#check GaussianActivation.Oscillator.dyad_elements
#print axioms GaussianActivation.Oscillator.dyad_elements
#check GaussianActivation.Oscillator.positive_iff
#print axioms GaussianActivation.Oscillator.positive_iff
#check GaussianActivation.Oscillator.operator_positive
#print axioms GaussianActivation.Oscillator.operator_positive
#check GaussianActivation.Oscillator.parseval
#print axioms GaussianActivation.Oscillator.parseval
#check GaussianActivation.Oscillator.swap_sums
#print axioms GaussianActivation.Oscillator.swap_sums
#check GaussianActivation.Oscillator.coeff_sum
#print axioms GaussianActivation.Oscillator.coeff_sum
#check GaussianActivation.Oscillator.basis_pair
#print axioms GaussianActivation.Oscillator.basis_pair
#check GaussianActivation.Oscillator.left_product
#print axioms GaussianActivation.Oscillator.left_product
#check GaussianActivation.Oscillator.basis_trace
#print axioms GaussianActivation.Oscillator.basis_trace
#check GaussianActivation.Oscillator.operator_injective
#print axioms GaussianActivation.Oscillator.operator_injective
#check GaussianActivation.Oscillator.positive_kernel
#print axioms GaussianActivation.Oscillator.positive_kernel
#check GaussianActivation.Oscillator.ray_ext
#print axioms GaussianActivation.Oscillator.ray_ext
#check GaussianActivation.Oscillator.positive_factor
#print axioms GaussianActivation.Oscillator.positive_factor
#check GaussianActivation.Oscillator.FiniteTrace
#print axioms GaussianActivation.Oscillator.FiniteTrace
#check GaussianActivation.Oscillator.finite_trace
#print axioms GaussianActivation.Oscillator.finite_trace
#check GaussianActivation.Oscillator.adjoint_hilbert_schmidt
#print axioms GaussianActivation.Oscillator.adjoint_hilbert_schmidt
#check GaussianActivation.Oscillator.positive_trace_class
#print axioms GaussianActivation.Oscillator.positive_trace_class
#check GaussianActivation.Oscillator.Tensor.pack
#print axioms GaussianActivation.Oscillator.Tensor.pack
#check GaussianActivation.Oscillator.Tensor.pack_apply
#print axioms GaussianActivation.Oscillator.Tensor.pack_apply
#check GaussianActivation.Oscillator.Tensor.cut
#print axioms GaussianActivation.Oscillator.Tensor.cut
#check GaussianActivation.Oscillator.Tensor.cut_apply
#print axioms GaussianActivation.Oscillator.Tensor.cut_apply
#check GaussianActivation.Oscillator.Tensor.cut_pack
#print axioms GaussianActivation.Oscillator.Tensor.cut_pack
#check GaussianActivation.Oscillator.Tensor.pack_cut
#print axioms GaussianActivation.Oscillator.Tensor.pack_cut
#check GaussianActivation.Oscillator.Tensor.pack_inner
#print axioms GaussianActivation.Oscillator.Tensor.pack_inner
#check GaussianActivation.Oscillator.block_elements
#print axioms GaussianActivation.Oscillator.block_elements
#check GaussianActivation.Oscillator.Blocks
#print axioms GaussianActivation.Oscillator.Blocks
#check GaussianActivation.Oscillator.Blocks.unique
#print axioms GaussianActivation.Oscillator.Blocks.unique
#check GaussianActivation.Oscillator.Blocks.exists_columns
#print axioms GaussianActivation.Oscillator.Blocks.exists_columns
#check GaussianActivation.Oscillator.block_iff
#print axioms GaussianActivation.Oscillator.block_iff
#check GaussianActivation.Oscillator.block_trace
#print axioms GaussianActivation.Oscillator.block_trace
#check GaussianActivation.Oscillator.operator_bochner
#print axioms GaussianActivation.Oscillator.operator_bochner

-- GaussianActivationFull.Channels
#check GaussianActivation.Oscillator.dyad_add
#print axioms GaussianActivation.Oscillator.dyad_add
#check GaussianActivation.Oscillator.dyad_scale
#print axioms GaussianActivation.Oscillator.dyad_scale
#check GaussianActivation.Oscillator.dyad_zero
#print axioms GaussianActivation.Oscillator.dyad_zero
#check GaussianActivation.Oscillator.Readout
#print axioms GaussianActivation.Oscillator.Readout
#check GaussianActivation.Oscillator.Readout.array_pos
#print axioms GaussianActivation.Oscillator.Readout.array_pos
#check GaussianActivation.Oscillator.Readout.kernel
#print axioms GaussianActivation.Oscillator.Readout.kernel
#check GaussianActivation.Oscillator.Readout.bound
#print axioms GaussianActivation.Oscillator.Readout.bound
#check GaussianActivation.Oscillator.Readout.entry
#print axioms GaussianActivation.Oscillator.Readout.entry
#check GaussianActivation.Oscillator.continuousTests
#print axioms GaussianActivation.Oscillator.continuousTests
#check GaussianActivation.Oscillator.continuousTests_closed
#print axioms GaussianActivation.Oscillator.continuousTests_closed
#check GaussianActivation.Oscillator.readout_continuity
#print axioms GaussianActivation.Oscillator.readout_continuity
#check GaussianActivation.Oscillator.tagged
#print axioms GaussianActivation.Oscillator.tagged
#check GaussianActivation.Oscillator.tagged_normal
#print axioms GaussianActivation.Oscillator.tagged_normal
#check GaussianActivation.Oscillator.Agrees
#print axioms GaussianActivation.Oscillator.Agrees
#check GaussianActivation.Oscillator.retained_cp
#print axioms GaussianActivation.Oscillator.retained_cp
#check GaussianActivation.Oscillator.pure
#print axioms GaussianActivation.Oscillator.pure
#check GaussianActivation.Oscillator.pure_eval
#print axioms GaussianActivation.Oscillator.pure_eval
#check GaussianActivation.Oscillator.pure_tr
#print axioms GaussianActivation.Oscillator.pure_tr
#check GaussianActivation.Oscillator.Chart.vacuum
#print axioms GaussianActivation.Oscillator.Chart.vacuum
#check GaussianActivation.Oscillator.Chart.tr_vacuum
#print axioms GaussianActivation.Oscillator.Chart.tr_vacuum
#check GaussianActivation.Oscillator.traceMap
#print axioms GaussianActivation.Oscillator.traceMap
#check GaussianActivation.Oscillator.trace_retraction
#print axioms GaussianActivation.Oscillator.trace_retraction
#check GaussianActivation.Oscillator.decoder_of_readout
#print axioms GaussianActivation.Oscillator.decoder_of_readout
#check GaussianActivation.Oscillator.readout
#print axioms GaussianActivation.Oscillator.readout
#check GaussianActivation.Oscillator.readout_of_decoder
#print axioms GaussianActivation.Oscillator.readout_of_decoder
#check GaussianActivation.Oscillator.Encoder
#print axioms GaussianActivation.Oscillator.Encoder
#check GaussianActivation.Oscillator.units
#print axioms GaussianActivation.Oscillator.units
#check GaussianActivation.Oscillator.encoder_units
#print axioms GaussianActivation.Oscillator.encoder_units
#check GaussianActivation.Oscillator.encoder_tp
#print axioms GaussianActivation.Oscillator.encoder_tp
#check GaussianActivation.Oscillator.from_units
#print axioms GaussianActivation.Oscillator.from_units
#check GaussianActivation.Oscillator.units_apply
#print axioms GaussianActivation.Oscillator.units_apply
#check GaussianActivation.Oscillator.from_units_tp
#print axioms GaussianActivation.Oscillator.from_units_tp
#check GaussianActivation.Oscillator.symbols_iff
#print axioms GaussianActivation.Oscillator.symbols_iff
#check GaussianActivation.Oscillator.from_units_cp
#print axioms GaussianActivation.Oscillator.from_units_cp
#check GaussianActivation.Oscillator.encoder_equivalence
#print axioms GaussianActivation.Oscillator.encoder_equivalence
#check GaussianActivation.Oscillator.CP
#print axioms GaussianActivation.Oscillator.CP
#check GaussianActivation.Oscillator.Channel
#print axioms GaussianActivation.Oscillator.Channel
#check GaussianActivation.Oscillator.cp_all
#print axioms GaussianActivation.Oscillator.cp_all
#check GaussianActivation.Oscillator.IsAction
#print axioms GaussianActivation.Oscillator.IsAction
#check GaussianActivation.Oscillator.onFunctions
#print axioms GaussianActivation.Oscillator.onFunctions
#check GaussianActivation.Oscillator.mixed
#print axioms GaussianActivation.Oscillator.mixed
#check GaussianActivation.Oscillator.channel_exists
#print axioms GaussianActivation.Oscillator.channel_exists
#check GaussianActivation.Oscillator.Preserves
#print axioms GaussianActivation.Oscillator.Preserves
#check GaussianActivation.Oscillator.preserves_of_channel
#print axioms GaussianActivation.Oscillator.preserves_of_channel
#check GaussianActivation.Oscillator.residual
#print axioms GaussianActivation.Oscillator.residual
#check GaussianActivation.Oscillator.cancel
#print axioms GaussianActivation.Oscillator.cancel
#check GaussianActivation.Oscillator.residual_normal
#print axioms GaussianActivation.Oscillator.residual_normal
#check GaussianActivation.Oscillator.opposite
#print axioms GaussianActivation.Oscillator.opposite
#check GaussianActivation.Oscillator.cp_necessary
#print axioms GaussianActivation.Oscillator.cp_necessary
#check GaussianActivation.Oscillator.ppt_necessary
#print axioms GaussianActivation.Oscillator.ppt_necessary
#check GaussianActivation.Oscillator.ppt_valid
#print axioms GaussianActivation.Oscillator.ppt_valid
#check GaussianActivation.Oscillator.cp_iff_physical
#print axioms GaussianActivation.Oscillator.cp_iff_physical
#check GaussianActivation.Oscillator.mirror
#print axioms GaussianActivation.Oscillator.mirror
#check GaussianActivation.Oscillator.mirror_repr
#print axioms GaussianActivation.Oscillator.mirror_repr
#check GaussianActivation.Oscillator.mirror_inner
#print axioms GaussianActivation.Oscillator.mirror_inner
#check GaussianActivation.Oscillator.mirror_invol
#print axioms GaussianActivation.Oscillator.mirror_invol
#check GaussianActivation.Oscillator.mirror_norm
#print axioms GaussianActivation.Oscillator.mirror_norm
#check GaussianActivation.Oscillator.mirror_add
#print axioms GaussianActivation.Oscillator.mirror_add
#check GaussianActivation.Oscillator.mirror_scale
#print axioms GaussianActivation.Oscillator.mirror_scale
#check GaussianActivation.Oscillator.flip
#print axioms GaussianActivation.Oscillator.flip
#check GaussianActivation.Oscillator.flip_inner
#print axioms GaussianActivation.Oscillator.flip_inner
#check GaussianActivation.Oscillator.conjugates
#print axioms GaussianActivation.Oscillator.conjugates
#check GaussianActivation.Oscillator.conjugates_apply
#print axioms GaussianActivation.Oscillator.conjugates_apply
#check GaussianActivation.Oscillator.mirror_expect
#print axioms GaussianActivation.Oscillator.mirror_expect
#check GaussianActivation.Oscillator.transpose_exists
#print axioms GaussianActivation.Oscillator.transpose_exists
#check GaussianActivation.Oscillator.trans
#print axioms GaussianActivation.Oscillator.trans
#check GaussianActivation.Oscillator.trans_eval
#print axioms GaussianActivation.Oscillator.trans_eval
#check GaussianActivation.Oscillator.trans_dyad
#print axioms GaussianActivation.Oscillator.trans_dyad
#check GaussianActivation.Oscillator.trans_trans
#print axioms GaussianActivation.Oscillator.trans_trans
#check GaussianActivation.Oscillator.mirror_basis
#print axioms GaussianActivation.Oscillator.mirror_basis
#check GaussianActivation.Oscillator.trans_elements
#print axioms GaussianActivation.Oscillator.trans_elements
#check GaussianActivation.Oscillator.transpose_matrix
#print axioms GaussianActivation.Oscillator.transpose_matrix
#check GaussianActivation.Oscillator.trans_block
#print axioms GaussianActivation.Oscillator.trans_block
#check GaussianActivation.Oscillator.oppositeWeyl
#print axioms GaussianActivation.Oscillator.oppositeWeyl
#check GaussianActivation.Oscillator.opposite_expect
#print axioms GaussianActivation.Oscillator.opposite_expect
#check GaussianActivation.Oscillator.trans_cp
#print axioms GaussianActivation.Oscillator.trans_cp
#check GaussianActivation.Oscillator.ppt_iff_physical
#print axioms GaussianActivation.Oscillator.ppt_iff_physical
#check GaussianActivation.Oscillator.choiMatrix
#print axioms GaussianActivation.Oscillator.choiMatrix
#check GaussianActivation.Oscillator.maximallyEntangled
#print axioms GaussianActivation.Oscillator.maximallyEntangled
#check GaussianActivation.Oscillator.entanglementFidelity
#print axioms GaussianActivation.Oscillator.entanglementFidelity
#check GaussianActivation.Oscillator.entanglement_overlap
#print axioms GaussianActivation.Oscillator.entanglement_overlap
#check GaussianActivation.Oscillator.full_transpose
#print axioms GaussianActivation.Oscillator.full_transpose
#check GaussianActivation.Oscillator.fidelity_eq
#print axioms GaussianActivation.Oscillator.fidelity_eq

-- GaussianActivationFull.Dilation
#check GaussianActivation.Oscillator.Tensor.flat
#print axioms GaussianActivation.Oscillator.Tensor.flat
#check GaussianActivation.Oscillator.Tensor.flat_apply
#print axioms GaussianActivation.Oscillator.Tensor.flat_apply
#check GaussianActivation.Oscillator.Tensor.nest
#print axioms GaussianActivation.Oscillator.Tensor.nest
#check GaussianActivation.Oscillator.Tensor.nest_apply
#print axioms GaussianActivation.Oscillator.Tensor.nest_apply
#check GaussianActivation.Oscillator.Tensor.flat_nest
#print axioms GaussianActivation.Oscillator.Tensor.flat_nest
#check GaussianActivation.Oscillator.Tensor.nest_flat
#print axioms GaussianActivation.Oscillator.Tensor.nest_flat
#check GaussianActivation.Oscillator.Tensor.flat_inner
#print axioms GaussianActivation.Oscillator.Tensor.flat_inner
#check GaussianActivation.Oscillator.Tensor.flatten
#print axioms GaussianActivation.Oscillator.Tensor.flatten
#check GaussianActivation.Oscillator.Tensor.permute
#print axioms GaussianActivation.Oscillator.Tensor.permute
#check GaussianActivation.Oscillator.Tensor.permute_apply
#print axioms GaussianActivation.Oscillator.Tensor.permute_apply
#check GaussianActivation.Oscillator.Tensor.permute_inner
#print axioms GaussianActivation.Oscillator.Tensor.permute_inner
#check GaussianActivation.Oscillator.Tensor.swap
#print axioms GaussianActivation.Oscillator.Tensor.swap
#check GaussianActivation.Oscillator.Tensor.swap_apply
#print axioms GaussianActivation.Oscillator.Tensor.swap_apply
#check GaussianActivation.Oscillator.Tensor.swap_inner
#print axioms GaussianActivation.Oscillator.Tensor.swap_inner
#check GaussianActivation.Oscillator.flat_pair
#print axioms GaussianActivation.Oscillator.flat_pair
#check GaussianActivation.Oscillator.reduce_exists
#print axioms GaussianActivation.Oscillator.reduce_exists
#check GaussianActivation.Oscillator.reduce
#print axioms GaussianActivation.Oscillator.reduce
#check GaussianActivation.Oscillator.reduce_eval
#print axioms GaussianActivation.Oscillator.reduce_eval
#check GaussianActivation.Oscillator.reduce_dyad
#print axioms GaussianActivation.Oscillator.reduce_dyad
#check GaussianActivation.Oscillator.reduce_pure
#print axioms GaussianActivation.Oscillator.reduce_pure
#check GaussianActivation.Oscillator.partialTrace
#print axioms GaussianActivation.Oscillator.partialTrace
#check GaussianActivation.Oscillator.push_pair
#print axioms GaussianActivation.Oscillator.push_pair
#check GaussianActivation.Oscillator.push_exists
#print axioms GaussianActivation.Oscillator.push_exists
#check GaussianActivation.Oscillator.push
#print axioms GaussianActivation.Oscillator.push
#check GaussianActivation.Oscillator.push_eval
#print axioms GaussianActivation.Oscillator.push_eval
#check GaussianActivation.Oscillator.push_dyad
#print axioms GaussianActivation.Oscillator.push_dyad
#check GaussianActivation.Oscillator.push_pure
#print axioms GaussianActivation.Oscillator.push_pure
#check GaussianActivation.Oscillator.push_cp
#print axioms GaussianActivation.Oscillator.push_cp
#check GaussianActivation.Oscillator.isometric
#print axioms GaussianActivation.Oscillator.isometric
#check GaussianActivation.Oscillator.Tensor.rotate
#print axioms GaussianActivation.Oscillator.Tensor.rotate
#check GaussianActivation.Oscillator.Tensor.rotate_apply
#print axioms GaussianActivation.Oscillator.Tensor.rotate_apply
#check GaussianActivation.Oscillator.Tensor.act
#print axioms GaussianActivation.Oscillator.Tensor.act
#check GaussianActivation.Oscillator.Tensor.rotate_act
#print axioms GaussianActivation.Oscillator.Tensor.rotate_act
#check GaussianActivation.Oscillator.Tensor.act_inner
#print axioms GaussianActivation.Oscillator.Tensor.act_inner
#check GaussianActivation.Oscillator.Tensor.place
#print axioms GaussianActivation.Oscillator.Tensor.place
#check GaussianActivation.Oscillator.Tensor.place_apply
#print axioms GaussianActivation.Oscillator.Tensor.place_apply
#check GaussianActivation.Oscillator.Tensor.place_single
#print axioms GaussianActivation.Oscillator.Tensor.place_single
#check GaussianActivation.Oscillator.Tensor.rotate_place
#print axioms GaussianActivation.Oscillator.Tensor.rotate_place
#check GaussianActivation.Oscillator.Tensor.act_place
#print axioms GaussianActivation.Oscillator.Tensor.act_place
#check GaussianActivation.Oscillator.Tensor.act_incl
#print axioms GaussianActivation.Oscillator.Tensor.act_incl
#check GaussianActivation.Oscillator.Tensor.act_commutes
#print axioms GaussianActivation.Oscillator.Tensor.act_commutes
#check GaussianActivation.Oscillator.Effect
#print axioms GaussianActivation.Oscillator.Effect
#check GaussianActivation.Oscillator.effect_bounds
#print axioms GaussianActivation.Oscillator.effect_bounds
#check GaussianActivation.Oscillator.amplify_positive
#print axioms GaussianActivation.Oscillator.amplify_positive
#check GaussianActivation.Oscillator.act_positive
#print axioms GaussianActivation.Oscillator.act_positive
#check GaussianActivation.Oscillator.act_compl
#print axioms GaussianActivation.Oscillator.act_compl
#check GaussianActivation.Oscillator.compress
#print axioms GaussianActivation.Oscillator.compress
#check GaussianActivation.Oscillator.compress_inner
#print axioms GaussianActivation.Oscillator.compress_inner
#check GaussianActivation.Oscillator.Effect.pull
#print axioms GaussianActivation.Oscillator.Effect.pull
#check GaussianActivation.Oscillator.embedVac
#print axioms GaussianActivation.Oscillator.embedVac
#check GaussianActivation.Oscillator.embedVac_coeff
#print axioms GaussianActivation.Oscillator.embedVac_coeff
#check GaussianActivation.Oscillator.effect_on_ancilla
#print axioms GaussianActivation.Oscillator.effect_on_ancilla
#check GaussianActivation.Oscillator.serial
#print axioms GaussianActivation.Oscillator.serial
#check GaussianActivation.Oscillator.marginal
#print axioms GaussianActivation.Oscillator.marginal
#check GaussianActivation.Oscillator.complement
#print axioms GaussianActivation.Oscillator.complement
#check GaussianActivation.Oscillator.marginal_eval
#print axioms GaussianActivation.Oscillator.marginal_eval
#check GaussianActivation.Oscillator.complement_eval
#print axioms GaussianActivation.Oscillator.complement_eval
#check GaussianActivation.Oscillator.physical_dilation
#print axioms GaussianActivation.Oscillator.physical_dilation
#check GaussianActivation.Oscillator.minimal_dilation
#print axioms GaussianActivation.Oscillator.minimal_dilation
#check GaussianActivation.Oscillator.weighted_normal
#print axioms GaussianActivation.Oscillator.weighted_normal
#check GaussianActivation.Oscillator.testBranch
#print axioms GaussianActivation.Oscillator.testBranch
#check GaussianActivation.Oscillator.testBranch_pure
#print axioms GaussianActivation.Oscillator.testBranch_pure
#check GaussianActivation.Oscillator.testBranch_normal
#print axioms GaussianActivation.Oscillator.testBranch_normal
#check GaussianActivation.Oscillator.commutant_branch
#print axioms GaussianActivation.Oscillator.commutant_branch
#check GaussianActivation.Oscillator.environment_split
#print axioms GaussianActivation.Oscillator.environment_split
#check GaussianActivation.Oscillator.Tensor.mask
#print axioms GaussianActivation.Oscillator.Tensor.mask
#check GaussianActivation.Oscillator.Tensor.mask_eval
#print axioms GaussianActivation.Oscillator.Tensor.mask_eval
#check GaussianActivation.Oscillator.Tensor.mask_effect
#print axioms GaussianActivation.Oscillator.Tensor.mask_effect
#check GaussianActivation.Oscillator.Tensor.flag
#print axioms GaussianActivation.Oscillator.Tensor.flag
#check GaussianActivation.Oscillator.Tensor.flag_commutes
#print axioms GaussianActivation.Oscillator.Tensor.flag_commutes
#check GaussianActivation.Oscillator.Tensor.flag_cat
#print axioms GaussianActivation.Oscillator.Tensor.flag_cat
#check GaussianActivation.Oscillator.Tensor.cat_amp
#print axioms GaussianActivation.Oscillator.Tensor.cat_amp
#check GaussianActivation.Oscillator.Tensor.cat_inner
#print axioms GaussianActivation.Oscillator.Tensor.cat_inner
#check GaussianActivation.Oscillator.columns
#print axioms GaussianActivation.Oscillator.columns
#check GaussianActivation.Oscillator.purify_branch
#print axioms GaussianActivation.Oscillator.purify_branch
#check GaussianActivation.Oscillator.adjoint_intertwines
#print axioms GaussianActivation.Oscillator.adjoint_intertwines
#check GaussianActivation.Oscillator.sandwich_effect
#print axioms GaussianActivation.Oscillator.sandwich_effect
#check GaussianActivation.Oscillator.isometry_adjoint
#print axioms GaussianActivation.Oscillator.isometry_adjoint
#check GaussianActivation.Oscillator.adjoint_contraction
#print axioms GaussianActivation.Oscillator.adjoint_contraction
#check GaussianActivation.Oscillator.dilation_link
#print axioms GaussianActivation.Oscillator.dilation_link
#check GaussianActivation.Oscillator.transfer_effect
#print axioms GaussianActivation.Oscillator.transfer_effect
#check GaussianActivation.Oscillator.dyad_swap
#print axioms GaussianActivation.Oscillator.dyad_swap
#check GaussianActivation.Oscillator.dyad_add_left
#print axioms GaussianActivation.Oscillator.dyad_add_left
#check GaussianActivation.Oscillator.dyad_scale_left
#print axioms GaussianActivation.Oscillator.dyad_scale_left
#check GaussianActivation.Oscillator.incl_dyad
#print axioms GaussianActivation.Oscillator.incl_dyad
#check GaussianActivation.Oscillator.DyadBound
#print axioms GaussianActivation.Oscillator.DyadBound
#check GaussianActivation.Oscillator.DyadBound.right
#print axioms GaussianActivation.Oscillator.DyadBound.right
#check GaussianActivation.Oscillator.DyadBound.left
#print axioms GaussianActivation.Oscillator.DyadBound.left
#check GaussianActivation.Oscillator.trace_determination
#print axioms GaussianActivation.Oscillator.trace_determination
#check GaussianActivation.Oscillator.branch_bound
#print axioms GaussianActivation.Oscillator.branch_bound
#check GaussianActivation.Oscillator.branches_agree
#print axioms GaussianActivation.Oscillator.branches_agree
#check GaussianActivation.Oscillator.split_environment
#print axioms GaussianActivation.Oscillator.split_environment
#check GaussianActivation.Oscillator.Represents
#print axioms GaussianActivation.Oscillator.Represents
#check GaussianActivation.Oscillator.split_of_dominated
#print axioms GaussianActivation.Oscillator.split_of_dominated
#check GaussianActivation.Oscillator.dominated_extension
#print axioms GaussianActivation.Oscillator.dominated_extension
#check GaussianActivation.Oscillator.dominated_iff
#print axioms GaussianActivation.Oscillator.dominated_iff

-- GaussianActivationFull.Distance
#check GaussianActivation.Oscillator.Positive
#print axioms GaussianActivation.Oscillator.Positive
#check GaussianActivation.Oscillator.State
#print axioms GaussianActivation.Oscillator.State
#check GaussianActivation.Oscillator.Contractive
#print axioms GaussianActivation.Oscillator.Contractive
#check GaussianActivation.Oscillator.normTests
#print axioms GaussianActivation.Oscillator.normTests
#check GaussianActivation.Oscillator.traceNorm
#print axioms GaussianActivation.Oscillator.traceNorm
#check GaussianActivation.Oscillator.amp_contract
#print axioms GaussianActivation.Oscillator.amp_contract
#check GaussianActivation.Oscillator.dyad_bound
#print axioms GaussianActivation.Oscillator.dyad_bound
#check GaussianActivation.Oscillator.zero_test
#print axioms GaussianActivation.Oscillator.zero_test
#check GaussianActivation.Oscillator.normTests_bdd
#print axioms GaussianActivation.Oscillator.normTests_bdd
#check GaussianActivation.Oscillator.eval_le_traceNorm
#print axioms GaussianActivation.Oscillator.eval_le_traceNorm
#check GaussianActivation.Oscillator.traceNorm_nonneg
#print axioms GaussianActivation.Oscillator.traceNorm_nonneg
#check GaussianActivation.Oscillator.traceNorm_le
#print axioms GaussianActivation.Oscillator.traceNorm_le
#check GaussianActivation.Oscillator.traceNorm_dyad
#print axioms GaussianActivation.Oscillator.traceNorm_dyad
#check GaussianActivation.Oscillator.Positive.traceNorm_eq
#print axioms GaussianActivation.Oscillator.Positive.traceNorm_eq
#check GaussianActivation.Oscillator.abs_eval
#print axioms GaussianActivation.Oscillator.abs_eval
#check GaussianActivation.Oscillator.Hermitian
#print axioms GaussianActivation.Oscillator.Hermitian
#check GaussianActivation.Oscillator.Positive.hermitian
#print axioms GaussianActivation.Oscillator.Positive.hermitian
#check GaussianActivation.Oscillator.Channel.positive
#print axioms GaussianActivation.Oscillator.Channel.positive
#check GaussianActivation.Oscillator.effect_sq
#print axioms GaussianActivation.Oscillator.effect_sq
#check GaussianActivation.Oscillator.reflection_contracts
#print axioms GaussianActivation.Oscillator.reflection_contracts
#check GaussianActivation.Oscillator.binaryOf
#print axioms GaussianActivation.Oscillator.binaryOf
#check GaussianActivation.Oscillator.binary_form
#print axioms GaussianActivation.Oscillator.binary_form
#check GaussianActivation.Oscillator.is_effect
#print axioms GaussianActivation.Oscillator.is_effect
#check GaussianActivation.Oscillator.half_traceNorm_iff
#print axioms GaussianActivation.Oscillator.half_traceNorm_iff
#check GaussianActivation.Oscillator.independent_tests
#print axioms GaussianActivation.Oscillator.independent_tests
#check GaussianActivation.Oscillator.zeroEffect
#print axioms GaussianActivation.Oscillator.zeroEffect
#check GaussianActivation.Oscillator.eval_sum
#print axioms GaussianActivation.Oscillator.eval_sum
#check GaussianActivation.Oscillator.eval_sub
#print axioms GaussianActivation.Oscillator.eval_sub
#check GaussianActivation.Oscillator.eval_smul
#print axioms GaussianActivation.Oscillator.eval_smul
#check GaussianActivation.Oscillator.average
#print axioms GaussianActivation.Oscillator.average
#check GaussianActivation.Oscillator.secrecyError
#print axioms GaussianActivation.Oscillator.secrecyError
#check GaussianActivation.Oscillator.average_tr
#print axioms GaussianActivation.Oscillator.average_tr
#check GaussianActivation.Oscillator.average_hermitian
#print axioms GaussianActivation.Oscillator.average_hermitian
#check GaussianActivation.Oscillator.average_sum
#print axioms GaussianActivation.Oscillator.average_sum
#check GaussianActivation.Oscillator.security_tests
#print axioms GaussianActivation.Oscillator.security_tests
#check GaussianActivation.Oscillator.secrecy_iff
#print axioms GaussianActivation.Oscillator.secrecy_iff
#check GaussianActivation.Oscillator.Quantum
#print axioms GaussianActivation.Oscillator.Quantum
#check GaussianActivation.Oscillator.Private
#print axioms GaussianActivation.Oscillator.Private
#check GaussianActivation.Oscillator.symbolBudget
#print axioms GaussianActivation.Oscillator.symbolBudget
#check GaussianActivation.Oscillator.quantum_iff
#print axioms GaussianActivation.Oscillator.quantum_iff
#check GaussianActivation.Oscillator.state_iff
#print axioms GaussianActivation.Oscillator.state_iff
#check GaussianActivation.Oscillator.correct_iff
#print axioms GaussianActivation.Oscillator.correct_iff
#check GaussianActivation.Oscillator.private_iff
#print axioms GaussianActivation.Oscillator.private_iff

-- GaussianActivationFull.Fock
#check GaussianActivation.Oscillator.Fock.kernel
#print axioms GaussianActivation.Oscillator.Fock.kernel
#check GaussianActivation.Oscillator.Fock.positive
#print axioms GaussianActivation.Oscillator.Fock.positive
#check GaussianActivation.Oscillator.Fock.Sector
#print axioms GaussianActivation.Oscillator.Fock.Sector
#check GaussianActivation.Oscillator.Fock.SumSpace
#print axioms GaussianActivation.Oscillator.Fock.SumSpace
#check GaussianActivation.Oscillator.Fock.power
#print axioms GaussianActivation.Oscillator.Fock.power
#check GaussianActivation.Oscillator.Fock.power_inner
#print axioms GaussianActivation.Oscillator.Fock.power_inner
#check GaussianActivation.Oscillator.Fock.ext_power
#print axioms GaussianActivation.Oscillator.Fock.ext_power
#check GaussianActivation.Oscillator.Fock.power_scale
#print axioms GaussianActivation.Oscillator.Fock.power_scale
#check GaussianActivation.Oscillator.Fock.power_sum
#print axioms GaussianActivation.Oscillator.Fock.power_sum
#check GaussianActivation.Oscillator.Fock.coherent
#print axioms GaussianActivation.Oscillator.Fock.coherent
#check GaussianActivation.Oscillator.Fock.coherent_apply
#print axioms GaussianActivation.Oscillator.Fock.coherent_apply
#check GaussianActivation.Oscillator.Fock.coherent_inner
#print axioms GaussianActivation.Oscillator.Fock.coherent_inner
#check GaussianActivation.Oscillator.Fock.coefficients_unique
#print axioms GaussianActivation.Oscillator.Fock.coefficients_unique
#check GaussianActivation.Oscillator.Fock.total
#print axioms GaussianActivation.Oscillator.Fock.total
#check GaussianActivation.Oscillator.Fock.total_of_scale
#print axioms GaussianActivation.Oscillator.Fock.total_of_scale
#check GaussianActivation.Oscillator.Fock.coherent_total
#print axioms GaussianActivation.Oscillator.Fock.coherent_total
#check GaussianActivation.Oscillator.Chart.gaussian_ip
#print axioms GaussianActivation.Oscillator.Chart.gaussian_ip
#check GaussianActivation.Oscillator.Chart.test_phase
#print axioms GaussianActivation.Oscillator.Chart.test_phase
#check GaussianActivation.Oscillator.Chart.ket_overlap
#print axioms GaussianActivation.Oscillator.Chart.ket_overlap
#check GaussianActivation.Oscillator.Chart.ket_characteristic
#print axioms GaussianActivation.Oscillator.Chart.ket_characteristic
#check GaussianActivation.Oscillator.Chart.fock_gram
#print axioms GaussianActivation.Oscillator.Chart.fock_gram
#check GaussianActivation.Oscillator.Chart.fock_exists
#print axioms GaussianActivation.Oscillator.Chart.fock_exists
#check GaussianActivation.Oscillator.Chart.fock
#print axioms GaussianActivation.Oscillator.Chart.fock
#check GaussianActivation.Oscillator.Chart.fock_ket
#print axioms GaussianActivation.Oscillator.Chart.fock_ket
#check GaussianActivation.Oscillator.Fock.Applies
#print axioms GaussianActivation.Oscillator.Fock.Applies
#check GaussianActivation.Oscillator.Fock.Applies.unique
#print axioms GaussianActivation.Oscillator.Fock.Applies.unique
#check GaussianActivation.Oscillator.Fock.Applies.add
#print axioms GaussianActivation.Oscillator.Fock.Applies.add
#check GaussianActivation.Oscillator.Fock.Applies.smul
#print axioms GaussianActivation.Oscillator.Fock.Applies.smul
#check GaussianActivation.Oscillator.Fock.Applies.symm
#print axioms GaussianActivation.Oscillator.Fock.Applies.symm
#check GaussianActivation.Oscillator.Fock.single_applies
#print axioms GaussianActivation.Oscillator.Fock.single_applies
#check GaussianActivation.Oscillator.Fock.graph_selfadjoint
#print axioms GaussianActivation.Oscillator.Fock.graph_selfadjoint
#check GaussianActivation.Oscillator.Fock.graph_mem
#print axioms GaussianActivation.Oscillator.Fock.graph_mem
#check GaussianActivation.Oscillator.Fock.graph_domain
#print axioms GaussianActivation.Oscillator.Fock.graph_domain
#check GaussianActivation.Oscillator.Fock.numberGraph
#print axioms GaussianActivation.Oscillator.Fock.numberGraph
#check GaussianActivation.Oscillator.Fock.sector_sum
#print axioms GaussianActivation.Oscillator.Fock.sector_sum
#check GaussianActivation.Oscillator.Fock.spectral
#print axioms GaussianActivation.Oscillator.Fock.spectral
#check GaussianActivation.Oscillator.Fock.spectral_applies
#print axioms GaussianActivation.Oscillator.Fock.spectral_applies
#check GaussianActivation.Oscillator.Fock.weight
#print axioms GaussianActivation.Oscillator.Fock.weight
#check GaussianActivation.Oscillator.Fock.weight_one
#print axioms GaussianActivation.Oscillator.Fock.weight_one
#check GaussianActivation.Oscillator.Fock.weight_pos
#print axioms GaussianActivation.Oscillator.Fock.weight_pos
#check GaussianActivation.Oscillator.Fock.weight_le
#print axioms GaussianActivation.Oscillator.Fock.weight_le
#check GaussianActivation.Oscillator.Fock.shifted
#print axioms GaussianActivation.Oscillator.Fock.shifted
#check GaussianActivation.Oscillator.Fock.shift_apply
#print axioms GaussianActivation.Oscillator.Fock.shift_apply
#check GaussianActivation.Oscillator.Fock.shifted_total
#print axioms GaussianActivation.Oscillator.Fock.shifted_total
#check GaussianActivation.Oscillator.Fock.n_exp_sum
#print axioms GaussianActivation.Oscillator.Fock.n_exp_sum
#check GaussianActivation.Oscillator.Fock.shift_inner
#print axioms GaussianActivation.Oscillator.Fock.shift_inner
#check GaussianActivation.Oscillator.Fock.damp
#print axioms GaussianActivation.Oscillator.Fock.damp
#check GaussianActivation.Oscillator.Fock.damp_pos
#print axioms GaussianActivation.Oscillator.Fock.damp_pos
#check GaussianActivation.Oscillator.Fock.damp_le
#print axioms GaussianActivation.Oscillator.Fock.damp_le
#check GaussianActivation.Oscillator.Fock.damp_mul
#print axioms GaussianActivation.Oscillator.Fock.damp_mul
#check GaussianActivation.Oscillator.Fock.smooth
#print axioms GaussianActivation.Oscillator.Fock.smooth
#check GaussianActivation.Oscillator.Fock.smooth_apply
#print axioms GaussianActivation.Oscillator.Fock.smooth_apply
#check GaussianActivation.Oscillator.Fock.smooth_pair
#print axioms GaussianActivation.Oscillator.Fock.smooth_pair
#check GaussianActivation.Oscillator.Fock.smooth_shift
#print axioms GaussianActivation.Oscillator.Fock.smooth_shift
#check GaussianActivation.Oscillator.Fock.half_total
#print axioms GaussianActivation.Oscillator.Fock.half_total
#check GaussianActivation.Oscillator.axesOf
#print axioms GaussianActivation.Oscillator.axesOf
#check GaussianActivation.Oscillator.Axes
#print axioms GaussianActivation.Oscillator.Axes
#check GaussianActivation.Oscillator.ordinary
#print axioms GaussianActivation.Oscillator.ordinary
#check GaussianActivation.Oscillator.Axes.axis
#print axioms GaussianActivation.Oscillator.Axes.axis
#check GaussianActivation.Oscillator.Axes.unit
#print axioms GaussianActivation.Oscillator.Axes.unit
#check GaussianActivation.Oscillator.Axes.photon_reindex
#print axioms GaussianActivation.Oscillator.Axes.photon_reindex
#check GaussianActivation.Oscillator.Axes.energy_iff
#print axioms GaussianActivation.Oscillator.Axes.energy_iff
#check GaussianActivation.Oscillator.Axes.ket_energy
#print axioms GaussianActivation.Oscillator.Axes.ket_energy
#check GaussianActivation.Oscillator.Chart.jump
#print axioms GaussianActivation.Oscillator.Chart.jump
#check GaussianActivation.Oscillator.Chart.difference
#print axioms GaussianActivation.Oscillator.Chart.difference
#check GaussianActivation.Oscillator.Chart.form
#print axioms GaussianActivation.Oscillator.Chart.form
#check GaussianActivation.Oscillator.Chart.jump_eval
#print axioms GaussianActivation.Oscillator.Chart.jump_eval
#check GaussianActivation.Oscillator.Chart.difference_pair
#print axioms GaussianActivation.Oscillator.Chart.difference_pair
#check GaussianActivation.Oscillator.Chart.form_pair
#print axioms GaussianActivation.Oscillator.Chart.form_pair
#check GaussianActivation.Oscillator.Chart.form_eval
#print axioms GaussianActivation.Oscillator.Chart.form_eval
#check GaussianActivation.Oscillator.Chart.form_positive
#print axioms GaussianActivation.Oscillator.Chart.form_positive
#check GaussianActivation.Oscillator.Chart.cost
#print axioms GaussianActivation.Oscillator.Chart.cost
#check GaussianActivation.Oscillator.Chart.cost_eval
#print axioms GaussianActivation.Oscillator.Chart.cost_eval
#check GaussianActivation.Oscillator.Chart.line_neg
#print axioms GaussianActivation.Oscillator.Chart.line_neg
#check GaussianActivation.Oscillator.Chart.jump_inner
#print axioms GaussianActivation.Oscillator.Chart.jump_inner
#check GaussianActivation.Oscillator.Chart.photon_pair
#print axioms GaussianActivation.Oscillator.Chart.photon_pair
#check GaussianActivation.Oscillator.Chart.group
#print axioms GaussianActivation.Oscillator.Chart.group
#check GaussianActivation.Oscillator.Chart.jump_n
#print axioms GaussianActivation.Oscillator.Chart.jump_n
#check GaussianActivation.Oscillator.Chart.subdivision
#print axioms GaussianActivation.Oscillator.Chart.subdivision
#check GaussianActivation.Oscillator.Chart.cost_le_limit
#print axioms GaussianActivation.Oscillator.Chart.cost_le_limit
#check GaussianActivation.Oscillator.Chart.jump_star
#print axioms GaussianActivation.Oscillator.Chart.jump_star
#check GaussianActivation.Oscillator.Chart.laplacian
#print axioms GaussianActivation.Oscillator.Chart.laplacian
#check GaussianActivation.Oscillator.Chart.double_ket
#print axioms GaussianActivation.Oscillator.Chart.double_ket
#check GaussianActivation.Oscillator.Chart.double_estimate
#print axioms GaussianActivation.Oscillator.Chart.double_estimate
#check GaussianActivation.Oscillator.Chart.double_on_line
#print axioms GaussianActivation.Oscillator.Chart.double_on_line
#check GaussianActivation.Oscillator.Chart.variance
#print axioms GaussianActivation.Oscillator.Chart.variance
#check GaussianActivation.Oscillator.Chart.second_difference_norm
#print axioms GaussianActivation.Oscillator.Chart.second_difference_norm
#check GaussianActivation.Oscillator.Chart.coherent_bound
#print axioms GaussianActivation.Oscillator.Chart.coherent_bound

-- GaussianActivationFull.Photons
#check GaussianActivation.Oscillator.weak_closed
#print axioms GaussianActivation.Oscillator.weak_closed
#check GaussianActivation.Oscillator.Chart.target
#print axioms GaussianActivation.Oscillator.Chart.target
#check GaussianActivation.Oscillator.Chart.target_inner
#print axioms GaussianActivation.Oscillator.Chart.target_inner
#check GaussianActivation.Oscillator.Chart.coherent_limit
#print axioms GaussianActivation.Oscillator.Chart.coherent_limit
#check GaussianActivation.Oscillator.Chart.coherent_uniform
#print axioms GaussianActivation.Oscillator.Chart.coherent_uniform
#check GaussianActivation.Oscillator.Chart.weak_ket
#print axioms GaussianActivation.Oscillator.Chart.weak_ket
#check GaussianActivation.Oscillator.Fock.dense_total
#print axioms GaussianActivation.Oscillator.Fock.dense_total
#check GaussianActivation.Oscillator.Chart.offset
#print axioms GaussianActivation.Oscillator.Chart.offset
#check GaussianActivation.Oscillator.Chart.root
#print axioms GaussianActivation.Oscillator.Chart.root
#check GaussianActivation.Oscillator.Chart.weak
#print axioms GaussianActivation.Oscillator.Chart.weak
#check GaussianActivation.Oscillator.Chart.weak_add
#print axioms GaussianActivation.Oscillator.Chart.weak_add
#check GaussianActivation.Oscillator.Chart.weak_scale
#print axioms GaussianActivation.Oscillator.Chart.weak_scale
#check GaussianActivation.Oscillator.Chart.core
#print axioms GaussianActivation.Oscillator.Chart.core
#check GaussianActivation.Oscillator.Chart.shifted_mem
#print axioms GaussianActivation.Oscillator.Chart.shifted_mem
#check GaussianActivation.Oscillator.Chart.dense_core
#print axioms GaussianActivation.Oscillator.Chart.dense_core
#check GaussianActivation.Oscillator.Chart.dense_root
#print axioms GaussianActivation.Oscillator.Chart.dense_root
#check GaussianActivation.Oscillator.Chart.root_upper
#print axioms GaussianActivation.Oscillator.Chart.root_upper
#check GaussianActivation.Oscillator.Chart.trial
#print axioms GaussianActivation.Oscillator.Chart.trial
#check GaussianActivation.Oscillator.Chart.root_lower
#print axioms GaussianActivation.Oscillator.Chart.root_lower
#check GaussianActivation.Oscillator.Fock.massAt
#print axioms GaussianActivation.Oscillator.Fock.massAt
#check GaussianActivation.Oscillator.Fock.mass_nonneg
#print axioms GaussianActivation.Oscillator.Fock.mass_nonneg
#check GaussianActivation.Oscillator.Fock.cutoff
#print axioms GaussianActivation.Oscillator.Fock.cutoff
#check GaussianActivation.Oscillator.Fock.cutoff_apply
#print axioms GaussianActivation.Oscillator.Fock.cutoff_apply
#check GaussianActivation.Oscillator.Fock.cutoff_pair
#print axioms GaussianActivation.Oscillator.Fock.cutoff_pair
#check GaussianActivation.Oscillator.Fock.cutoff_norm
#print axioms GaussianActivation.Oscillator.Fock.cutoff_norm
#check GaussianActivation.Oscillator.Fock.smooth_range
#print axioms GaussianActivation.Oscillator.Fock.smooth_range
#check GaussianActivation.Oscillator.Chart.spectralMass
#print axioms GaussianActivation.Oscillator.Chart.spectralMass
#check GaussianActivation.Oscillator.Chart.mass_lower
#print axioms GaussianActivation.Oscillator.Chart.mass_lower
#check GaussianActivation.Oscillator.Chart.cost_upper
#print axioms GaussianActivation.Oscillator.Chart.cost_upper
#check GaussianActivation.Oscillator.Chart.limit_of_sum
#print axioms GaussianActivation.Oscillator.Chart.limit_of_sum
#check GaussianActivation.Oscillator.Chart.sum_of_bounded
#print axioms GaussianActivation.Oscillator.Chart.sum_of_bounded
#check GaussianActivation.Oscillator.Chart.spectral_limit
#print axioms GaussianActivation.Oscillator.Chart.spectral_limit
#check GaussianActivation.Oscillator.Chart.infinite_mean
#print axioms GaussianActivation.Oscillator.Chart.infinite_mean
#check GaussianActivation.Oscillator.monotone_series_limit
#print axioms GaussianActivation.Oscillator.monotone_series_limit
#check GaussianActivation.Oscillator.Chart.level
#print axioms GaussianActivation.Oscillator.Chart.level
#check GaussianActivation.Oscillator.Chart.level_eval
#print axioms GaussianActivation.Oscillator.Chart.level_eval
#check GaussianActivation.Oscillator.Chart.level_pair
#print axioms GaussianActivation.Oscillator.Chart.level_pair
#check GaussianActivation.Oscillator.Chart.weightAt
#print axioms GaussianActivation.Oscillator.Chart.weightAt
#check GaussianActivation.Oscillator.Chart.Mean
#print axioms GaussianActivation.Oscillator.Chart.Mean
#check GaussianActivation.Oscillator.Chart.weightAt_sum
#print axioms GaussianActivation.Oscillator.Chart.weightAt_sum
#check GaussianActivation.Oscillator.Chart.mass_sum
#print axioms GaussianActivation.Oscillator.Chart.mass_sum
#check GaussianActivation.Oscillator.nonnegative_fubini
#print axioms GaussianActivation.Oscillator.nonnegative_fubini
#check GaussianActivation.Oscillator.Chart.mixedCost
#print axioms GaussianActivation.Oscillator.Chart.mixedCost
#check GaussianActivation.Oscillator.Chart.mixedCost_sum
#print axioms GaussianActivation.Oscillator.Chart.mixedCost_sum
#check GaussianActivation.Oscillator.Chart.cost_nonneg
#print axioms GaussianActivation.Oscillator.Chart.cost_nonneg
#check GaussianActivation.Oscillator.Chart.mixed_columns
#print axioms GaussianActivation.Oscillator.Chart.mixed_columns
#check GaussianActivation.Oscillator.Chart.mixed_limit
#print axioms GaussianActivation.Oscillator.Chart.mixed_limit
#check GaussianActivation.Oscillator.Chart.photon_trace
#print axioms GaussianActivation.Oscillator.Chart.photon_trace
#check GaussianActivation.Oscillator.Chart.weighted_iff
#print axioms GaussianActivation.Oscillator.Chart.weighted_iff
#check GaussianActivation.Oscillator.Chart.spectral_mean
#print axioms GaussianActivation.Oscillator.Chart.spectral_mean
#check GaussianActivation.Oscillator.Chart.real_eval
#print axioms GaussianActivation.Oscillator.Chart.real_eval
#check GaussianActivation.Oscillator.Chart.photon_criterion
#print axioms GaussianActivation.Oscillator.Chart.photon_criterion
#check GaussianActivation.Oscillator.Positive.zero
#print axioms GaussianActivation.Oscillator.Positive.zero
#check GaussianActivation.Oscillator.Positive.add
#print axioms GaussianActivation.Oscillator.Positive.add
#check GaussianActivation.Oscillator.Positive.sum
#print axioms GaussianActivation.Oscillator.Positive.sum
#check GaussianActivation.Oscillator.numberBudget
#print axioms GaussianActivation.Oscillator.numberBudget
#check GaussianActivation.Oscillator.budget_iff
#print axioms GaussianActivation.Oscillator.budget_iff
#check GaussianActivation.Oscillator.quantum_physical
#print axioms GaussianActivation.Oscillator.quantum_physical
#check GaussianActivation.Oscillator.private_physical
#print axioms GaussianActivation.Oscillator.private_physical

-- GaussianActivationFull.Capacity
#check GaussianActivation.Oscillator.Chart.prod
#print axioms GaussianActivation.Oscillator.Chart.prod
#check GaussianActivation.Oscillator.Chart.prod_test
#print axioms GaussianActivation.Oscillator.Chart.prod_test
#check GaussianActivation.Oscillator.Axes.prod
#print axioms GaussianActivation.Oscillator.Axes.prod
#check GaussianActivation.Oscillator.trivial
#print axioms GaussianActivation.Oscillator.trivial
#check GaussianActivation.Oscillator.trivialAxes
#print axioms GaussianActivation.Oscillator.trivialAxes
#check GaussianActivation.Oscillator.Modes
#print axioms GaussianActivation.Oscillator.Modes
#check GaussianActivation.Oscillator.Modes.unit
#print axioms GaussianActivation.Oscillator.Modes.unit
#check GaussianActivation.Oscillator.Modes.standard
#print axioms GaussianActivation.Oscillator.Modes.standard
#check GaussianActivation.Oscillator.Modes.prod
#print axioms GaussianActivation.Oscillator.Modes.prod
#check GaussianActivation.Oscillator.Modes.grouped
#print axioms GaussianActivation.Oscillator.Modes.grouped
#check GaussianActivation.Oscillator.Tensor.inner_place
#print axioms GaussianActivation.Oscillator.Tensor.inner_place
#check GaussianActivation.Oscillator.Tensor.norm_place
#print axioms GaussianActivation.Oscillator.Tensor.norm_place
#check GaussianActivation.Oscillator.Tensor.embed
#print axioms GaussianActivation.Oscillator.Tensor.embed
#check GaussianActivation.Oscillator.Tensor.embed_apply
#print axioms GaussianActivation.Oscillator.Tensor.embed_apply
#check GaussianActivation.Oscillator.Chart.prod_inner
#print axioms GaussianActivation.Oscillator.Chart.prod_inner
#check GaussianActivation.Oscillator.Chart.ket_total
#print axioms GaussianActivation.Oscillator.Chart.ket_total
#check GaussianActivation.Oscillator.Chart.tensor_exists
#print axioms GaussianActivation.Oscillator.Chart.tensor_exists
#check GaussianActivation.Oscillator.Chart.tensor
#print axioms GaussianActivation.Oscillator.Chart.tensor
#check GaussianActivation.Oscillator.Chart.tensor_ket
#print axioms GaussianActivation.Oscillator.Chart.tensor_ket
#check GaussianActivation.Oscillator.Chart.tensor_weyl
#print axioms GaussianActivation.Oscillator.Chart.tensor_weyl
#check GaussianActivation.Oscillator.Chart.vector
#print axioms GaussianActivation.Oscillator.Chart.vector
#check GaussianActivation.Oscillator.Chart.vector_inner
#print axioms GaussianActivation.Oscillator.Chart.vector_inner
#check GaussianActivation.Oscillator.Chart.product
#print axioms GaussianActivation.Oscillator.Chart.product
#check GaussianActivation.Oscillator.Chart.product_symbol
#print axioms GaussianActivation.Oscillator.Chart.product_symbol
#check GaussianActivation.Oscillator.Chart.product_pure
#print axioms GaussianActivation.Oscillator.Chart.product_pure
#check GaussianActivation.Oscillator.parallel_action
#print axioms GaussianActivation.Oscillator.parallel_action
#check GaussianActivation.Oscillator.fill
#print axioms GaussianActivation.Oscillator.fill
#check GaussianActivation.Oscillator.omitRight
#print axioms GaussianActivation.Oscillator.omitRight
#check GaussianActivation.Oscillator.omit_normal
#print axioms GaussianActivation.Oscillator.omit_normal
#check GaussianActivation.Oscillator.fill_normal
#print axioms GaussianActivation.Oscillator.fill_normal
#check GaussianActivation.Oscillator.fill_cost
#print axioms GaussianActivation.Oscillator.fill_cost
#check GaussianActivation.Oscillator.fill_action
#print axioms GaussianActivation.Oscillator.fill_action
#check GaussianActivation.Oscillator.padding
#print axioms GaussianActivation.Oscillator.padding
#check GaussianActivation.Oscillator.pad_read
#print axioms GaussianActivation.Oscillator.pad_read
#check GaussianActivation.Oscillator.pad_split
#print axioms GaussianActivation.Oscillator.pad_split
#check GaussianActivation.Oscillator.pad_quantum
#print axioms GaussianActivation.Oscillator.pad_quantum
#check GaussianActivation.Oscillator.pad_private
#print axioms GaussianActivation.Oscillator.pad_private
#check GaussianActivation.Oscillator.Modes.vacuum
#print axioms GaussianActivation.Oscillator.Modes.vacuum
#check GaussianActivation.Oscillator.Purpose
#print axioms GaussianActivation.Oscillator.Purpose
#check GaussianActivation.Oscillator.Purpose.task
#print axioms GaussianActivation.Oscillator.Purpose.task
#check GaussianActivation.Oscillator.Purpose.realizes
#print axioms GaussianActivation.Oscillator.Purpose.realizes
#check GaussianActivation.Oscillator.Purpose.mono
#print axioms GaussianActivation.Oscillator.Purpose.mono
#check GaussianActivation.Oscillator.Purpose.physical
#print axioms GaussianActivation.Oscillator.Purpose.physical
#check GaussianActivation.Oscillator.Purpose.copies
#print axioms GaussianActivation.Oscillator.Purpose.copies
#check GaussianActivation.Oscillator.Purpose.exact_length
#print axioms GaussianActivation.Oscillator.Purpose.exact_length
#check GaussianActivation.Oscillator.Purpose.diagonal
#print axioms GaussianActivation.Oscillator.Purpose.diagonal
#check GaussianActivation.Oscillator.Purpose.cost
#print axioms GaussianActivation.Oscillator.Purpose.cost
#check GaussianActivation.Oscillator.Purpose.legacy
#print axioms GaussianActivation.Oscillator.Purpose.legacy
#check GaussianActivation.Oscillator.Purpose.achievable
#print axioms GaussianActivation.Oscillator.Purpose.achievable
#check GaussianActivation.Oscillator.Purpose.to_sequence
#print axioms GaussianActivation.Oscillator.Purpose.to_sequence
#check GaussianActivation.Oscillator.Purpose.of_sequence
#print axioms GaussianActivation.Oscillator.Purpose.of_sequence
#check GaussianActivation.Oscillator.Purpose.supremum
#print axioms GaussianActivation.Oscillator.Purpose.supremum
#check GaussianActivation.Oscillator.Purpose.finite
#print axioms GaussianActivation.Oscillator.Purpose.finite
#check GaussianActivation.Oscillator.Purpose.capacity_eq
#print axioms GaussianActivation.Oscillator.Purpose.capacity_eq
#check GaussianActivation.Oscillator.Purpose.unrestricted_zero
#print axioms GaussianActivation.Oscillator.Purpose.unrestricted_zero
#check GaussianActivation.Oscillator.vanishes
#print axioms GaussianActivation.Oscillator.vanishes
#check GaussianActivation.Oscillator.activates
#print axioms GaussianActivation.Oscillator.activates
#check GaussianActivation.Oscillator.zero_iff
#print axioms GaussianActivation.Oscillator.zero_iff
#check GaussianActivation.Oscillator.activates_iff
#print axioms GaussianActivation.Oscillator.activates_iff
#check GaussianActivation.Oscillator.finiteModes
#print axioms GaussianActivation.Oscillator.finiteModes
#check GaussianActivation.Oscillator.pairModes
#print axioms GaussianActivation.Oscillator.pairModes
#check GaussianActivation.Oscillator.process_valid
#print axioms GaussianActivation.Oscillator.process_valid
#check GaussianActivation.Oscillator.universal
#print axioms GaussianActivation.Oscillator.universal
#check GaussianActivation.Oscillator.same_budget
#print axioms GaussianActivation.Oscillator.same_budget
#check GaussianActivation.Oscillator.universal_ssy
#print axioms GaussianActivation.Oscillator.universal_ssy
#check GaussianActivation.Oscillator.ppt_zero
#print axioms GaussianActivation.Oscillator.ppt_zero
#check GaussianActivation.Oscillator.product_vanishes
#print axioms GaussianActivation.Oscillator.product_vanishes
#check GaussianActivation.Oscillator.helper_vanishes
#print axioms GaussianActivation.Oscillator.helper_vanishes
#check GaussianActivation.Oscillator.universal_operator
#print axioms GaussianActivation.Oscillator.universal_operator
#check GaussianActivation.Oscillator.zoo
#print axioms GaussianActivation.Oscillator.zoo

-- GaussianActivationFull.Continuity
#check GaussianActivation.Oscillator.Chart.lift_project
#print axioms GaussianActivation.Oscillator.Chart.lift_project
#check GaussianActivation.Oscillator.Chart.translateSymbol
#print axioms GaussianActivation.Oscillator.Chart.translateSymbol
#check GaussianActivation.Oscillator.Chart.translate_dyad
#print axioms GaussianActivation.Oscillator.Chart.translate_dyad
#check GaussianActivation.Oscillator.Chart.coherent_unit
#print axioms GaussianActivation.Oscillator.Chart.coherent_unit
#check GaussianActivation.Oscillator.Chart.limit_coherent
#print axioms GaussianActivation.Oscillator.Chart.limit_coherent
#check GaussianActivation.Oscillator.norm_of_pairing
#print axioms GaussianActivation.Oscillator.norm_of_pairing
#check GaussianActivation.Oscillator.ampl_bound
#print axioms GaussianActivation.Oscillator.ampl_bound
#check GaussianActivation.Oscillator.Positive.nn
#print axioms GaussianActivation.Oscillator.Positive.nn
#check GaussianActivation.Oscillator.Positive.eval_le
#print axioms GaussianActivation.Oscillator.Positive.eval_le
#check GaussianActivation.Oscillator.Positive.bound
#print axioms GaussianActivation.Oscillator.Positive.bound
#check GaussianActivation.Oscillator.Chart.weak_limit
#print axioms GaussianActivation.Oscillator.Chart.weak_limit
#check GaussianActivation.Oscillator.DyadBound.represent
#print axioms GaussianActivation.Oscillator.DyadBound.represent
#check GaussianActivation.Oscillator.cutoff
#print axioms GaussianActivation.Oscillator.cutoff
#check GaussianActivation.Oscillator.rest
#print axioms GaussianActivation.Oscillator.rest
#check GaussianActivation.Oscillator.rest_orthogonal
#print axioms GaussianActivation.Oscillator.rest_orthogonal
#check GaussianActivation.Oscillator.rest_inner
#print axioms GaussianActivation.Oscillator.rest_inner
#check GaussianActivation.Oscillator.rest_mass
#print axioms GaussianActivation.Oscillator.rest_mass
#check GaussianActivation.Oscillator.partial_trace_eval
#print axioms GaussianActivation.Oscillator.partial_trace_eval
#check GaussianActivation.Oscillator.tail_sum
#print axioms GaussianActivation.Oscillator.tail_sum
#check GaussianActivation.Oscillator.rest_symm
#print axioms GaussianActivation.Oscillator.rest_symm
#check GaussianActivation.Oscillator.rest_bound
#print axioms GaussianActivation.Oscillator.rest_bound
#check GaussianActivation.Oscillator.tight_limit
#print axioms GaussianActivation.Oscillator.tight_limit
#check GaussianActivation.Oscillator.from_positive
#print axioms GaussianActivation.Oscillator.from_positive
#check GaussianActivation.Oscillator.converging
#print axioms GaussianActivation.Oscillator.converging
#check GaussianActivation.Oscillator.Chart.normal_limit
#print axioms GaussianActivation.Oscillator.Chart.normal_limit
#check GaussianActivation.Oscillator.Chart.finite_limit
#print axioms GaussianActivation.Oscillator.Chart.finite_limit

-- GaussianActivationFull.Sensitivity
#check GaussianActivation.Sensitivity.Path
#print axioms GaussianActivation.Sensitivity.Path
#check GaussianActivation.Sensitivity.Path.constant
#print axioms GaussianActivation.Sensitivity.Path.constant
#check GaussianActivation.Sensitivity.Path.prod
#print axioms GaussianActivation.Sensitivity.Path.prod
#check GaussianActivation.Sensitivity.Path.block
#print axioms GaussianActivation.Sensitivity.Path.block
#check GaussianActivation.Sensitivity.Path.run
#print axioms GaussianActivation.Sensitivity.Path.run
#check GaussianActivation.Sensitivity.Path.read
#print axioms GaussianActivation.Sensitivity.Path.read
#check GaussianActivation.Sensitivity.regroup
#print axioms GaussianActivation.Sensitivity.regroup
#check GaussianActivation.Sensitivity.larger_budget
#print axioms GaussianActivation.Sensitivity.larger_budget
#check GaussianActivation.Sensitivity.block_rate
#print axioms GaussianActivation.Sensitivity.block_rate
#check GaussianActivation.Sensitivity.strict_gate
#print axioms GaussianActivation.Sensitivity.strict_gate
#check GaussianActivation.Sensitivity.form
#print axioms GaussianActivation.Sensitivity.form
#check GaussianActivation.Sensitivity.margin
#print axioms GaussianActivation.Sensitivity.margin
#check GaussianActivation.Sensitivity.form_choi
#print axioms GaussianActivation.Sensitivity.form_choi
#check GaussianActivation.Sensitivity.margin_iff
#print axioms GaussianActivation.Sensitivity.margin_iff
#check GaussianActivation.Sensitivity.form_limit
#print axioms GaussianActivation.Sensitivity.form_limit
#check GaussianActivation.Sensitivity.margin_limit
#print axioms GaussianActivation.Sensitivity.margin_limit
#check GaussianActivation.Sensitivity.Experiment
#print axioms GaussianActivation.Sensitivity.Experiment
#check GaussianActivation.Sensitivity.Experiment.matrix
#print axioms GaussianActivation.Sensitivity.Experiment.matrix
#check GaussianActivation.Sensitivity.Experiment.capacity
#print axioms GaussianActivation.Sensitivity.Experiment.capacity
#check GaussianActivation.Sensitivity.Path.persist
#print axioms GaussianActivation.Sensitivity.Path.persist
#check GaussianActivation.Sensitivity.stability
#print axioms GaussianActivation.Sensitivity.stability
#check GaussianActivation.Sensitivity.Noise
#print axioms GaussianActivation.Sensitivity.Noise
#check GaussianActivation.Sensitivity.Noise.isotropic
#print axioms GaussianActivation.Sensitivity.Noise.isotropic
#check GaussianActivation.Sensitivity.Noise.scale
#print axioms GaussianActivation.Sensitivity.Noise.scale
#check GaussianActivation.Sensitivity.Noise.add
#print axioms GaussianActivation.Sensitivity.Noise.add
#check GaussianActivation.Sensitivity.Noise.cov
#print axioms GaussianActivation.Sensitivity.Noise.cov
#check GaussianActivation.Sensitivity.Noise.cov_le
#print axioms GaussianActivation.Sensitivity.Noise.cov_le
#check GaussianActivation.Sensitivity.Noise.cp
#print axioms GaussianActivation.Sensitivity.Noise.cp
#check GaussianActivation.Sensitivity.Noise.ppt
#print axioms GaussianActivation.Sensitivity.Noise.ppt
#check GaussianActivation.Sensitivity.Noise.displacement
#print axioms GaussianActivation.Sensitivity.Noise.displacement
#check GaussianActivation.Sensitivity.Noise.amplitude
#print axioms GaussianActivation.Sensitivity.Noise.amplitude
#check GaussianActivation.Sensitivity.Noise.path
#print axioms GaussianActivation.Sensitivity.Noise.path
#check GaussianActivation.Sensitivity.helper
#print axioms GaussianActivation.Sensitivity.helper
#check GaussianActivation.Sensitivity.helper_valid
#print axioms GaussianActivation.Sensitivity.helper_valid
#check GaussianActivation.Sensitivity.helper_zero
#print axioms GaussianActivation.Sensitivity.helper_zero
#check GaussianActivation.Sensitivity.survives
#print axioms GaussianActivation.Sensitivity.survives
#check GaussianActivation.Sensitivity.added_noise
#print axioms GaussianActivation.Sensitivity.added_noise
#check GaussianActivation.Oscillator.Chart.displace
#print axioms GaussianActivation.Oscillator.Chart.displace
#check GaussianActivation.Oscillator.Chart.displace_symbol
#print axioms GaussianActivation.Oscillator.Chart.displace_symbol
#check GaussianActivation.Sensitivity.Noise.ClassicalSpace
#print axioms GaussianActivation.Sensitivity.Noise.ClassicalSpace
#check GaussianActivation.Sensitivity.Noise.positive
#print axioms GaussianActivation.Sensitivity.Noise.positive
#check GaussianActivation.Sensitivity.Noise.linear
#print axioms GaussianActivation.Sensitivity.Noise.linear
#check GaussianActivation.Sensitivity.Noise.linear_inner
#print axioms GaussianActivation.Sensitivity.Noise.linear_inner
#check GaussianActivation.Sensitivity.Noise.shift
#print axioms GaussianActivation.Sensitivity.Noise.shift
#check GaussianActivation.Sensitivity.Noise.phase_shift
#print axioms GaussianActivation.Sensitivity.Noise.phase_shift
#check GaussianActivation.Sensitivity.Noise.noise_gaussian
#print axioms GaussianActivation.Sensitivity.Noise.noise_gaussian
#check GaussianActivation.Oscillator.density
#print axioms GaussianActivation.Oscillator.density
#check GaussianActivation.Oscillator.density_pos
#print axioms GaussianActivation.Oscillator.density_pos
#check GaussianActivation.Oscillator.density_complex
#print axioms GaussianActivation.Oscillator.density_complex
#check GaussianActivation.Oscillator.density_transform
#print axioms GaussianActivation.Oscillator.density_transform
#check GaussianActivation.Oscillator.density_mass
#print axioms GaussianActivation.Oscillator.density_mass
#check GaussianActivation.Oscillator.density_integrable
#print axioms GaussianActivation.Oscillator.density_integrable
#check GaussianActivation.Sensitivity.Noise.random_shift
#print axioms GaussianActivation.Sensitivity.Noise.random_shift
#check GaussianActivation.Sensitivity.Noise.shift_channel
#print axioms GaussianActivation.Sensitivity.Noise.shift_channel

-- GaussianActivationFull.Modulus
#check GaussianActivation.Oscillator.retract_contract
#print axioms GaussianActivation.Oscillator.retract_contract
#check GaussianActivation.Oscillator.same_gram
#print axioms GaussianActivation.Oscillator.same_gram
#check GaussianActivation.Oscillator.modulus
#print axioms GaussianActivation.Oscillator.modulus
#check GaussianActivation.Oscillator.modulus_positive
#print axioms GaussianActivation.Oscillator.modulus_positive
#check GaussianActivation.Oscillator.modulus_square
#print axioms GaussianActivation.Oscillator.modulus_square
#check GaussianActivation.Oscillator.polar
#print axioms GaussianActivation.Oscillator.polar
#check GaussianActivation.Oscillator.left_exists
#print axioms GaussianActivation.Oscillator.left_exists
#check GaussianActivation.Oscillator.left
#print axioms GaussianActivation.Oscillator.left
#check GaussianActivation.Oscillator.left_eval
#print axioms GaussianActivation.Oscillator.left_eval
#check GaussianActivation.Oscillator.operator_left
#print axioms GaussianActivation.Oscillator.operator_left
#check GaussianActivation.Oscillator.positive_operator
#print axioms GaussianActivation.Oscillator.positive_operator
#check GaussianActivation.Oscillator.trace_modulus
#print axioms GaussianActivation.Oscillator.trace_modulus
#check GaussianActivation.Oscillator.traceNorm_spectral
#print axioms GaussianActivation.Oscillator.traceNorm_spectral

-- GaussianActivationFull.TraceDensity
#check GaussianActivation.Oscillator.RN
#print axioms GaussianActivation.Oscillator.RN
#check GaussianActivation.Oscillator.Series
#print axioms GaussianActivation.Oscillator.Series
#check GaussianActivation.Oscillator.Series.density_real
#print axioms GaussianActivation.Oscillator.Series.density_real
#check GaussianActivation.Oscillator.Series.density
#print axioms GaussianActivation.Oscillator.Series.density
#check GaussianActivation.Oscillator.RN.mul
#print axioms GaussianActivation.Oscillator.RN.mul
#check GaussianActivation.Oscillator.RN.sum
#print axioms GaussianActivation.Oscillator.RN.sum
#check GaussianActivation.Oscillator.RN.nonneg
#print axioms GaussianActivation.Oscillator.RN.nonneg
#check GaussianActivation.Oscillator.RN.unit_bound
#print axioms GaussianActivation.Oscillator.RN.unit_bound
#check GaussianActivation.Oscillator.RN.unique
#print axioms GaussianActivation.Oscillator.RN.unique
#check GaussianActivation.Oscillator.RN.conjugate
#print axioms GaussianActivation.Oscillator.RN.conjugate
#check GaussianActivation.Oscillator.RN.psd
#print axioms GaussianActivation.Oscillator.RN.psd
#check GaussianActivation.Oscillator.RN.kernel
#print axioms GaussianActivation.Oscillator.RN.kernel
#check GaussianActivation.Oscillator.square_swap
#print axioms GaussianActivation.Oscillator.square_swap
#check GaussianActivation.Oscillator.gram_trace
#print axioms GaussianActivation.Oscillator.gram_trace
#check GaussianActivation.Oscillator.Supported
#print axioms GaussianActivation.Oscillator.Supported
#check GaussianActivation.Oscillator.Positive.kill
#print axioms GaussianActivation.Oscillator.Positive.kill
#check GaussianActivation.Oscillator.basis_support
#print axioms GaussianActivation.Oscillator.basis_support
#check GaussianActivation.Oscillator.Supported.series
#print axioms GaussianActivation.Oscillator.Supported.series
#check GaussianActivation.Oscillator.kernel_trace
#print axioms GaussianActivation.Oscillator.kernel_trace
#check GaussianActivation.Oscillator.RN.limit
#print axioms GaussianActivation.Oscillator.RN.limit
#check GaussianActivation.Oscillator.cutoff_contract
#print axioms GaussianActivation.Oscillator.cutoff_contract
#check GaussianActivation.Oscillator.restrictSet
#print axioms GaussianActivation.Oscillator.restrictSet
#check GaussianActivation.Oscillator.inner_cutoff
#print axioms GaussianActivation.Oscillator.inner_cutoff
#check GaussianActivation.Oscillator.Supported.vector_series
#print axioms GaussianActivation.Oscillator.Supported.vector_series
#check GaussianActivation.Oscillator.Supported.pair_formula
#print axioms GaussianActivation.Oscillator.Supported.pair_formula
#check GaussianActivation.Oscillator.DensityEntries
#print axioms GaussianActivation.Oscillator.DensityEntries
#check GaussianActivation.Oscillator.DensityEntries.column
#print axioms GaussianActivation.Oscillator.DensityEntries.column
#check GaussianActivation.Oscillator.DensityEntries.pair
#print axioms GaussianActivation.Oscillator.DensityEntries.pair
#check GaussianActivation.Oscillator.TraceMeasure
#print axioms GaussianActivation.Oscillator.TraceMeasure
#check GaussianActivation.Oscillator.Positive.null
#print axioms GaussianActivation.Oscillator.Positive.null
#check GaussianActivation.Oscillator.TraceMeasure.null
#print axioms GaussianActivation.Oscillator.TraceMeasure.null
#check GaussianActivation.Oscillator.Positive.diagonal
#print axioms GaussianActivation.Oscillator.Positive.diagonal
#check GaussianActivation.Oscillator.TraceMeasure.entries
#print axioms GaussianActivation.Oscillator.TraceMeasure.entries
#check GaussianActivation.Oscillator.RN.replace
#print axioms GaussianActivation.Oscillator.RN.replace
#check GaussianActivation.Oscillator.TraceMeasure.derivative
#print axioms GaussianActivation.Oscillator.TraceMeasure.derivative
#check GaussianActivation.Oscillator.TraceMeasure.ae_order
#print axioms GaussianActivation.Oscillator.TraceMeasure.ae_order
#check GaussianActivation.Oscillator.TraceMeasure.support
#print axioms GaussianActivation.Oscillator.TraceMeasure.support
#check GaussianActivation.Oscillator.TraceMeasure.radon_nikodym
#print axioms GaussianActivation.Oscillator.TraceMeasure.radon_nikodym

-- GaussianActivationFull.Register
#check GaussianActivation.Oscillator.measure_eq
#print axioms GaussianActivation.Oscillator.measure_eq
#check GaussianActivation.Oscillator.Weak
#print axioms GaussianActivation.Oscillator.Weak
#check GaussianActivation.Oscillator.weak_of_real
#print axioms GaussianActivation.Oscillator.weak_of_real
#check GaussianActivation.Oscillator.weak_of_symm
#print axioms GaussianActivation.Oscillator.weak_of_symm
#check GaussianActivation.Oscillator.Distributed
#print axioms GaussianActivation.Oscillator.Distributed
#check GaussianActivation.Oscillator.Distributed.pair
#print axioms GaussianActivation.Oscillator.Distributed.pair
#check GaussianActivation.Oscillator.Distributed.real
#print axioms GaussianActivation.Oscillator.Distributed.real
#check GaussianActivation.Oscillator.Quadratic
#print axioms GaussianActivation.Oscillator.Quadratic
#check GaussianActivation.Oscillator.expect
#print axioms GaussianActivation.Oscillator.expect
#check GaussianActivation.Oscillator.expect_sum
#print axioms GaussianActivation.Oscillator.expect_sum
#check GaussianActivation.Oscillator.expect_eval
#print axioms GaussianActivation.Oscillator.expect_eval
#check GaussianActivation.Oscillator.expect_bound
#print axioms GaussianActivation.Oscillator.expect_bound
#check GaussianActivation.Oscillator.expect_nonneg
#print axioms GaussianActivation.Oscillator.expect_nonneg
#check GaussianActivation.Oscillator.expect_sub
#print axioms GaussianActivation.Oscillator.expect_sub
#check GaussianActivation.Oscillator.expect_scale
#print axioms GaussianActivation.Oscillator.expect_scale
#check GaussianActivation.Oscillator.quadratic
#print axioms GaussianActivation.Oscillator.quadratic
#check GaussianActivation.Oscillator.Distributed.observable
#print axioms GaussianActivation.Oscillator.Distributed.observable
#check GaussianActivation.Oscillator.Ensemble
#print axioms GaussianActivation.Oscillator.Ensemble
#check GaussianActivation.Oscillator.Ensemble.register
#print axioms GaussianActivation.Oscillator.Ensemble.register
#check GaussianActivation.Oscillator.ensemble
#print axioms GaussianActivation.Oscillator.ensemble
#check GaussianActivation.Oscillator.Positive.effect
#print axioms GaussianActivation.Oscillator.Positive.effect
#check GaussianActivation.Oscillator.effect_contract
#print axioms GaussianActivation.Oscillator.effect_contract
#check GaussianActivation.Oscillator.binary_max
#print axioms GaussianActivation.Oscillator.binary_max

-- GaussianActivationFull.Transcript
#check GaussianActivation.Oscillator.bias
#print axioms GaussianActivation.Oscillator.bias
#check GaussianActivation.Oscillator.keyDistance
#print axioms GaussianActivation.Oscillator.keyDistance
#check GaussianActivation.Oscillator.bias_eq
#print axioms GaussianActivation.Oscillator.bias_eq
#check GaussianActivation.Oscillator.keyDistance_iff
#print axioms GaussianActivation.Oscillator.keyDistance_iff
#check GaussianActivation.Oscillator.Supported.tail
#print axioms GaussianActivation.Oscillator.Supported.tail
#check GaussianActivation.Oscillator.cutoff_symm
#print axioms GaussianActivation.Oscillator.cutoff_symm
#check GaussianActivation.Oscillator.double_bound
#print axioms GaussianActivation.Oscillator.double_bound
#check GaussianActivation.Oscillator.Supported.limit
#print axioms GaussianActivation.Oscillator.Supported.limit
#check GaussianActivation.Oscillator.approximate
#print axioms GaussianActivation.Oscillator.approximate
#check GaussianActivation.Oscillator.countable_tests
#print axioms GaussianActivation.Oscillator.countable_tests
#check GaussianActivation.Oscillator.improve
#print axioms GaussianActivation.Oscillator.improve
#check GaussianActivation.Oscillator.choose_integral
#print axioms GaussianActivation.Oscillator.choose_integral
#check GaussianActivation.Oscillator.localEffect
#print axioms GaussianActivation.Oscillator.localEffect
#check GaussianActivation.Oscillator.Accessible
#print axioms GaussianActivation.Oscillator.Accessible
#check GaussianActivation.Oscillator.Allowed
#print axioms GaussianActivation.Oscillator.Allowed
#check GaussianActivation.Oscillator.Ensemble.score
#print axioms GaussianActivation.Oscillator.Ensemble.score
#check GaussianActivation.Oscillator.Ensemble.eve
#print axioms GaussianActivation.Oscillator.Ensemble.eve
#check GaussianActivation.Oscillator.Ensemble.optimum
#print axioms GaussianActivation.Oscillator.Ensemble.optimum
#check GaussianActivation.Oscillator.Ensemble.entry
#print axioms GaussianActivation.Oscillator.Ensemble.entry
#check GaussianActivation.Oscillator.Ensemble.score_bound
#print axioms GaussianActivation.Oscillator.Ensemble.score_bound
#check GaussianActivation.Oscillator.Ensemble.score_dense
#print axioms GaussianActivation.Oscillator.Ensemble.score_dense
#check GaussianActivation.Oscillator.Ensemble.score_measurable
#print axioms GaussianActivation.Oscillator.Ensemble.score_measurable
#check GaussianActivation.Oscillator.Ensemble.advantage
#print axioms GaussianActivation.Oscillator.Ensemble.advantage
#check GaussianActivation.Oscillator.Ensemble.variational
#print axioms GaussianActivation.Oscillator.Ensemble.variational
#check GaussianActivation.Oscillator.compress_equiv
#print axioms GaussianActivation.Oscillator.compress_equiv
#check GaussianActivation.Oscillator.Multiplicity
#print axioms GaussianActivation.Oscillator.Multiplicity
#check GaussianActivation.Oscillator.multiplicity
#print axioms GaussianActivation.Oscillator.multiplicity
#check GaussianActivation.Oscillator.pull_commutes
#print axioms GaussianActivation.Oscillator.pull_commutes
#check GaussianActivation.Oscillator.lift_commutes
#print axioms GaussianActivation.Oscillator.lift_commutes
#check GaussianActivation.Oscillator.accessible
#print axioms GaussianActivation.Oscillator.accessible
#check GaussianActivation.Oscillator.transcript_distance
#print axioms GaussianActivation.Oscillator.transcript_distance

-- GaussianActivationFull.Instruments
#check GaussianActivation.Oscillator.Operation
#print axioms GaussianActivation.Oscillator.Operation
#check GaussianActivation.Oscillator.Operation.positive
#print axioms GaussianActivation.Oscillator.Operation.positive
#check GaussianActivation.Oscillator.Operation.dyad_bound
#print axioms GaussianActivation.Oscillator.Operation.dyad_bound
#check GaussianActivation.Oscillator.Operation.represented
#print axioms GaussianActivation.Oscillator.Operation.represented
#check GaussianActivation.Oscillator.Operation.test
#print axioms GaussianActivation.Oscillator.Operation.test
#check GaussianActivation.Oscillator.Operation.test_eval
#print axioms GaussianActivation.Oscillator.Operation.test_eval
#check GaussianActivation.Oscillator.Instrument
#print axioms GaussianActivation.Oscillator.Instrument
#check GaussianActivation.Oscillator.Series.measure
#print axioms GaussianActivation.Oscillator.Series.measure
#check GaussianActivation.Oscillator.Series.sum
#print axioms GaussianActivation.Oscillator.Series.sum
#check GaussianActivation.Oscillator.common_measure
#print axioms GaussianActivation.Oscillator.common_measure
#check GaussianActivation.Oscillator.postVector
#print axioms GaussianActivation.Oscillator.postVector
#check GaussianActivation.Oscillator.post
#print axioms GaussianActivation.Oscillator.post
#check GaussianActivation.Oscillator.post_positive
#print axioms GaussianActivation.Oscillator.post_positive
#check GaussianActivation.Oscillator.post_eval
#print axioms GaussianActivation.Oscillator.post_eval
#check GaussianActivation.Oscillator.reset
#print axioms GaussianActivation.Oscillator.reset
#check GaussianActivation.Oscillator.reset_basis
#print axioms GaussianActivation.Oscillator.reset_basis
#check GaussianActivation.Oscillator.reset_commuting
#print axioms GaussianActivation.Oscillator.reset_commuting
#check GaussianActivation.Oscillator.outcome
#print axioms GaussianActivation.Oscillator.outcome
#check GaussianActivation.Oscillator.outcome_eval
#print axioms GaussianActivation.Oscillator.outcome_eval
#check GaussianActivation.Oscillator.outcome_additive
#print axioms GaussianActivation.Oscillator.outcome_additive
#check GaussianActivation.Oscillator.outcome_law
#print axioms GaussianActivation.Oscillator.outcome_law
#check GaussianActivation.Oscillator.outcome_total
#print axioms GaussianActivation.Oscillator.outcome_total
#check GaussianActivation.Oscillator.POVM
#print axioms GaussianActivation.Oscillator.POVM
#check GaussianActivation.Oscillator.ofOperations
#print axioms GaussianActivation.Oscillator.ofOperations
#check GaussianActivation.Oscillator.POVM.diagonal
#print axioms GaussianActivation.Oscillator.POVM.diagonal
#check GaussianActivation.Oscillator.POVM.diag
#print axioms GaussianActivation.Oscillator.POVM.diag
#check GaussianActivation.Oscillator.POVM.diagonal_cp
#print axioms GaussianActivation.Oscillator.POVM.diagonal_cp
#check GaussianActivation.Oscillator.POVM.readout
#print axioms GaussianActivation.Oscillator.POVM.readout
#check GaussianActivation.Oscillator.scalar_bochner
#print axioms GaussianActivation.Oscillator.scalar_bochner
#check GaussianActivation.Oscillator.fixed_measurable
#print axioms GaussianActivation.Oscillator.fixed_measurable
#check GaussianActivation.Oscillator.receiver
#print axioms GaussianActivation.Oscillator.receiver
#check GaussianActivation.Oscillator.success
#print axioms GaussianActivation.Oscillator.success
#check GaussianActivation.Oscillator.receiver_success
#print axioms GaussianActivation.Oscillator.receiver_success
#check GaussianActivation.Oscillator.Outcomes
#print axioms GaussianActivation.Oscillator.Outcomes
#check GaussianActivation.Oscillator.outcomes
#print axioms GaussianActivation.Oscillator.outcomes
#check GaussianActivation.Oscillator.Outcomes.toEnsemble
#print axioms GaussianActivation.Oscillator.Outcomes.toEnsemble

-- GaussianActivationFull.KeyRate
#check GaussianActivation.Oscillator.Replicas
#print axioms GaussianActivation.Oscillator.Replicas
#check GaussianActivation.Oscillator.Chart.copies
#print axioms GaussianActivation.Oscillator.Chart.copies
#check GaussianActivation.Oscillator.reduced_purification
#print axioms GaussianActivation.Oscillator.reduced_purification
#check GaussianActivation.Oscillator.vector_purification
#print axioms GaussianActivation.Oscillator.vector_purification
#check GaussianActivation.Oscillator.integratedError
#print axioms GaussianActivation.Oscillator.integratedError
#check GaussianActivation.Oscillator.OperatorProtocol
#print axioms GaussianActivation.Oscillator.OperatorProtocol
#check GaussianActivation.Oscillator.Block
#print axioms GaussianActivation.Oscillator.Block
#check GaussianActivation.Oscillator.Block.attains
#print axioms GaussianActivation.Oscillator.Block.attains
#check GaussianActivation.Oscillator.KeyAchievable
#print axioms GaussianActivation.Oscillator.KeyAchievable
#check GaussianActivation.Oscillator.keyCapacity
#print axioms GaussianActivation.Oscillator.keyCapacity
#check GaussianActivation.Oscillator.capacity_le
#print axioms GaussianActivation.Oscillator.capacity_le

-- GaussianActivationFull.PartialTranspose
#check GaussianActivation.Oscillator.reflection
#print axioms GaussianActivation.Oscillator.reflection
#check GaussianActivation.Oscillator.isometry_reflection
#print axioms GaussianActivation.Oscillator.isometry_reflection
#check GaussianActivation.Oscillator.conjugationBasis
#print axioms GaussianActivation.Oscillator.conjugationBasis
#check GaussianActivation.Oscillator.Chart.op
#print axioms GaussianActivation.Oscillator.Chart.op
#check GaussianActivation.Oscillator.Chart.op_inner
#print axioms GaussianActivation.Oscillator.Chart.op_inner
#check GaussianActivation.Oscillator.reflection_unitary
#print axioms GaussianActivation.Oscillator.reflection_unitary
#check GaussianActivation.Oscillator.reflectWeyl
#print axioms GaussianActivation.Oscillator.reflectWeyl
#check GaussianActivation.Oscillator.reflect_ket
#print axioms GaussianActivation.Oscillator.reflect_ket
#check GaussianActivation.Oscillator.adjoint_weyl
#print axioms GaussianActivation.Oscillator.adjoint_weyl
#check GaussianActivation.Oscillator.reflection_action
#print axioms GaussianActivation.Oscillator.reflection_action
#check GaussianActivation.Oscillator.Chart.factorA
#print axioms GaussianActivation.Oscillator.Chart.factorA
#check GaussianActivation.Oscillator.Chart.factorB
#print axioms GaussianActivation.Oscillator.Chart.factorB
#check GaussianActivation.Oscillator.Chart.joint
#print axioms GaussianActivation.Oscillator.Chart.joint
#check GaussianActivation.Oscillator.Chart.factorA_vector
#print axioms GaussianActivation.Oscillator.Chart.factorA_vector
#check GaussianActivation.Oscillator.Chart.factorB_vector
#print axioms GaussianActivation.Oscillator.Chart.factorB_vector
#check GaussianActivation.Oscillator.Chart.joint_vector
#print axioms GaussianActivation.Oscillator.Chart.joint_vector
#check GaussianActivation.Oscillator.Chart.by_vectors
#print axioms GaussianActivation.Oscillator.Chart.by_vectors
#check GaussianActivation.Oscillator.Chart.joint_commute
#print axioms GaussianActivation.Oscillator.Chart.joint_commute
#check GaussianActivation.Oscillator.Chart.joint_weyl
#print axioms GaussianActivation.Oscillator.Chart.joint_weyl
#check GaussianActivation.Oscillator.Functional
#print axioms GaussianActivation.Oscillator.Functional
#check GaussianActivation.Oscillator.functional
#print axioms GaussianActivation.Oscillator.functional
#check GaussianActivation.Oscillator.Functional.eq
#print axioms GaussianActivation.Oscillator.Functional.eq
#check GaussianActivation.Oscillator.Functional.pull
#print axioms GaussianActivation.Oscillator.Functional.pull
#check GaussianActivation.Oscillator.Functional.transpose
#print axioms GaussianActivation.Oscillator.Functional.transpose
#check GaussianActivation.Oscillator.Functional.first
#print axioms GaussianActivation.Oscillator.Functional.first
#check GaussianActivation.Oscillator.Functional.second
#print axioms GaussianActivation.Oscillator.Functional.second
#check GaussianActivation.Oscillator.Functional.mult
#print axioms GaussianActivation.Oscillator.Functional.mult
#check GaussianActivation.Oscillator.Functional.sliceA
#print axioms GaussianActivation.Oscillator.Functional.sliceA
#check GaussianActivation.Oscillator.Functional.sliceB
#print axioms GaussianActivation.Oscillator.Functional.sliceB
#check GaussianActivation.Oscillator.switched
#print axioms GaussianActivation.Oscillator.switched
#check GaussianActivation.Oscillator.switched_weyl
#print axioms GaussianActivation.Oscillator.switched_weyl
#check GaussianActivation.Oscillator.Functional.switched_test
#print axioms GaussianActivation.Oscillator.Functional.switched_test
#check GaussianActivation.Oscillator.HasPPT
#print axioms GaussianActivation.Oscillator.HasPPT
#check GaussianActivation.Oscillator.state_ppt_iff
#print axioms GaussianActivation.Oscillator.state_ppt_iff

-- GaussianActivationFull.PhysicalOneWay
#check GaussianActivation.Oscillator.Chart.first_weyl
#print axioms GaussianActivation.Oscillator.Chart.first_weyl
#check GaussianActivation.Oscillator.TransposedExtension
#print axioms GaussianActivation.Oscillator.TransposedExtension
#check GaussianActivation.Oscillator.extension_of_symbols
#print axioms GaussianActivation.Oscillator.extension_of_symbols
#check GaussianActivation.Oscillator.GaussianState
#print axioms GaussianActivation.Oscillator.GaussianState
#check GaussianActivation.Oscillator.gaussian_ppt
#print axioms GaussianActivation.Oscillator.gaussian_ppt
#check GaussianActivation.Oscillator.Extensible
#print axioms GaussianActivation.Oscillator.Extensible
#check GaussianActivation.Oscillator.extensible
#print axioms GaussianActivation.Oscillator.extensible
#check GaussianActivation.Oscillator.both_extensions
#print axioms GaussianActivation.Oscillator.both_extensions
#check GaussianActivation.Oscillator.physical_finite_block
#print axioms GaussianActivation.Oscillator.physical_finite_block
#check GaussianActivation.Oscillator.physical_eventually_one
#print axioms GaussianActivation.Oscillator.physical_eventually_one
#check GaussianActivation.Oscillator.physical_one_way_zero
#print axioms GaussianActivation.Oscillator.physical_one_way_zero

-- GaussianActivationFull.TraceTopology
#check GaussianActivation.Oscillator.traceNorm_scalar
#print axioms GaussianActivation.Oscillator.traceNorm_scalar
#check GaussianActivation.Oscillator.scalar_norm
#print axioms GaussianActivation.Oscillator.scalar_norm
#check GaussianActivation.Oscillator.eval_op
#print axioms GaussianActivation.Oscillator.eval_op
#check GaussianActivation.Oscillator.TraceTopology.instNormSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#print axioms GaussianActivation.Oscillator.TraceTopology.instNormSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#check GaussianActivation.Oscillator.TraceTopology.core
#print axioms GaussianActivation.Oscillator.TraceTopology.core
#check GaussianActivation.Oscillator.TraceTopology.instNormedAddCommGroupSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#print axioms GaussianActivation.Oscillator.TraceTopology.instNormedAddCommGroupSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#check GaussianActivation.Oscillator.TraceTopology.instNormedSpaceComplexSubtypeLinearMapIdOpMemSubmoduleTrace
#print axioms GaussianActivation.Oscillator.TraceTopology.instNormedSpaceComplexSubtypeLinearMapIdOpMemSubmoduleTrace
#check GaussianActivation.Oscillator.trace_norm
#print axioms GaussianActivation.Oscillator.trace_norm
#check GaussianActivation.Oscillator.atOp
#print axioms GaussianActivation.Oscillator.atOp
#check GaussianActivation.Oscillator.atOp_apply
#print axioms GaussianActivation.Oscillator.atOp_apply
#check GaussianActivation.Oscillator.balanced
#print axioms GaussianActivation.Oscillator.balanced
#check GaussianActivation.Oscillator.branches_lp
#print axioms GaussianActivation.Oscillator.branches_lp
#check GaussianActivation.Oscillator.absolute_weak
#print axioms GaussianActivation.Oscillator.absolute_weak
#check GaussianActivation.Oscillator.absolute
#print axioms GaussianActivation.Oscillator.absolute
#check GaussianActivation.Oscillator.TraceTopology.instCompleteSpaceSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#print axioms GaussianActivation.Oscillator.TraceTopology.instCompleteSpaceSubtypeLinearMapComplexIdOpMemSubmoduleTrace
#check GaussianActivation.Oscillator.trace_integral
#print axioms GaussianActivation.Oscillator.trace_integral

-- GaussianActivationFull.Plancherel
#check GaussianActivation.Oscillator.Spectral.Waves
#print axioms GaussianActivation.Oscillator.Spectral.Waves
#check GaussianActivation.Oscillator.Spectral.shift
#print axioms GaussianActivation.Oscillator.Spectral.shift
#check GaussianActivation.Oscillator.Spectral.shift_ae
#print axioms GaussianActivation.Oscillator.Spectral.shift_ae
#check GaussianActivation.Oscillator.Spectral.freq
#print axioms GaussianActivation.Oscillator.Spectral.freq
#check GaussianActivation.Oscillator.Spectral.shift_schwartz
#print axioms GaussianActivation.Oscillator.Spectral.shift_schwartz
#check GaussianActivation.Oscillator.Spectral.shift_fourier_schwartz
#print axioms GaussianActivation.Oscillator.Spectral.shift_fourier_schwartz
#check GaussianActivation.Oscillator.Spectral.shift_fourier
#print axioms GaussianActivation.Oscillator.Spectral.shift_fourier
#check GaussianActivation.Oscillator.Spectral.overlap
#print axioms GaussianActivation.Oscillator.Spectral.overlap
#check GaussianActivation.Oscillator.Spectral.flat
#print axioms GaussianActivation.Oscillator.Spectral.flat
#check GaussianActivation.Oscillator.Spectral.flat_law
#print axioms GaussianActivation.Oscillator.Spectral.flat_law
#check GaussianActivation.Oscillator.Spectral.window_identity
#print axioms GaussianActivation.Oscillator.Spectral.window_identity
#check GaussianActivation.Oscillator.Spectral.window
#print axioms GaussianActivation.Oscillator.Spectral.window
#check GaussianActivation.Oscillator.Spectral.window_lp
#print axioms GaussianActivation.Oscillator.Spectral.window_lp
#check GaussianActivation.Oscillator.Spectral.wave
#print axioms GaussianActivation.Oscillator.Spectral.wave
#check GaussianActivation.Oscillator.Spectral.wave_ae
#print axioms GaussianActivation.Oscillator.Spectral.wave_ae
#check GaussianActivation.Oscillator.Spectral.damp
#print axioms GaussianActivation.Oscillator.Spectral.damp
#check GaussianActivation.Oscillator.Spectral.damp_zero
#print axioms GaussianActivation.Oscillator.Spectral.damp_zero
#check GaussianActivation.Oscillator.Spectral.wave_formula
#print axioms GaussianActivation.Oscillator.Spectral.wave_formula
#check GaussianActivation.Oscillator.Spectral.classical_spectrum
#print axioms GaussianActivation.Oscillator.Spectral.classical_spectrum

-- GaussianActivationFull.Separable
#check GaussianActivation.Oscillator.complex_dual
#print axioms GaussianActivation.Oscillator.complex_dual
#check GaussianActivation.Oscillator.real_dual
#print axioms GaussianActivation.Oscillator.real_dual
#check GaussianActivation.Oscillator.Separable
#print axioms GaussianActivation.Oscillator.Separable
#check GaussianActivation.Oscillator.BlockPositive
#print axioms GaussianActivation.Oscillator.BlockPositive
#check GaussianActivation.Oscillator.separable_iff
#print axioms GaussianActivation.Oscillator.separable_iff
#check GaussianActivation.Oscillator.Linked
#print axioms GaussianActivation.Oscillator.Linked
#check GaussianActivation.Oscillator.EntanglementBreaking
#print axioms GaussianActivation.Oscillator.EntanglementBreaking
#check GaussianActivation.Oscillator.Linked.unique
#print axioms GaussianActivation.Oscillator.Linked.unique
#check GaussianActivation.Oscillator.linked_exists
#print axioms GaussianActivation.Oscillator.linked_exists
#check GaussianActivation.Oscillator.action_linked
#print axioms GaussianActivation.Oscillator.action_linked
#check GaussianActivation.Oscillator.ProductTest
#print axioms GaussianActivation.Oscillator.ProductTest
#check GaussianActivation.Oscillator.BreaksFinite
#print axioms GaussianActivation.Oscillator.BreaksFinite
#check GaussianActivation.Oscillator.entry
#print axioms GaussianActivation.Oscillator.entry
#check GaussianActivation.Oscillator.entry_apply
#print axioms GaussianActivation.Oscillator.entry_apply
#check GaussianActivation.Oscillator.entry_test
#print axioms GaussianActivation.Oscillator.entry_test
#check GaussianActivation.Oscillator.amp_entry
#print axioms GaussianActivation.Oscillator.amp_entry
#check GaussianActivation.Oscillator.reference_sum
#print axioms GaussianActivation.Oscillator.reference_sum
#check GaussianActivation.Oscillator.BreaksFinite.all
#print axioms GaussianActivation.Oscillator.BreaksFinite.all

-- GaussianActivationFull.BreakingTests
#check GaussianActivation.Oscillator.sample
#print axioms GaussianActivation.Oscillator.sample
#check GaussianActivation.Oscillator.sample_dyad
#print axioms GaussianActivation.Oscillator.sample_dyad
#check GaussianActivation.Oscillator.sample_product
#print axioms GaussianActivation.Oscillator.sample_product
#check GaussianActivation.Oscillator.separable_swap
#print axioms GaussianActivation.Oscillator.separable_swap
#check GaussianActivation.Oscillator.breaking_ppt
#print axioms GaussianActivation.Oscillator.breaking_ppt
#check GaussianActivation.Oscillator.symmetricForm
#print axioms GaussianActivation.Oscillator.symmetricForm
#check GaussianActivation.Oscillator.withReal
#print axioms GaussianActivation.Oscillator.withReal
#check GaussianActivation.Oscillator.withReal_re
#print axioms GaussianActivation.Oscillator.withReal_re
#check GaussianActivation.Oscillator.withReal_im
#print axioms GaussianActivation.Oscillator.withReal_im
#check GaussianActivation.Oscillator.withReal_diag
#print axioms GaussianActivation.Oscillator.withReal_diag
#check GaussianActivation.Oscillator.withReal_positive
#print axioms GaussianActivation.Oscillator.withReal_positive
#check GaussianActivation.Oscillator.measured
#print axioms GaussianActivation.Oscillator.measured
#check GaussianActivation.Oscillator.measured_valid
#print axioms GaussianActivation.Oscillator.measured_valid
#check GaussianActivation.Oscillator.measured_action
#print axioms GaussianActivation.Oscillator.measured_action
#check GaussianActivation.Oscillator.prepared
#print axioms GaussianActivation.Oscillator.prepared
#check GaussianActivation.Oscillator.split_action
#print axioms GaussianActivation.Oscillator.split_action

-- GaussianActivationFull.EntanglementBreaking
#check GaussianActivation.Oscillator.continuous_dyad
#print axioms GaussianActivation.Oscillator.continuous_dyad
#check GaussianActivation.Oscillator.Chart.continuous_displace
#print axioms GaussianActivation.Oscillator.Chart.continuous_displace
#check GaussianActivation.Oscillator.Chart.displace_state
#print axioms GaussianActivation.Oscillator.Chart.displace_state
#check GaussianActivation.Oscillator.Chart.modulate
#print axioms GaussianActivation.Oscillator.Chart.modulate
#check GaussianActivation.Oscillator.Chart.modulate_symbol
#print axioms GaussianActivation.Oscillator.Chart.modulate_symbol
#check GaussianActivation.Oscillator.ProductTest.mixed
#print axioms GaussianActivation.Oscillator.ProductTest.mixed
#check GaussianActivation.Oscillator.ProductTest.gram
#print axioms GaussianActivation.Oscillator.ProductTest.gram
#check GaussianActivation.Oscillator.mixture
#print axioms GaussianActivation.Oscillator.mixture
#check GaussianActivation.Oscillator.mixture_integrable
#print axioms GaussianActivation.Oscillator.mixture_integrable
#check GaussianActivation.Oscillator.mixture_eval
#print axioms GaussianActivation.Oscillator.mixture_eval
#check GaussianActivation.Oscillator.prepared_test
#print axioms GaussianActivation.Oscillator.prepared_test
#check GaussianActivation.Oscillator.soften
#print axioms GaussianActivation.Oscillator.soften
#check GaussianActivation.Oscillator.soften_act
#print axioms GaussianActivation.Oscillator.soften_act
#check GaussianActivation.Oscillator.soften_family
#print axioms GaussianActivation.Oscillator.soften_family
#check GaussianActivation.Oscillator.mixture_symbol
#print axioms GaussianActivation.Oscillator.mixture_symbol
#check GaussianActivation.Oscillator.smoothed_finite
#print axioms GaussianActivation.Oscillator.smoothed_finite
#check GaussianActivation.Oscillator.Chart.operator_limit
#print axioms GaussianActivation.Oscillator.Chart.operator_limit
#check GaussianActivation.Oscillator.split_breaking
#print axioms GaussianActivation.Oscillator.split_breaking
#check GaussianActivation.Oscillator.one_mode_breaking
#print axioms GaussianActivation.Oscillator.one_mode_breaking
#check GaussianActivation.Oscillator.breaking_criterion
#print axioms GaussianActivation.Oscillator.breaking_criterion
#check GaussianActivation.Oscillator.minimum
#print axioms GaussianActivation.Oscillator.minimum

-- GaussianActivationFull.Occupation
#check GaussianActivation.Oscillator.Chart.translate_diag
#print axioms GaussianActivation.Oscillator.Chart.translate_diag
#check GaussianActivation.Oscillator.Chart.diagonal_formula
#print axioms GaussianActivation.Oscillator.Chart.diagonal_formula
#check GaussianActivation.Oscillator.Chart.tomography
#print axioms GaussianActivation.Oscillator.Chart.tomography
#check GaussianActivation.Oscillator.Thermal.exponent
#print axioms GaussianActivation.Oscillator.Thermal.exponent
#check GaussianActivation.Oscillator.Thermal.scale
#print axioms GaussianActivation.Oscillator.Thermal.scale
#check GaussianActivation.Oscillator.Thermal.scale_ge
#print axioms GaussianActivation.Oscillator.Thermal.scale_ge
#check GaussianActivation.Oscillator.Thermal.scale_pos
#print axioms GaussianActivation.Oscillator.Thermal.scale_pos
#check GaussianActivation.Oscillator.Thermal.diag_weight
#print axioms GaussianActivation.Oscillator.Thermal.diag_weight
#check GaussianActivation.Oscillator.Thermal.thermal_diag
#print axioms GaussianActivation.Oscillator.Thermal.thermal_diag
#check GaussianActivation.Oscillator.Thermal.ray
#print axioms GaussianActivation.Oscillator.Thermal.ray
#check GaussianActivation.Oscillator.Thermal.ray_one
#print axioms GaussianActivation.Oscillator.Thermal.ray_one
#check GaussianActivation.Oscillator.Thermal.occupation
#print axioms GaussianActivation.Oscillator.Thermal.occupation
#check GaussianActivation.Oscillator.Thermal.orthogonal
#print axioms GaussianActivation.Oscillator.Thermal.orthogonal
#check GaussianActivation.Oscillator.Thermal.spans
#print axioms GaussianActivation.Oscillator.Thermal.spans
#check GaussianActivation.Oscillator.Thermal.numbers
#print axioms GaussianActivation.Oscillator.Thermal.numbers
#check GaussianActivation.Oscillator.Thermal.number_eq
#print axioms GaussianActivation.Oscillator.Thermal.number_eq
#check GaussianActivation.Oscillator.Thermal.sector_pair
#print axioms GaussianActivation.Oscillator.Thermal.sector_pair
#check GaussianActivation.Oscillator.Thermal.poisson
#print axioms GaussianActivation.Oscillator.Thermal.poisson
#check GaussianActivation.Oscillator.Diagonal
#print axioms GaussianActivation.Oscillator.Diagonal
#check GaussianActivation.Oscillator.column
#print axioms GaussianActivation.Oscillator.column
#check GaussianActivation.Oscillator.diagonal_operator
#print axioms GaussianActivation.Oscillator.diagonal_operator
#check GaussianActivation.Oscillator.Diagonal.pairing
#print axioms GaussianActivation.Oscillator.Diagonal.pairing
#check GaussianActivation.Oscillator.Diagonal.mass
#print axioms GaussianActivation.Oscillator.Diagonal.mass
#check GaussianActivation.Oscillator.Diagonal.probability
#print axioms GaussianActivation.Oscillator.Diagonal.probability
#check GaussianActivation.Oscillator.Diagonal.nonneg
#print axioms GaussianActivation.Oscillator.Diagonal.nonneg
#check GaussianActivation.Oscillator.Diagonal.le_one
#print axioms GaussianActivation.Oscillator.Diagonal.le_one

-- GaussianActivationFull.Entropy
#check GaussianActivation.Oscillator.Thermal.ratio
#print axioms GaussianActivation.Oscillator.Thermal.ratio
#check GaussianActivation.Oscillator.Thermal.weight
#print axioms GaussianActivation.Oscillator.Thermal.weight
#check GaussianActivation.Oscillator.Thermal.ratio_mem
#print axioms GaussianActivation.Oscillator.Thermal.ratio_mem
#check GaussianActivation.Oscillator.Thermal.weight_pos
#print axioms GaussianActivation.Oscillator.Thermal.weight_pos
#check GaussianActivation.Oscillator.Thermal.weight_sum
#print axioms GaussianActivation.Oscillator.Thermal.weight_sum
#check GaussianActivation.Oscillator.Thermal.weighted_poisson
#print axioms GaussianActivation.Oscillator.Thermal.weighted_poisson
#check GaussianActivation.Oscillator.Thermal.thermal_spectrum
#print axioms GaussianActivation.Oscillator.Thermal.thermal_spectrum
#check GaussianActivation.Oscillator.Thermal.entropy
#print axioms GaussianActivation.Oscillator.Thermal.entropy
#check GaussianActivation.Oscillator.Thermal.count_sum
#print axioms GaussianActivation.Oscillator.Thermal.count_sum
#check GaussianActivation.Oscillator.Thermal.entropy_ratio
#print axioms GaussianActivation.Oscillator.Thermal.entropy_ratio
#check GaussianActivation.Oscillator.Thermal.entropy_sum
#print axioms GaussianActivation.Oscillator.Thermal.entropy_sum
#check GaussianActivation.Oscillator.HasEntropy
#print axioms GaussianActivation.Oscillator.HasEntropy
#check GaussianActivation.Oscillator.hasSum_joint
#print axioms GaussianActivation.Oscillator.hasSum_joint
#check GaussianActivation.Oscillator.entropy_transfer
#print axioms GaussianActivation.Oscillator.entropy_transfer
#check GaussianActivation.Oscillator.Diagonal.hasSum_entropy
#print axioms GaussianActivation.Oscillator.Diagonal.hasSum_entropy
#check GaussianActivation.Oscillator.HasEntropy.unique
#print axioms GaussianActivation.Oscillator.HasEntropy.unique
#check GaussianActivation.Oscillator.HasEntropy.nonneg
#print axioms GaussianActivation.Oscillator.HasEntropy.nonneg
#check GaussianActivation.Oscillator.Thermal.thermal_entropy
#print axioms GaussianActivation.Oscillator.Thermal.thermal_entropy
#check GaussianActivation.Oscillator.entropy_add
#print axioms GaussianActivation.Oscillator.entropy_add

-- GaussianActivationFull.TensorEntropy
#check GaussianActivation.Oscillator.Tensor.double_orthogonal
#print axioms GaussianActivation.Oscillator.Tensor.double_orthogonal
#check GaussianActivation.Oscillator.Tensor.double_total
#print axioms GaussianActivation.Oscillator.Tensor.double_total
#check GaussianActivation.Oscillator.Tensor.double
#print axioms GaussianActivation.Oscillator.Tensor.double
#check GaussianActivation.Oscillator.Tensor.double_apply
#print axioms GaussianActivation.Oscillator.Tensor.double_apply
#check GaussianActivation.Oscillator.transport
#print axioms GaussianActivation.Oscillator.transport
#check GaussianActivation.Oscillator.transport_apply
#print axioms GaussianActivation.Oscillator.transport_apply
#check GaussianActivation.Oscillator.Diagonal.unitary
#print axioms GaussianActivation.Oscillator.Diagonal.unitary
#check GaussianActivation.Oscillator.HasEntropy.unitary
#print axioms GaussianActivation.Oscillator.HasEntropy.unitary
#check GaussianActivation.Oscillator.Chart.jointBasis
#print axioms GaussianActivation.Oscillator.Chart.jointBasis
#check GaussianActivation.Oscillator.Chart.jointBasis_apply
#print axioms GaussianActivation.Oscillator.Chart.jointBasis_apply
#check GaussianActivation.Oscillator.Chart.jointBasis_expectation
#print axioms GaussianActivation.Oscillator.Chart.jointBasis_expectation
#check GaussianActivation.Oscillator.Chart.symbol_sum
#print axioms GaussianActivation.Oscillator.Chart.symbol_sum
#check GaussianActivation.Oscillator.Chart.pairing_product
#print axioms GaussianActivation.Oscillator.Chart.pairing_product
#check GaussianActivation.Oscillator.Chart.product_spectrum
#print axioms GaussianActivation.Oscillator.Chart.product_spectrum
#check GaussianActivation.Oscillator.Chart.product_state
#print axioms GaussianActivation.Oscillator.Chart.product_state
#check GaussianActivation.Oscillator.Chart.product_entropy
#print axioms GaussianActivation.Oscillator.Chart.product_entropy

-- GaussianActivationFull.Implementation
#check GaussianActivation.Oscillator.Chart.Relabel
#print axioms GaussianActivation.Oscillator.Chart.Relabel
#check GaussianActivation.Oscillator.Chart.Relabel.offset
#print axioms GaussianActivation.Oscillator.Chart.Relabel.offset
#check GaussianActivation.Oscillator.Chart.Relabel.norm_offset
#print axioms GaussianActivation.Oscillator.Chart.Relabel.norm_offset
#check GaussianActivation.Oscillator.Chart.Relabel.unit
#print axioms GaussianActivation.Oscillator.Chart.Relabel.unit
#check GaussianActivation.Oscillator.Chart.Relabel.twist
#print axioms GaussianActivation.Oscillator.Chart.Relabel.twist
#check GaussianActivation.Oscillator.Chart.intertwining_isometry
#print axioms GaussianActivation.Oscillator.Chart.intertwining_isometry
#check GaussianActivation.Oscillator.Chart.Relabel.surjective
#print axioms GaussianActivation.Oscillator.Chart.Relabel.surjective
#check GaussianActivation.Oscillator.Chart.implement
#print axioms GaussianActivation.Oscillator.Chart.implement
#check GaussianActivation.Oscillator.Chart.Implements
#print axioms GaussianActivation.Oscillator.Chart.Implements
#check GaussianActivation.Oscillator.Chart.implemented_symbol
#print axioms GaussianActivation.Oscillator.Chart.implemented_symbol
#check GaussianActivation.Oscillator.Chart.relabel_entropy
#print axioms GaussianActivation.Oscillator.Chart.relabel_entropy

-- GaussianActivationFull.Exchange
#check GaussianActivation.Oscillator.Tensor.reverse
#print axioms GaussianActivation.Oscillator.Tensor.reverse
#check GaussianActivation.Oscillator.reverse_coord
#print axioms GaussianActivation.Oscillator.reverse_coord
#check GaussianActivation.Oscillator.reverse_gram
#print axioms GaussianActivation.Oscillator.reverse_gram
#check GaussianActivation.Oscillator.reverse_pair
#print axioms GaussianActivation.Oscillator.reverse_pair
#check GaussianActivation.Oscillator.gram_eigen
#print axioms GaussianActivation.Oscillator.gram_eigen
#check GaussianActivation.Oscillator.schmidt_entropy
#print axioms GaussianActivation.Oscillator.schmidt_entropy
#check GaussianActivation.Oscillator.Chart.left_weyl
#print axioms GaussianActivation.Oscillator.Chart.left_weyl
#check GaussianActivation.Oscillator.Chart.right_weyl
#print axioms GaussianActivation.Oscillator.Chart.right_weyl
#check GaussianActivation.Oscillator.Chart.pure_outputs
#print axioms GaussianActivation.Oscillator.Chart.pure_outputs
#check GaussianActivation.Oscillator.adjoint_left_inverse
#print axioms GaussianActivation.Oscillator.adjoint_left_inverse
#check GaussianActivation.Oscillator.match_gram
#print axioms GaussianActivation.Oscillator.match_gram
#check GaussianActivation.Oscillator.dyad_map
#print axioms GaussianActivation.Oscillator.dyad_map
#check GaussianActivation.Oscillator.dyad_range
#print axioms GaussianActivation.Oscillator.dyad_range

-- GaussianActivationFull.Information
#check GaussianActivation.Oscillator.mass_through
#print axioms GaussianActivation.Oscillator.mass_through
#check GaussianActivation.Oscillator.same_gram_entropy
#print axioms GaussianActivation.Oscillator.same_gram_entropy
#check GaussianActivation.Oscillator.complement_basis
#print axioms GaussianActivation.Oscillator.complement_basis
#check GaussianActivation.Oscillator.exchangeColumns
#print axioms GaussianActivation.Oscillator.exchangeColumns
#check GaussianActivation.Oscillator.complement_columns
#print axioms GaussianActivation.Oscillator.complement_columns
#check GaussianActivation.Oscillator.exchange_gram
#print axioms GaussianActivation.Oscillator.exchange_gram
#check GaussianActivation.Oscillator.Information
#print axioms GaussianActivation.Oscillator.Information
#check GaussianActivation.Oscillator.exchange_unique
#print axioms GaussianActivation.Oscillator.exchange_unique
#check GaussianActivation.Oscillator.Information.unique
#print axioms GaussianActivation.Oscillator.Information.unique
#check GaussianActivation.Oscillator.Chart.stinespringMap
#print axioms GaussianActivation.Oscillator.Chart.stinespringMap
#check GaussianActivation.Oscillator.Chart.receiver_symbol
#print axioms GaussianActivation.Oscillator.Chart.receiver_symbol
#check GaussianActivation.Oscillator.Chart.environment_symbol
#print axioms GaussianActivation.Oscillator.Chart.environment_symbol
#check GaussianActivation.Oscillator.Chart.undo
#print axioms GaussianActivation.Oscillator.Chart.undo
#check GaussianActivation.Oscillator.Chart.joint_information
#print axioms GaussianActivation.Oscillator.Chart.joint_information

-- GaussianActivationFull.Area
#check GaussianActivation.Williamson.Canonical
#print axioms GaussianActivation.Williamson.Canonical
#check GaussianActivation.Williamson.Definite
#print axioms GaussianActivation.Williamson.Definite
#check GaussianActivation.Williamson.Definite.nonneg
#print axioms GaussianActivation.Williamson.Definite.nonneg
#check GaussianActivation.Williamson.cov_nonneg
#print axioms GaussianActivation.Williamson.cov_nonneg
#check GaussianActivation.Williamson.double_nonneg
#print axioms GaussianActivation.Williamson.double_nonneg
#check GaussianActivation.Williamson.definite_of_covers
#print axioms GaussianActivation.Williamson.definite_of_covers
#check GaussianActivation.Williamson.scalar_alt
#print axioms GaussianActivation.Williamson.scalar_alt
#check GaussianActivation.Williamson.scaled_cover
#print axioms GaussianActivation.Williamson.scaled_cover
#check GaussianActivation.Williamson.double_definite
#print axioms GaussianActivation.Williamson.double_definite
#check GaussianActivation.Williamson.continuous_form
#print axioms GaussianActivation.Williamson.continuous_form
#check GaussianActivation.Williamson.size
#print axioms GaussianActivation.Williamson.size
#check GaussianActivation.Williamson.size_pos
#print axioms GaussianActivation.Williamson.size_pos
#check GaussianActivation.Williamson.area
#print axioms GaussianActivation.Williamson.area
#check GaussianActivation.Williamson.area_scale
#print axioms GaussianActivation.Williamson.area_scale
#check GaussianActivation.Williamson.area_max
#print axioms GaussianActivation.Williamson.area_max
#check GaussianActivation.Williamson.Pair
#print axioms GaussianActivation.Williamson.Pair
#check GaussianActivation.Williamson.sharp_bound
#print axioms GaussianActivation.Williamson.sharp_bound
#check GaussianActivation.Williamson.pair_exists
#print axioms GaussianActivation.Williamson.pair_exists
#check GaussianActivation.Williamson.Pair.ge
#print axioms GaussianActivation.Williamson.Pair.ge

-- GaussianActivationFull.Plane
#check GaussianActivation.Williamson.axes
#print axioms GaussianActivation.Williamson.axes
#check GaussianActivation.Williamson.axes_re
#print axioms GaussianActivation.Williamson.axes_re
#check GaussianActivation.Williamson.axes_im
#print axioms GaussianActivation.Williamson.axes_im
#check GaussianActivation.Williamson.place
#print axioms GaussianActivation.Williamson.place
#check GaussianActivation.Williamson.place_apply
#print axioms GaussianActivation.Williamson.place_apply
#check GaussianActivation.Williamson.Pair.coordinates
#print axioms GaussianActivation.Williamson.Pair.coordinates
#check GaussianActivation.Williamson.split
#print axioms GaussianActivation.Williamson.split
#check GaussianActivation.Williamson.planeKer
#print axioms GaussianActivation.Williamson.planeKer
#check GaussianActivation.Williamson.Pair.splitOff
#print axioms GaussianActivation.Williamson.Pair.splitOff
#check GaussianActivation.Williamson.Pair.dimension
#print axioms GaussianActivation.Williamson.Pair.dimension
#check GaussianActivation.Williamson.from_ker
#print axioms GaussianActivation.Williamson.from_ker
#check GaussianActivation.Williamson.ker_zero
#print axioms GaussianActivation.Williamson.ker_zero
#check GaussianActivation.Williamson.restrict
#print axioms GaussianActivation.Williamson.restrict
#check GaussianActivation.Williamson.Definite.restrict
#print axioms GaussianActivation.Williamson.Definite.restrict
#check GaussianActivation.Williamson.Pair.canonical_restrict
#print axioms GaussianActivation.Williamson.Pair.canonical_restrict
#check GaussianActivation.Williamson.Pair.J_place
#print axioms GaussianActivation.Williamson.Pair.J_place
#check GaussianActivation.Williamson.Pair.W_place
#print axioms GaussianActivation.Williamson.Pair.W_place
#check GaussianActivation.Williamson.Pair.W_zero
#print axioms GaussianActivation.Williamson.Pair.W_zero
#check GaussianActivation.Williamson.Pair.split_gram
#print axioms GaussianActivation.Williamson.Pair.split_gram

-- GaussianActivationFull.Reduction
#check GaussianActivation.Williamson.Reduction
#print axioms GaussianActivation.Williamson.Reduction
#check GaussianActivation.Williamson.prepend
#print axioms GaussianActivation.Williamson.prepend
#check GaussianActivation.Williamson.prepend_zero
#print axioms GaussianActivation.Williamson.prepend_zero
#check GaussianActivation.Williamson.prepend_succ
#print axioms GaussianActivation.Williamson.prepend_succ
#check GaussianActivation.Williamson.reduce_step
#print axioms GaussianActivation.Williamson.reduce_step
#check GaussianActivation.Williamson.reduction_aux
#print axioms GaussianActivation.Williamson.reduction_aux
#check GaussianActivation.Williamson.williamson
#print axioms GaussianActivation.Williamson.williamson
#check GaussianActivation.Williamson.darboux
#print axioms GaussianActivation.Williamson.darboux

-- GaussianActivationFull.Symplectic
#check GaussianActivation.Williamson.metric
#print axioms GaussianActivation.Williamson.metric
#check GaussianActivation.Williamson.omega
#print axioms GaussianActivation.Williamson.omega
#check GaussianActivation.Williamson.metric_eq
#print axioms GaussianActivation.Williamson.metric_eq
#check GaussianActivation.Williamson.omega_eq
#print axioms GaussianActivation.Williamson.omega_eq
#check GaussianActivation.Williamson.metric_self
#print axioms GaussianActivation.Williamson.metric_self
#check GaussianActivation.Williamson.metric_definite
#print axioms GaussianActivation.Williamson.metric_definite
#check GaussianActivation.Williamson.omega_canonical
#print axioms GaussianActivation.Williamson.omega_canonical
#check GaussianActivation.Williamson.vacuum_cover
#print axioms GaussianActivation.Williamson.vacuum_cover
#check GaussianActivation.Williamson.Quad
#print axioms GaussianActivation.Williamson.Quad
#check GaussianActivation.Williamson.unpack
#print axioms GaussianActivation.Williamson.unpack
#check GaussianActivation.Williamson.omega_quad
#print axioms GaussianActivation.Williamson.omega_quad
#check GaussianActivation.Williamson.metric_quad
#print axioms GaussianActivation.Williamson.metric_quad
#check GaussianActivation.Williamson.dimension
#print axioms GaussianActivation.Williamson.dimension
#check GaussianActivation.Williamson.Reduction.quad
#print axioms GaussianActivation.Williamson.Reduction.quad
#check GaussianActivation.Williamson.Reduction.canonical
#print axioms GaussianActivation.Williamson.Reduction.canonical
#check GaussianActivation.Williamson.Reduction.floor
#print axioms GaussianActivation.Williamson.Reduction.floor
#check GaussianActivation.Williamson.Reduction.floor_le
#print axioms GaussianActivation.Williamson.Reduction.floor_le
#check GaussianActivation.Williamson.Reduction.floor_cover
#print axioms GaussianActivation.Williamson.Reduction.floor_cover

-- GaussianActivationFull.GaussianState
#check GaussianActivation.Oscillator.pure_entropy
#print axioms GaussianActivation.Oscillator.pure_entropy
#check GaussianActivation.Williamson.change
#print axioms GaussianActivation.Williamson.change
#check GaussianActivation.Williamson.change_gain
#print axioms GaussianActivation.Williamson.change_gain
#check GaussianActivation.Williamson.change_shift
#print axioms GaussianActivation.Williamson.change_shift
#check GaussianActivation.Williamson.characteristic
#print axioms GaussianActivation.Williamson.characteristic
#check GaussianActivation.Williamson.HasGaussian
#print axioms GaussianActivation.Williamson.HasGaussian
#check GaussianActivation.Williamson.gaussian_exists
#print axioms GaussianActivation.Williamson.gaussian_exists
#check GaussianActivation.Williamson.entropy_move
#print axioms GaussianActivation.Williamson.entropy_move
#check GaussianActivation.Williamson.thermal_state
#print axioms GaussianActivation.Williamson.thermal_state

-- GaussianActivationFull.GaussianSpectrum
#check GaussianActivation.Williamson.quadChart
#print axioms GaussianActivation.Williamson.quadChart
#check GaussianActivation.Williamson.oneChart
#print axioms GaussianActivation.Williamson.oneChart
#check GaussianActivation.Williamson.splitModes
#print axioms GaussianActivation.Williamson.splitModes
#check GaussianActivation.Williamson.split_zero
#print axioms GaussianActivation.Williamson.split_zero
#check GaussianActivation.Williamson.split_succ
#print axioms GaussianActivation.Williamson.split_succ
#check GaussianActivation.Williamson.split_omega
#print axioms GaussianActivation.Williamson.split_omega
#check GaussianActivation.Williamson.thermalValue
#print axioms GaussianActivation.Williamson.thermalValue
#check GaussianActivation.Williamson.thermal_split
#print axioms GaussianActivation.Williamson.thermal_split
#check GaussianActivation.Williamson.vacuum_entropy
#print axioms GaussianActivation.Williamson.vacuum_entropy
#check GaussianActivation.Williamson.vacuum_characteristic
#print axioms GaussianActivation.Williamson.vacuum_characteristic
#check GaussianActivation.Williamson.Diag
#print axioms GaussianActivation.Williamson.Diag
#check GaussianActivation.Williamson.diag_step
#print axioms GaussianActivation.Williamson.diag_step
#check GaussianActivation.Williamson.empty_diag
#print axioms GaussianActivation.Williamson.empty_diag
#check GaussianActivation.Williamson.diagonal_exists
#print axioms GaussianActivation.Williamson.diagonal_exists
#check GaussianActivation.Williamson.entropy_of_reduction
#print axioms GaussianActivation.Williamson.entropy_of_reduction
#check GaussianActivation.Williamson.pure_change
#print axioms GaussianActivation.Williamson.pure_change
#check GaussianActivation.Williamson.pure_floor
#print axioms GaussianActivation.Williamson.pure_floor
#check GaussianActivation.Williamson.smaller_pure
#print axioms GaussianActivation.Williamson.smaller_pure

-- GaussianActivationFull.ThermalIntegral
#check GaussianActivation.Williamson.interval
#print axioms GaussianActivation.Williamson.interval
#check GaussianActivation.Williamson.logPair
#print axioms GaussianActivation.Williamson.logPair
#check GaussianActivation.Williamson.sub_integrable
#print axioms GaussianActivation.Williamson.sub_integrable
#check GaussianActivation.Williamson.add_integrable
#print axioms GaussianActivation.Williamson.add_integrable
#check GaussianActivation.Williamson.pair_integrable
#print axioms GaussianActivation.Williamson.pair_integrable
#check GaussianActivation.Williamson.integral_pair
#print axioms GaussianActivation.Williamson.integral_pair
#check GaussianActivation.Williamson.split_log
#print axioms GaussianActivation.Williamson.split_log
#check GaussianActivation.Williamson.entropy_pair
#print axioms GaussianActivation.Williamson.entropy_pair
#check GaussianActivation.Williamson.poly
#print axioms GaussianActivation.Williamson.poly
#check GaussianActivation.Williamson.piece_positive
#print axioms GaussianActivation.Williamson.piece_positive
#check GaussianActivation.Williamson.poly_positive
#print axioms GaussianActivation.Williamson.poly_positive
#check GaussianActivation.Williamson.log_poly
#print axioms GaussianActivation.Williamson.log_poly
#check GaussianActivation.Williamson.integrable_poly
#print axioms GaussianActivation.Williamson.integrable_poly
#check GaussianActivation.Williamson.entropy_integral
#print axioms GaussianActivation.Williamson.entropy_integral

-- GaussianActivationFull.Pencil
#check GaussianActivation.Williamson.combine
#print axioms GaussianActivation.Williamson.combine
#check GaussianActivation.Williamson.pencil
#print axioms GaussianActivation.Williamson.pencil
#check GaussianActivation.Williamson.skewMatrix
#print axioms GaussianActivation.Williamson.skewMatrix
#check GaussianActivation.Williamson.pencil_apply
#print axioms GaussianActivation.Williamson.pencil_apply
#check GaussianActivation.Williamson.cell
#print axioms GaussianActivation.Williamson.cell
#check GaussianActivation.Williamson.parts
#print axioms GaussianActivation.Williamson.parts
#check GaussianActivation.Williamson.det_cell
#print axioms GaussianActivation.Williamson.det_cell
#check GaussianActivation.Williamson.cell_pair
#print axioms GaussianActivation.Williamson.cell_pair
#check GaussianActivation.Williamson.components
#print axioms GaussianActivation.Williamson.components
#check GaussianActivation.Williamson.factor
#print axioms GaussianActivation.Williamson.factor
#check GaussianActivation.Williamson.det_full
#print axioms GaussianActivation.Williamson.det_full
#check GaussianActivation.Williamson.det_coord
#print axioms GaussianActivation.Williamson.det_coord
#check GaussianActivation.Williamson.det_pencil
#print axioms GaussianActivation.Williamson.det_pencil
#check GaussianActivation.Williamson.det_skew_ne
#print axioms GaussianActivation.Williamson.det_skew_ne

-- GaussianActivationFull.Response
#check GaussianActivation.Williamson.Solve
#print axioms GaussianActivation.Williamson.Solve
#check GaussianActivation.Williamson.Definite.surj
#print axioms GaussianActivation.Williamson.Definite.surj
#check GaussianActivation.Williamson.solve
#print axioms GaussianActivation.Williamson.solve
#check GaussianActivation.Williamson.Solve.imag
#print axioms GaussianActivation.Williamson.Solve.imag
#check GaussianActivation.Williamson.Solve.self
#print axioms GaussianActivation.Williamson.Solve.self
#check GaussianActivation.Williamson.Solve.maximal
#print axioms GaussianActivation.Williamson.Solve.maximal
#check GaussianActivation.Williamson.addDirection
#print axioms GaussianActivation.Williamson.addDirection
#check GaussianActivation.Williamson.addDirection_val
#print axioms GaussianActivation.Williamson.addDirection_val
#check GaussianActivation.Williamson.addDirection_cover
#print axioms GaussianActivation.Williamson.addDirection_cover
#check GaussianActivation.Williamson.det_update
#print axioms GaussianActivation.Williamson.det_update
#check GaussianActivation.Williamson.recombine
#print axioms GaussianActivation.Williamson.recombine
#check GaussianActivation.Williamson.expansion
#print axioms GaussianActivation.Williamson.expansion
#check GaussianActivation.Williamson.expand_pair
#print axioms GaussianActivation.Williamson.expand_pair
#check GaussianActivation.Williamson.Solve.expanded
#print axioms GaussianActivation.Williamson.Solve.expanded
#check GaussianActivation.Williamson.Solve.ratio
#print axioms GaussianActivation.Williamson.Solve.ratio

-- GaussianActivationFull.Projection
#check GaussianActivation.Williamson.directions
#print axioms GaussianActivation.Williamson.directions
#check GaussianActivation.Williamson.increasing
#print axioms GaussianActivation.Williamson.increasing
#check GaussianActivation.Williamson.Canonical.bijective
#print axioms GaussianActivation.Williamson.Canonical.bijective
#check GaussianActivation.Williamson.proj
#print axioms GaussianActivation.Williamson.proj
#check GaussianActivation.Williamson.proj_val
#print axioms GaussianActivation.Williamson.proj_val
#check GaussianActivation.Williamson.proj_right
#print axioms GaussianActivation.Williamson.proj_right
#check GaussianActivation.Williamson.orthKer
#print axioms GaussianActivation.Williamson.orthKer
#check GaussianActivation.Williamson.orth_right
#print axioms GaussianActivation.Williamson.orth_right
#check GaussianActivation.Williamson.orth_iff
#print axioms GaussianActivation.Williamson.orth_iff
#check GaussianActivation.Williamson.orth_canonical
#print axioms GaussianActivation.Williamson.orth_canonical

-- GaussianActivationFull.GaussianDilation
#check GaussianActivation.Williamson.PairSpace
#print axioms GaussianActivation.Williamson.PairSpace
#check GaussianActivation.Williamson.pair
#print axioms GaussianActivation.Williamson.pair
#check GaussianActivation.Williamson.left
#print axioms GaussianActivation.Williamson.left
#check GaussianActivation.Williamson.right
#print axioms GaussianActivation.Williamson.right
#check GaussianActivation.Williamson.pairMap
#print axioms GaussianActivation.Williamson.pairMap
#check GaussianActivation.Williamson.pairMap_val
#print axioms GaussianActivation.Williamson.pairMap_val
#check GaussianActivation.Williamson.omega_pair
#print axioms GaussianActivation.Williamson.omega_pair
#check GaussianActivation.Williamson.omega_parts
#print axioms GaussianActivation.Williamson.omega_parts
#check GaussianActivation.Williamson.complete_rows
#print axioms GaussianActivation.Williamson.complete_rows
#check GaussianActivation.Williamson.Dilation
#print axioms GaussianActivation.Williamson.Dilation
#check GaussianActivation.Williamson.gram_parts
#print axioms GaussianActivation.Williamson.gram_parts
#check GaussianActivation.Williamson.dilation
#print axioms GaussianActivation.Williamson.dilation
#check GaussianActivation.Williamson.Dilation.env
#print axioms GaussianActivation.Williamson.Dilation.env
#check GaussianActivation.Williamson.Dilation.input
#print axioms GaussianActivation.Williamson.Dilation.input
#check GaussianActivation.Williamson.Dilation.extra
#print axioms GaussianActivation.Williamson.Dilation.extra
#check GaussianActivation.Williamson.Dilation.test
#print axioms GaussianActivation.Williamson.Dilation.test
#check GaussianActivation.Williamson.Dilation.canonical
#print axioms GaussianActivation.Williamson.Dilation.canonical
#check GaussianActivation.Williamson.Dilation.imag
#print axioms GaussianActivation.Williamson.Dilation.imag
#check GaussianActivation.Williamson.Dilation.onto
#print axioms GaussianActivation.Williamson.Dilation.onto
#check GaussianActivation.Williamson.output
#print axioms GaussianActivation.Williamson.output
#check GaussianActivation.Williamson.output_apply
#print axioms GaussianActivation.Williamson.output_apply
#check GaussianActivation.Williamson.output_cover
#print axioms GaussianActivation.Williamson.output_cover
#check GaussianActivation.Williamson.Dilation.receiver
#print axioms GaussianActivation.Williamson.Dilation.receiver
#check GaussianActivation.Williamson.Dilation.environment
#print axioms GaussianActivation.Williamson.Dilation.environment
#check GaussianActivation.Williamson.Dilation.rc
#print axioms GaussianActivation.Williamson.Dilation.rc
#check GaussianActivation.Williamson.Dilation.ec
#print axioms GaussianActivation.Williamson.Dilation.ec
#check GaussianActivation.Williamson.output_add
#print axioms GaussianActivation.Williamson.output_add

-- GaussianActivationFull.GaussianIsometry
#check GaussianActivation.Williamson.extend_tests
#print axioms GaussianActivation.Williamson.extend_tests
#check GaussianActivation.Williamson.withVac
#print axioms GaussianActivation.Williamson.withVac
#check GaussianActivation.Williamson.withVac_apply
#print axioms GaussianActivation.Williamson.withVac_apply
#check GaussianActivation.Williamson.vacuum_isometry
#print axioms GaussianActivation.Williamson.vacuum_isometry
#check GaussianActivation.Williamson.Acts
#print axioms GaussianActivation.Williamson.Acts
#check GaussianActivation.Williamson.acts_iff
#print axioms GaussianActivation.Williamson.acts_iff
#check GaussianActivation.Williamson.acts_exists
#print axioms GaussianActivation.Williamson.acts_exists
#check GaussianActivation.Williamson.Dilation.gain_noise
#print axioms GaussianActivation.Williamson.Dilation.gain_noise
#check GaussianActivation.Williamson.Dilation.gaussian_output
#print axioms GaussianActivation.Williamson.Dilation.gaussian_output
#check GaussianActivation.Williamson.Dilation.two_symbols
#print axioms GaussianActivation.Williamson.Dilation.two_symbols
#check GaussianActivation.Williamson.Dilation.extra_symbol
#print axioms GaussianActivation.Williamson.Dilation.extra_symbol

-- GaussianActivationFull.GaussianInformation
#check GaussianActivation.Williamson.count
#print axioms GaussianActivation.Williamson.count
#check GaussianActivation.Williamson.spec
#print axioms GaussianActivation.Williamson.spec
#check GaussianActivation.Williamson.spec_ge
#print axioms GaussianActivation.Williamson.spec_ge
#check GaussianActivation.Williamson.count_eq
#print axioms GaussianActivation.Williamson.count_eq
#check GaussianActivation.Williamson.spectralEntropy
#print axioms GaussianActivation.Williamson.spectralEntropy
#check GaussianActivation.Williamson.discriminant
#print axioms GaussianActivation.Williamson.discriminant
#check GaussianActivation.Williamson.spectral
#print axioms GaussianActivation.Williamson.spectral
#check GaussianActivation.Williamson.spectral_integral
#print axioms GaussianActivation.Williamson.spectral_integral
#check GaussianActivation.Williamson.integrable_discriminant
#print axioms GaussianActivation.Williamson.integrable_discriminant
#check GaussianActivation.Williamson.discriminant_pos
#print axioms GaussianActivation.Williamson.discriminant_pos
#check GaussianActivation.Williamson.Dilation.info
#print axioms GaussianActivation.Williamson.Dilation.info
#check GaussianActivation.Williamson.Dilation.physical
#print axioms GaussianActivation.Williamson.Dilation.physical
#check GaussianActivation.Williamson.Dilation.pure_zero
#print axioms GaussianActivation.Williamson.Dilation.pure_zero

-- GaussianActivationFull.Skew
#check GaussianActivation.Williamson.HasGaussian.uncertainty
#print axioms GaussianActivation.Williamson.HasGaussian.uncertainty
#check GaussianActivation.GaussianInputs.cost
#print axioms GaussianActivation.GaussianInputs.cost
#check GaussianActivation.GaussianInputs.pull
#print axioms GaussianActivation.GaussianInputs.pull
#check GaussianActivation.GaussianInputs.defect
#print axioms GaussianActivation.GaussianInputs.defect
#check GaussianActivation.GaussianInputs.pull_val
#print axioms GaussianActivation.GaussianInputs.pull_val
#check GaussianActivation.GaussianInputs.defect_val
#print axioms GaussianActivation.GaussianInputs.defect_val
#check GaussianActivation.GaussianInputs.pull_alt
#print axioms GaussianActivation.GaussianInputs.pull_alt
#check GaussianActivation.GaussianInputs.defect_alt
#print axioms GaussianActivation.GaussianInputs.defect_alt
#check GaussianActivation.GaussianInputs.cp_cover
#print axioms GaussianActivation.GaussianInputs.cp_cover
#check GaussianActivation.GaussianInputs.ppt_cover
#print axioms GaussianActivation.GaussianInputs.ppt_cover
#check GaussianActivation.GaussianInputs.ppt_noise
#print axioms GaussianActivation.GaussianInputs.ppt_noise
#check GaussianActivation.GaussianInputs.SkewTest
#print axioms GaussianActivation.GaussianInputs.SkewTest
#check GaussianActivation.GaussianInputs.Good
#print axioms GaussianActivation.GaussianInputs.Good
#check GaussianActivation.GaussianInputs.ppt_skew
#print axioms GaussianActivation.GaussianInputs.ppt_skew
#check GaussianActivation.GaussianInputs.good_ppt
#print axioms GaussianActivation.GaussianInputs.good_ppt

-- GaussianActivationFull.Products
#check GaussianActivation.GaussianInputs.quadratic
#print axioms GaussianActivation.GaussianInputs.quadratic
#check GaussianActivation.GaussianInputs.contraction
#print axioms GaussianActivation.GaussianInputs.contraction
#check GaussianActivation.GaussianInputs.scalar_skew
#print axioms GaussianActivation.GaussianInputs.scalar_skew
#check GaussianActivation.GaussianInputs.omega_le
#print axioms GaussianActivation.GaussianInputs.omega_le
#check GaussianActivation.GaussianInputs.scalar_area
#print axioms GaussianActivation.GaussianInputs.scalar_area
#check GaussianActivation.GaussianInputs.phase_pull
#print axioms GaussianActivation.GaussianInputs.phase_pull
#check GaussianActivation.GaussianInputs.phase_diag
#print axioms GaussianActivation.GaussianInputs.phase_diag
#check GaussianActivation.GaussianInputs.good_phase
#print axioms GaussianActivation.GaussianInputs.good_phase
#check GaussianActivation.GaussianInputs.box
#print axioms GaussianActivation.GaussianInputs.box
#check GaussianActivation.GaussianInputs.box_gain
#print axioms GaussianActivation.GaussianInputs.box_gain
#check GaussianActivation.GaussianInputs.box_noise
#print axioms GaussianActivation.GaussianInputs.box_noise
#check GaussianActivation.GaussianInputs.box_pull
#print axioms GaussianActivation.GaussianInputs.box_pull
#check GaussianActivation.GaussianInputs.box_defect
#print axioms GaussianActivation.GaussianInputs.box_defect
#check GaussianActivation.GaussianInputs.box_cp
#print axioms GaussianActivation.GaussianInputs.box_cp
#check GaussianActivation.GaussianInputs.Good.prod
#print axioms GaussianActivation.GaussianInputs.Good.prod
#check GaussianActivation.GaussianInputs.Factors
#print axioms GaussianActivation.GaussianInputs.Factors
#check GaussianActivation.GaussianInputs.Factors.good
#print axioms GaussianActivation.GaussianInputs.Factors.good

-- GaussianActivationFull.ResponseOrder
#check GaussianActivation.GaussianInputs.p
#print axioms GaussianActivation.GaussianInputs.p
#check GaussianActivation.GaussianInputs.q
#print axioms GaussianActivation.GaussianInputs.q
#check GaussianActivation.GaussianInputs.p_val
#print axioms GaussianActivation.GaussianInputs.p_val
#check GaussianActivation.GaussianInputs.q_val
#print axioms GaussianActivation.GaussianInputs.q_val
#check GaussianActivation.GaussianInputs.vacuum_cost
#print axioms GaussianActivation.GaussianInputs.vacuum_cost
#check GaussianActivation.GaussianInputs.in_interval
#print axioms GaussianActivation.GaussianInputs.in_interval
#check GaussianActivation.GaussianInputs.Dilation_imag
#print axioms GaussianActivation.GaussianInputs.Dilation_imag
#check GaussianActivation.GaussianInputs.vacuum_trial
#print axioms GaussianActivation.GaussianInputs.vacuum_trial
#check GaussianActivation.GaussianInputs.cost_smul
#print axioms GaussianActivation.GaussianInputs.cost_smul
#check GaussianActivation.GaussianInputs.bound_trial
#print axioms GaussianActivation.GaussianInputs.bound_trial
#check GaussianActivation.GaussianInputs.trial
#print axioms GaussianActivation.GaussianInputs.trial
#check GaussianActivation.GaussianInputs.responses
#print axioms GaussianActivation.GaussianInputs.responses
#check GaussianActivation.GaussianInputs.single_ratio
#print axioms GaussianActivation.GaussianInputs.single_ratio
#check GaussianActivation.GaussianInputs.ratio_step
#print axioms GaussianActivation.GaussianInputs.ratio_step

-- GaussianActivationFull.GaussianInputs
#check GaussianActivation.GaussianInputs.information_step
#print axioms GaussianActivation.GaussianInputs.information_step
#check GaussianActivation.GaussianInputs.monotone_info
#print axioms GaussianActivation.GaussianInputs.monotone_info
#check GaussianActivation.GaussianInputs.information_exists
#print axioms GaussianActivation.GaussianInputs.information_exists
#check GaussianActivation.GaussianInputs.gaussian_monotonicity
#print axioms GaussianActivation.GaussianInputs.gaussian_monotonicity
#check GaussianActivation.GaussianInputs.gaussian_nonpositive
#print axioms GaussianActivation.GaussianInputs.gaussian_nonpositive

-- GaussianActivationFull.GaussianEnergy
#check GaussianActivation.GaussianInputs.channel_amp
#print axioms GaussianActivation.GaussianInputs.channel_amp
#check GaussianActivation.GaussianInputs.product_amp
#print axioms GaussianActivation.GaussianInputs.product_amp
#check GaussianActivation.GaussianInputs.box_action
#print axioms GaussianActivation.GaussianInputs.box_action
#check GaussianActivation.Williamson.energy
#print axioms GaussianActivation.Williamson.energy
#check GaussianActivation.Williamson.axis_photons
#print axioms GaussianActivation.Williamson.axis_photons
#check GaussianActivation.Williamson.gaussian_energy
#print axioms GaussianActivation.Williamson.gaussian_energy

-- GaussianActivationFull.LossPorts
#check GaussianActivation.Loss.Ports
#print axioms GaussianActivation.Loss.Ports
#check GaussianActivation.Loss.rows
#print axioms GaussianActivation.Loss.rows
#check GaussianActivation.Loss.rows_val
#print axioms GaussianActivation.Loss.rows_val
#check GaussianActivation.Loss.Ports.symp
#print axioms GaussianActivation.Loss.Ports.symp
#check GaussianActivation.Loss.Ports.bijective
#print axioms GaussianActivation.Loss.Ports.bijective
#check GaussianActivation.Loss.Ports.dil
#print axioms GaussianActivation.Loss.Ports.dil
#check GaussianActivation.Loss.Ports.ports
#print axioms GaussianActivation.Loss.Ports.ports
#check GaussianActivation.Loss.joinMap
#print axioms GaussianActivation.Loss.joinMap
#check GaussianActivation.Loss.join_val
#print axioms GaussianActivation.Loss.join_val
#check GaussianActivation.Loss.metric_parts
#print axioms GaussianActivation.Loss.metric_parts
#check GaussianActivation.Loss.Ports.boxed
#print axioms GaussianActivation.Loss.Ports.boxed
#check GaussianActivation.Loss.attenuation
#print axioms GaussianActivation.Loss.attenuation
#check GaussianActivation.Loss.loss
#print axioms GaussianActivation.Loss.loss
#check GaussianActivation.Loss.attenuation_val
#print axioms GaussianActivation.Loss.attenuation_val
#check GaussianActivation.Loss.scaled
#print axioms GaussianActivation.Loss.scaled
#check GaussianActivation.Loss.beam
#print axioms GaussianActivation.Loss.beam
#check GaussianActivation.Loss.helper_ports
#print axioms GaussianActivation.Loss.helper_ports
#check GaussianActivation.Loss.Three
#print axioms GaussianActivation.Loss.Three
#check GaussianActivation.Loss.device
#print axioms GaussianActivation.Loss.device
#check GaussianActivation.Loss.received
#print axioms GaussianActivation.Loss.received
#check GaussianActivation.Loss.middle
#print axioms GaussianActivation.Loss.middle
#check GaussianActivation.Loss.reflected
#print axioms GaussianActivation.Loss.reflected
#check GaussianActivation.Loss.combined
#print axioms GaussianActivation.Loss.combined

-- GaussianActivationFull.Triad
#check GaussianActivation.Loss.Vec
#print axioms GaussianActivation.Loss.Vec
#check GaussianActivation.Loss.vec
#print axioms GaussianActivation.Loss.vec
#check GaussianActivation.Loss.dot
#print axioms GaussianActivation.Loss.dot
#check GaussianActivation.Loss.Q
#print axioms GaussianActivation.Loss.Q
#check GaussianActivation.Loss.P
#print axioms GaussianActivation.Loss.P
#check GaussianActivation.Loss.join
#print axioms GaussianActivation.Loss.join
#check GaussianActivation.Loss.Q_join
#print axioms GaussianActivation.Loss.Q_join
#check GaussianActivation.Loss.P_join
#print axioms GaussianActivation.Loss.P_join
#check GaussianActivation.Loss.dot_comm
#print axioms GaussianActivation.Loss.dot_comm
#check GaussianActivation.Loss.omega_three
#print axioms GaussianActivation.Loss.omega_three
#check GaussianActivation.Loss.metric_three
#print axioms GaussianActivation.Loss.metric_three
#check GaussianActivation.Loss.pos
#print axioms GaussianActivation.Loss.pos
#check GaussianActivation.Loss.mom
#print axioms GaussianActivation.Loss.mom
#check GaussianActivation.Loss.pos_val
#print axioms GaussianActivation.Loss.pos_val
#check GaussianActivation.Loss.mom_val
#print axioms GaussianActivation.Loss.mom_val
#check GaussianActivation.Loss.Triad
#print axioms GaussianActivation.Loss.Triad
#check GaussianActivation.Loss.triad
#print axioms GaussianActivation.Loss.triad
#check GaussianActivation.Loss.basisAt
#print axioms GaussianActivation.Loss.basisAt
#check GaussianActivation.Loss.express
#print axioms GaussianActivation.Loss.express
#check GaussianActivation.Loss.synth
#print axioms GaussianActivation.Loss.synth
#check GaussianActivation.Loss.synth_val
#print axioms GaussianActivation.Loss.synth_val
#check GaussianActivation.Loss.dot_add
#print axioms GaussianActivation.Loss.dot_add
#check GaussianActivation.Loss.dot_smul
#print axioms GaussianActivation.Loss.dot_smul
#check GaussianActivation.Loss.express_synth
#print axioms GaussianActivation.Loss.express_synth
#check GaussianActivation.Loss.synth_express
#print axioms GaussianActivation.Loss.synth_express
#check GaussianActivation.Loss.dot_express
#print axioms GaussianActivation.Loss.dot_express

-- GaussianActivationFull.ThreeModes
#check GaussianActivation.Loss.single
#print axioms GaussianActivation.Loss.single
#check GaussianActivation.Loss.single_val
#print axioms GaussianActivation.Loss.single_val
#check GaussianActivation.Loss.single_sym
#print axioms GaussianActivation.Loss.single_sym
#check GaussianActivation.Loss.input
#print axioms GaussianActivation.Loss.input
#check GaussianActivation.Loss.weighted
#print axioms GaussianActivation.Loss.weighted
#check GaussianActivation.Loss.input_physical
#print axioms GaussianActivation.Loss.input_physical
#check GaussianActivation.Loss.position
#print axioms GaussianActivation.Loss.position
#check GaussianActivation.Loss.momentum
#print axioms GaussianActivation.Loss.momentum
#check GaussianActivation.Loss.crossed
#print axioms GaussianActivation.Loss.crossed
#check GaussianActivation.Loss.one
#print axioms GaussianActivation.Loss.one
#check GaussianActivation.Loss.chart
#print axioms GaussianActivation.Loss.chart
#check GaussianActivation.Loss.threeAxes
#print axioms GaussianActivation.Loss.threeAxes
#check GaussianActivation.Loss.wire
#print axioms GaussianActivation.Loss.wire
#check GaussianActivation.Loss.loss_valid
#print axioms GaussianActivation.Loss.loss_valid
#check GaussianActivation.Loss.wire_valid
#print axioms GaussianActivation.Loss.wire_valid
#check GaussianActivation.Loss.physical_device
#print axioms GaussianActivation.Loss.physical_device
#check GaussianActivation.Loss.Labels
#print axioms GaussianActivation.Loss.Labels
#check GaussianActivation.Loss.path
#print axioms GaussianActivation.Loss.path
#check GaussianActivation.Loss.axis_path
#print axioms GaussianActivation.Loss.axis_path
#check GaussianActivation.Loss.first
#print axioms GaussianActivation.Loss.first
#check GaussianActivation.Loss.third
#print axioms GaussianActivation.Loss.third
#check GaussianActivation.Loss.sumAxis
#print axioms GaussianActivation.Loss.sumAxis
#check GaussianActivation.Loss.single_sum
#print axioms GaussianActivation.Loss.single_sum
#check GaussianActivation.Loss.sumAxis_add
#print axioms GaussianActivation.Loss.sumAxis_add
#check GaussianActivation.Loss.three_energy
#print axioms GaussianActivation.Loss.three_energy
#check GaussianActivation.Loss.input_energy
#print axioms GaussianActivation.Loss.input_energy
#check GaussianActivation.Loss.input_state
#print axioms GaussianActivation.Loss.input_state
#check GaussianActivation.Loss.exampleInput
#print axioms GaussianActivation.Loss.exampleInput
#check GaussianActivation.Loss.thermal_parameter
#print axioms GaussianActivation.Loss.thermal_parameter
#check GaussianActivation.Loss.example_state
#print axioms GaussianActivation.Loss.example_state

-- GaussianActivationFull.UnitGain
#check GaussianActivation.Loss.Data
#print axioms GaussianActivation.Loss.Data
#check GaussianActivation.Loss.Data.Y
#print axioms GaussianActivation.Loss.Data.Y
#check GaussianActivation.Loss.Data.L
#print axioms GaussianActivation.Loss.Data.L
#check GaussianActivation.Loss.Data.noise
#print axioms GaussianActivation.Loss.Data.noise
#check GaussianActivation.Loss.Data.skew
#print axioms GaussianActivation.Loss.Data.skew
#check GaussianActivation.Loss.odds
#print axioms GaussianActivation.Loss.odds
#check GaussianActivation.Loss.Bob
#print axioms GaussianActivation.Loss.Bob
#check GaussianActivation.Loss.Other
#print axioms GaussianActivation.Loss.Other
#check GaussianActivation.Loss.block
#print axioms GaussianActivation.Loss.block
#check GaussianActivation.Loss.bracket
#print axioms GaussianActivation.Loss.bracket
#check GaussianActivation.Loss.noise_parts
#print axioms GaussianActivation.Loss.noise_parts
#check GaussianActivation.Loss.skew_parts
#print axioms GaussianActivation.Loss.skew_parts
#check GaussianActivation.Loss.gain_metric
#print axioms GaussianActivation.Loss.gain_metric
#check GaussianActivation.Loss.env_metric
#print axioms GaussianActivation.Loss.env_metric
#check GaussianActivation.Loss.gain_noise
#print axioms GaussianActivation.Loss.gain_noise
#check GaussianActivation.Loss.env_noise
#print axioms GaussianActivation.Loss.env_noise
#check GaussianActivation.Loss.gain_skew
#print axioms GaussianActivation.Loss.gain_skew
#check GaussianActivation.Loss.other_skew
#print axioms GaussianActivation.Loss.other_skew
#check GaussianActivation.Loss.attenuation_metric
#print axioms GaussianActivation.Loss.attenuation_metric
#check GaussianActivation.Loss.odds_pos
#print axioms GaussianActivation.Loss.odds_pos
#check GaussianActivation.Loss.UnitGain
#print axioms GaussianActivation.Loss.UnitGain
#check GaussianActivation.Loss.receiver_gain
#print axioms GaussianActivation.Loss.receiver_gain
#check GaussianActivation.Loss.other_gain
#print axioms GaussianActivation.Loss.other_gain

-- GaussianActivationFull.RealPencil
#check GaussianActivation.Loss.UnitGain.onto
#print axioms GaussianActivation.Loss.UnitGain.onto
#check GaussianActivation.Loss.tests
#print axioms GaussianActivation.Loss.tests
#check GaussianActivation.Loss.picks
#print axioms GaussianActivation.Loss.picks
#check GaussianActivation.Loss.picked
#print axioms GaussianActivation.Loss.picked
#check GaussianActivation.Loss.pulled
#print axioms GaussianActivation.Loss.pulled
#check GaussianActivation.Loss.pulled_skew
#print axioms GaussianActivation.Loss.pulled_skew
#check GaussianActivation.Loss.three_finrank
#print axioms GaussianActivation.Loss.three_finrank
#check GaussianActivation.Loss.skew_det
#print axioms GaussianActivation.Loss.skew_det
#check GaussianActivation.Loss.imaginary
#print axioms GaussianActivation.Loss.imaginary
#check GaussianActivation.Loss.remove_i
#print axioms GaussianActivation.Loss.remove_i
#check GaussianActivation.Loss.sextic
#print axioms GaussianActivation.Loss.sextic
#check GaussianActivation.Loss.cast
#print axioms GaussianActivation.Loss.cast
#check GaussianActivation.Loss.cast_val
#print axioms GaussianActivation.Loss.cast_val
#check GaussianActivation.Loss.cast_det
#print axioms GaussianActivation.Loss.cast_det
#check GaussianActivation.Loss.cast_sextic
#print axioms GaussianActivation.Loss.cast_sextic
#check GaussianActivation.Loss.LR
#print axioms GaussianActivation.Loss.LR
#check GaussianActivation.Loss.QQ
#print axioms GaussianActivation.Loss.QQ
#check GaussianActivation.Loss.PP
#print axioms GaussianActivation.Loss.PP
#check GaussianActivation.Loss.L_zero
#print axioms GaussianActivation.Loss.L_zero
#check GaussianActivation.Loss.zero_L
#print axioms GaussianActivation.Loss.zero_L
#check GaussianActivation.Loss.Y_zero
#print axioms GaussianActivation.Loss.Y_zero
#check GaussianActivation.Loss.zero_Y
#print axioms GaussianActivation.Loss.zero_Y
#check GaussianActivation.Loss.skew_blocks
#print axioms GaussianActivation.Loss.skew_blocks
#check GaussianActivation.Loss.pencil_blocks
#print axioms GaussianActivation.Loss.pencil_blocks
#check GaussianActivation.Loss.reduced_determinant
#print axioms GaussianActivation.Loss.reduced_determinant

-- GaussianActivationFull.ReflectedDeterminant
#check GaussianActivation.Loss.split_det
#print axioms GaussianActivation.Loss.split_det
#check GaussianActivation.Loss.M3
#print axioms GaussianActivation.Loss.M3
#check GaussianActivation.Loss.reflection
#print axioms GaussianActivation.Loss.reflection
#check GaussianActivation.Loss.base
#print axioms GaussianActivation.Loss.base
#check GaussianActivation.Loss.twist
#print axioms GaussianActivation.Loss.twist
#check GaussianActivation.Loss.rankQ
#print axioms GaussianActivation.Loss.rankQ
#check GaussianActivation.Loss.rankP
#print axioms GaussianActivation.Loss.rankP
#check GaussianActivation.Loss.base_L
#print axioms GaussianActivation.Loss.base_L
#check GaussianActivation.Loss.twist_det
#print axioms GaussianActivation.Loss.twist_det
#check GaussianActivation.Loss.refl_square
#print axioms GaussianActivation.Loss.refl_square
#check GaussianActivation.Loss.refl_twist
#print axioms GaussianActivation.Loss.refl_twist
#check GaussianActivation.Loss.refl_P
#print axioms GaussianActivation.Loss.refl_P
#check GaussianActivation.Loss.minor
#print axioms GaussianActivation.Loss.minor
#check GaussianActivation.Loss.symmat
#print axioms GaussianActivation.Loss.symmat
#check GaussianActivation.Loss.sym_twist
#print axioms GaussianActivation.Loss.sym_twist
#check GaussianActivation.Loss.det_aux
#print axioms GaussianActivation.Loss.det_aux
#check GaussianActivation.Loss.det_plus
#print axioms GaussianActivation.Loss.det_plus
#check GaussianActivation.Loss.symmetric_det
#print axioms GaussianActivation.Loss.symmetric_det
#check GaussianActivation.Loss.base_Q
#print axioms GaussianActivation.Loss.base_Q
#check GaussianActivation.Loss.base_P
#print axioms GaussianActivation.Loss.base_P
#check GaussianActivation.Loss.side
#print axioms GaussianActivation.Loss.side
#check GaussianActivation.Loss.even
#print axioms GaussianActivation.Loss.even
#check GaussianActivation.Loss.three_count
#print axioms GaussianActivation.Loss.three_count
#check GaussianActivation.Loss.example_det
#print axioms GaussianActivation.Loss.example_det

-- GaussianActivationFull.RootBrackets
#check GaussianActivation.Loss.discr_continuous
#print axioms GaussianActivation.Loss.discr_continuous
#check GaussianActivation.Loss.freq_of_root
#print axioms GaussianActivation.Loss.freq_of_root
#check GaussianActivation.Loss.bracket_root
#print axioms GaussianActivation.Loss.bracket_root
#check GaussianActivation.Loss.step
#print axioms GaussianActivation.Loss.step
#check GaussianActivation.Loss.step_pos
#print axioms GaussianActivation.Loss.step_pos
#check GaussianActivation.Loss.Ordered
#print axioms GaussianActivation.Loss.Ordered
#check GaussianActivation.Loss.Crossings
#print axioms GaussianActivation.Loss.Crossings
#check GaussianActivation.Loss.Isolated
#print axioms GaussianActivation.Loss.Isolated
#check GaussianActivation.Loss.isolate
#print axioms GaussianActivation.Loss.isolate
#check GaussianActivation.Loss.thermal_mono
#print axioms GaussianActivation.Loss.thermal_mono
#check GaussianActivation.Loss.sumEntropy
#print axioms GaussianActivation.Loss.sumEntropy
#check GaussianActivation.Loss.entropy_bounds
#print axioms GaussianActivation.Loss.entropy_bounds

-- GaussianActivationFull.QuadraticSigns
#check GaussianActivation.Loss.Example
#print axioms GaussianActivation.Loss.Example
#check GaussianActivation.Loss.Example.q
#print axioms GaussianActivation.Loss.Example.q
#check GaussianActivation.Loss.Example.data
#print axioms GaussianActivation.Loss.Example.data
#check GaussianActivation.Loss.Example.α
#print axioms GaussianActivation.Loss.Example.α
#check GaussianActivation.Loss.Example.β
#print axioms GaussianActivation.Loss.Example.β
#check GaussianActivation.Loss.Example.scale
#print axioms GaussianActivation.Loss.Example.scale
#check GaussianActivation.Loss.Example.c
#print axioms GaussianActivation.Loss.Example.c
#check GaussianActivation.Loss.Example.q_val
#print axioms GaussianActivation.Loss.Example.q_val
#check GaussianActivation.Loss.Example.data_val
#print axioms GaussianActivation.Loss.Example.data_val
#check GaussianActivation.Loss.Example.factor
#print axioms GaussianActivation.Loss.Example.factor
#check GaussianActivation.Loss.Example.factor_eval
#print axioms GaussianActivation.Loss.Example.factor_eval
#check GaussianActivation.Loss.Example.coeff
#print axioms GaussianActivation.Loss.Example.coeff
#check GaussianActivation.Loss.Example.evaluate
#print axioms GaussianActivation.Loss.Example.evaluate
#check GaussianActivation.Loss.positive
#print axioms GaussianActivation.Loss.positive
#check GaussianActivation.Loss.positive_eval
#print axioms GaussianActivation.Loss.positive_eval
#check GaussianActivation.Loss.signed
#print axioms GaussianActivation.Loss.signed
#check GaussianActivation.Loss.signed_eval
#print axioms GaussianActivation.Loss.signed_eval
#check GaussianActivation.Loss.tick
#print axioms GaussianActivation.Loss.tick
#check GaussianActivation.Loss.signFlip
#print axioms GaussianActivation.Loss.signFlip
#check GaussianActivation.Loss.signFlip_ok
#print axioms GaussianActivation.Loss.signFlip_ok
#check GaussianActivation.Loss.ex1
#print axioms GaussianActivation.Loss.ex1
#check GaussianActivation.Loss.ex2
#print axioms GaussianActivation.Loss.ex2
#check GaussianActivation.Loss.ex3
#print axioms GaussianActivation.Loss.ex3

-- GaussianActivationFull.IsolatingIntervals
#check GaussianActivation.Loss.Row
#print axioms GaussianActivation.Loss.Row
#check GaussianActivation.Loss.Row.left
#print axioms GaussianActivation.Loss.Row.left
#check GaussianActivation.Loss.Checked
#print axioms GaussianActivation.Loss.Checked
#check GaussianActivation.Loss.cast_tick
#print axioms GaussianActivation.Loss.cast_tick
#check GaussianActivation.Loss.Checked.ord
#print axioms GaussianActivation.Loss.Checked.ord
#check GaussianActivation.Loss.Checked.roots
#print axioms GaussianActivation.Loss.Checked.roots
#check GaussianActivation.Loss.rec1
#print axioms GaussianActivation.Loss.rec1
#check GaussianActivation.Loss.rec1_ok
#print axioms GaussianActivation.Loss.rec1_ok
#check GaussianActivation.Loss.env1
#print axioms GaussianActivation.Loss.env1
#check GaussianActivation.Loss.env1_ok
#print axioms GaussianActivation.Loss.env1_ok
#check GaussianActivation.Loss.rec2
#print axioms GaussianActivation.Loss.rec2
#check GaussianActivation.Loss.rec2_ok
#print axioms GaussianActivation.Loss.rec2_ok
#check GaussianActivation.Loss.env2
#print axioms GaussianActivation.Loss.env2
#check GaussianActivation.Loss.env2_ok
#print axioms GaussianActivation.Loss.env2_ok
#check GaussianActivation.Loss.rec3
#print axioms GaussianActivation.Loss.rec3
#check GaussianActivation.Loss.rec3_ok
#print axioms GaussianActivation.Loss.rec3_ok
#check GaussianActivation.Loss.env3
#print axioms GaussianActivation.Loss.env3
#check GaussianActivation.Loss.env3_ok
#print axioms GaussianActivation.Loss.env3_ok

-- GaussianActivationFull.LogBounds
#check GaussianActivation.Loss.partialLog
#print axioms GaussianActivation.Loss.partialLog
#check GaussianActivation.Loss.remLog
#print axioms GaussianActivation.Loss.remLog
#check GaussianActivation.Loss.eval_series
#print axioms GaussianActivation.Loss.eval_series
#check GaussianActivation.Loss.approx
#print axioms GaussianActivation.Loss.approx
#check GaussianActivation.Loss.spread
#print axioms GaussianActivation.Loss.spread
#check GaussianActivation.Loss.reduced_log
#print axioms GaussianActivation.Loss.reduced_log
#check GaussianActivation.Loss.low2
#print axioms GaussianActivation.Loss.low2
#check GaussianActivation.Loss.high2
#print axioms GaussianActivation.Loss.high2
#check GaussianActivation.Loss.log2_bounds
#print axioms GaussianActivation.Loss.log2_bounds
#check GaussianActivation.Loss.lowerPower
#print axioms GaussianActivation.Loss.lowerPower
#check GaussianActivation.Loss.upperPower
#print axioms GaussianActivation.Loss.upperPower
#check GaussianActivation.Loss.power_bounds
#print axioms GaussianActivation.Loss.power_bounds
#check GaussianActivation.Loss.shift
#print axioms GaussianActivation.Loss.shift
#check GaussianActivation.Loss.zed
#print axioms GaussianActivation.Loss.zed
#check GaussianActivation.Loss.lowerLog
#print axioms GaussianActivation.Loss.lowerLog
#check GaussianActivation.Loss.upperLog
#print axioms GaussianActivation.Loss.upperLog
#check GaussianActivation.Loss.reduced_ratio
#print axioms GaussianActivation.Loss.reduced_ratio
#check GaussianActivation.Loss.GoodArg
#print axioms GaussianActivation.Loss.GoodArg
#check GaussianActivation.Loss.log_bounds
#print axioms GaussianActivation.Loss.log_bounds
#check GaussianActivation.Loss.args
#print axioms GaussianActivation.Loss.args
#check GaussianActivation.Loss.lowerS
#print axioms GaussianActivation.Loss.lowerS
#check GaussianActivation.Loss.upperS
#print axioms GaussianActivation.Loss.upperS
#check GaussianActivation.Loss.arg_pos
#print axioms GaussianActivation.Loss.arg_pos
#check GaussianActivation.Loss.thermal_bracket
#print axioms GaussianActivation.Loss.thermal_bracket

-- GaussianActivationFull.BitIntervals
#check GaussianActivation.Loss.Row.ready
#print axioms GaussianActivation.Loss.Row.ready
#check GaussianActivation.Loss.Row.lower
#print axioms GaussianActivation.Loss.Row.lower
#check GaussianActivation.Loss.Row.upper
#print axioms GaussianActivation.Loss.Row.upper
#check GaussianActivation.Loss.Row.bounds
#print axioms GaussianActivation.Loss.Row.bounds
#check GaussianActivation.Loss.WithinBits
#print axioms GaussianActivation.Loss.WithinBits
#check GaussianActivation.Loss.ex1_bits
#print axioms GaussianActivation.Loss.ex1_bits
#check GaussianActivation.Loss.ex2_bits
#print axioms GaussianActivation.Loss.ex2_bits
#check GaussianActivation.Loss.ex3_bits
#print axioms GaussianActivation.Loss.ex3_bits
#check GaussianActivation.Loss.WithinBits.evaluate
#print axioms GaussianActivation.Loss.WithinBits.evaluate

-- GaussianActivationFull.HalfLoss
#check GaussianActivation.Loss.OutputPair
#print axioms GaussianActivation.Loss.OutputPair
#check GaussianActivation.Loss.pair_cov
#print axioms GaussianActivation.Loss.pair_cov
#check GaussianActivation.Loss.difference
#print axioms GaussianActivation.Loss.difference
#check GaussianActivation.Loss.same_entropy
#print axioms GaussianActivation.Loss.same_entropy
#check GaussianActivation.Loss.computed
#print axioms GaussianActivation.Loss.computed
#check GaussianActivation.Loss.Parameters
#print axioms GaussianActivation.Loss.Parameters
#check GaussianActivation.Loss.locate
#print axioms GaussianActivation.Loss.locate
#check GaussianActivation.Loss.VerifiedExample
#print axioms GaussianActivation.Loss.VerifiedExample
#check GaussianActivation.Loss.checked_table
#print axioms GaussianActivation.Loss.checked_table
#check GaussianActivation.Loss.half_loss_first
#print axioms GaussianActivation.Loss.half_loss_first
#check GaussianActivation.Loss.half_loss_second
#print axioms GaussianActivation.Loss.half_loss_second
#check GaussianActivation.Loss.half_loss_original
#print axioms GaussianActivation.Loss.half_loss_original

-- GaussianActivationFull.DeterminantLimit
#check GaussianActivation.Loss.list
#print axioms GaussianActivation.Loss.list
#check GaussianActivation.Loss.col
#print axioms GaussianActivation.Loss.col
#check GaussianActivation.Loss.changeAxes
#print axioms GaussianActivation.Loss.changeAxes
#check GaussianActivation.Loss.row_dot
#print axioms GaussianActivation.Loss.row_dot
#check GaussianActivation.Loss.orthogonality
#print axioms GaussianActivation.Loss.orthogonality
#check GaussianActivation.Loss.twist_form
#print axioms GaussianActivation.Loss.twist_form
#check GaussianActivation.Loss.rotated_L
#print axioms GaussianActivation.Loss.rotated_L
#check GaussianActivation.Loss.rotated_det
#print axioms GaussianActivation.Loss.rotated_det
#check GaussianActivation.Loss.Six
#print axioms GaussianActivation.Loss.Six
#check GaussianActivation.Loss.rearrange
#print axioms GaussianActivation.Loss.rearrange
#check GaussianActivation.Loss.order
#print axioms GaussianActivation.Loss.order
#check GaussianActivation.Loss.compressed
#print axioms GaussianActivation.Loss.compressed
#check GaussianActivation.Loss.noiseMatrix
#print axioms GaussianActivation.Loss.noiseMatrix
#check GaussianActivation.Loss.pencil6
#print axioms GaussianActivation.Loss.pencil6
#check GaussianActivation.Loss.turned
#print axioms GaussianActivation.Loss.turned
#check GaussianActivation.Loss.signal
#print axioms GaussianActivation.Loss.signal
#check GaussianActivation.Loss.turned_pencil
#print axioms GaussianActivation.Loss.turned_pencil
#check GaussianActivation.Loss.small
#print axioms GaussianActivation.Loss.small
#check GaussianActivation.Loss.compression
#print axioms GaussianActivation.Loss.compression
#check GaussianActivation.Loss.weight
#print axioms GaussianActivation.Loss.weight
#check GaussianActivation.Loss.weight_det
#print axioms GaussianActivation.Loss.weight_det
#check GaussianActivation.Loss.regularized
#print axioms GaussianActivation.Loss.regularized
#check GaussianActivation.Loss.rescaled
#print axioms GaussianActivation.Loss.rescaled
#check GaussianActivation.Loss.scaled_det
#print axioms GaussianActivation.Loss.scaled_det
#check GaussianActivation.Loss.zero_rows
#print axioms GaussianActivation.Loss.zero_rows
#check GaussianActivation.Loss.regular_cont
#print axioms GaussianActivation.Loss.regular_cont
#check GaussianActivation.Loss.limit_det
#print axioms GaussianActivation.Loss.limit_det

-- GaussianActivationFull.Compression
#check GaussianActivation.Loss.planeForm
#print axioms GaussianActivation.Loss.planeForm
#check GaussianActivation.Loss.plane_det
#print axioms GaussianActivation.Loss.plane_det
#check GaussianActivation.Loss.Aligned
#print axioms GaussianActivation.Loss.Aligned
#check GaussianActivation.Loss.corner
#print axioms GaussianActivation.Loss.corner
#check GaussianActivation.Loss.transverse
#print axioms GaussianActivation.Loss.transverse
#check GaussianActivation.Loss.mixedPair
#print axioms GaussianActivation.Loss.mixedPair
#check GaussianActivation.Loss.y_dot
#print axioms GaussianActivation.Loss.y_dot
#check GaussianActivation.Loss.d_val
#print axioms GaussianActivation.Loss.d_val
#check GaussianActivation.Loss.n_sq
#print axioms GaussianActivation.Loss.n_sq
#check GaussianActivation.Loss.corner_id
#print axioms GaussianActivation.Loss.corner_id
#check GaussianActivation.Loss.angle_id
#print axioms GaussianActivation.Loss.angle_id
#check GaussianActivation.Loss.y_diag
#print axioms GaussianActivation.Loss.y_diag
#check GaussianActivation.Loss.y_uw
#print axioms GaussianActivation.Loss.y_uw
#check GaussianActivation.Loss.l_uv
#print axioms GaussianActivation.Loss.l_uv
#check GaussianActivation.Loss.l_wv
#print axioms GaussianActivation.Loss.l_wv
#check GaussianActivation.Loss.plane_eq
#print axioms GaussianActivation.Loss.plane_eq
#check GaussianActivation.Loss.unscaled_compressed
#print axioms GaussianActivation.Loss.unscaled_compressed
#check GaussianActivation.Loss.gainDet
#print axioms GaussianActivation.Loss.gainDet
#check GaussianActivation.Loss.determinantLimit
#print axioms GaussianActivation.Loss.determinantLimit
#check GaussianActivation.Loss.mass_large
#print axioms GaussianActivation.Loss.mass_large
#check GaussianActivation.Loss.chosen
#print axioms GaussianActivation.Loss.chosen
#check GaussianActivation.Loss.sine
#print axioms GaussianActivation.Loss.sine
#check GaussianActivation.Loss.chosen_pos
#print axioms GaussianActivation.Loss.chosen_pos
#check GaussianActivation.Loss.chosen_lt
#print axioms GaussianActivation.Loss.chosen_lt
#check GaussianActivation.Loss.sine_sq
#print axioms GaussianActivation.Loss.sine_sq
#check GaussianActivation.Loss.align_b
#print axioms GaussianActivation.Loss.align_b
#check GaussianActivation.Loss.align_c
#print axioms GaussianActivation.Loss.align_c
#check GaussianActivation.Loss.det_B
#print axioms GaussianActivation.Loss.det_B
#check GaussianActivation.Loss.det_C
#print axioms GaussianActivation.Loss.det_C
#check GaussianActivation.Loss.divided
#print axioms GaussianActivation.Loss.divided
#check GaussianActivation.Loss.divided_eq
#print axioms GaussianActivation.Loss.divided_eq
#check GaussianActivation.Loss.divided_limit
#print axioms GaussianActivation.Loss.divided_limit

-- GaussianActivationFull.ScaledLimits
#check GaussianActivation.Loss.ratioA
#print axioms GaussianActivation.Loss.ratioA
#check GaussianActivation.Loss.ratioB
#print axioms GaussianActivation.Loss.ratioB
#check GaussianActivation.Loss.gauge
#print axioms GaussianActivation.Loss.gauge
#check GaussianActivation.Loss.gauge_pos
#print axioms GaussianActivation.Loss.gauge_pos
#check GaussianActivation.Loss.nonzero_B
#print axioms GaussianActivation.Loss.nonzero_B
#check GaussianActivation.Loss.nonzero_C
#print axioms GaussianActivation.Loss.nonzero_C
#check GaussianActivation.Loss.bob_corner
#print axioms GaussianActivation.Loss.bob_corner
#check GaussianActivation.Loss.bob_mixed
#print axioms GaussianActivation.Loss.bob_mixed
#check GaussianActivation.Loss.bob_transverse
#print axioms GaussianActivation.Loss.bob_transverse
#check GaussianActivation.Loss.other_corner
#print axioms GaussianActivation.Loss.other_corner
#check GaussianActivation.Loss.other_mixed
#print axioms GaussianActivation.Loss.other_mixed
#check GaussianActivation.Loss.other_transverse
#print axioms GaussianActivation.Loss.other_transverse
#check GaussianActivation.Loss.expandLimit
#print axioms GaussianActivation.Loss.expandLimit
#check GaussianActivation.Loss.limitB
#print axioms GaussianActivation.Loss.limitB
#check GaussianActivation.Loss.limitC
#print axioms GaussianActivation.Loss.limitC
#check GaussianActivation.Loss.limitB_eq
#print axioms GaussianActivation.Loss.limitB_eq
#check GaussianActivation.Loss.limitC_eq
#print axioms GaussianActivation.Loss.limitC_eq
#check GaussianActivation.Loss.rateTriad
#print axioms GaussianActivation.Loss.rateTriad
#check GaussianActivation.Loss.limitB_tendsto
#print axioms GaussianActivation.Loss.limitB_tendsto
#check GaussianActivation.Loss.limitC_tendsto
#print axioms GaussianActivation.Loss.limitC_tendsto

-- GaussianActivationFull.LogConvergence
#check GaussianActivation.Loss.poly_sandwich
#print axioms GaussianActivation.Loss.poly_sandwich
#check GaussianActivation.Loss.Envelope
#print axioms GaussianActivation.Loss.Envelope
#check GaussianActivation.Loss.variable_log_const
#print axioms GaussianActivation.Loss.variable_log_const
#check GaussianActivation.Loss.finite_interval
#print axioms GaussianActivation.Loss.finite_interval
#check GaussianActivation.Loss.spectral_envelope
#print axioms GaussianActivation.Loss.spectral_envelope
#check GaussianActivation.Loss.Envelope.point
#print axioms GaussianActivation.Loss.Envelope.point
#check GaussianActivation.Loss.Envelope.majorant
#print axioms GaussianActivation.Loss.Envelope.majorant
#check GaussianActivation.Loss.logdiff
#print axioms GaussianActivation.Loss.logdiff
#check GaussianActivation.Loss.bound_at_zero
#print axioms GaussianActivation.Loss.bound_at_zero
#check GaussianActivation.Loss.int_log_gap
#print axioms GaussianActivation.Loss.int_log_gap
#check GaussianActivation.Loss.dominated_log
#print axioms GaussianActivation.Loss.dominated_log

-- GaussianActivationFull.RateLimit
#check GaussianActivation.Loss.logRate
#print axioms GaussianActivation.Loss.logRate
#check GaussianActivation.Loss.rate
#print axioms GaussianActivation.Loss.rate
#check GaussianActivation.Loss.cancel_scale
#print axioms GaussianActivation.Loss.cancel_scale
#check GaussianActivation.Loss.rate_eq
#print axioms GaussianActivation.Loss.rate_eq
#check GaussianActivation.Loss.envelopes
#print axioms GaussianActivation.Loss.envelopes
#check GaussianActivation.Loss.ratioA_pos
#print axioms GaussianActivation.Loss.ratioA_pos
#check GaussianActivation.Loss.ratios_diff
#print axioms GaussianActivation.Loss.ratios_diff
#check GaussianActivation.Loss.limits_pos
#print axioms GaussianActivation.Loss.limits_pos
#check GaussianActivation.Loss.rate_limit
#print axioms GaussianActivation.Loss.rate_limit

-- GaussianActivationFull.Modulation
#check GaussianActivation.Loss.constant_volume
#print axioms GaussianActivation.Loss.constant_volume
#check GaussianActivation.Loss.pair_log
#print axioms GaussianActivation.Loss.pair_log
#check GaussianActivation.Loss.quotient
#print axioms GaussianActivation.Loss.quotient
#check GaussianActivation.Loss.pair_difference
#print axioms GaussianActivation.Loss.pair_difference
#check GaussianActivation.Loss.evaluate_rate
#print axioms GaussianActivation.Loss.evaluate_rate
#check GaussianActivation.Loss.weightZ
#print axioms GaussianActivation.Loss.weightZ
#check GaussianActivation.Loss.factorZ
#print axioms GaussianActivation.Loss.factorZ
#check GaussianActivation.Loss.modulation
#print axioms GaussianActivation.Loss.modulation
#check GaussianActivation.Loss.Eligible
#print axioms GaussianActivation.Loss.Eligible
#check GaussianActivation.Loss.Eligible.zw
#print axioms GaussianActivation.Loss.Eligible.zw
#check GaussianActivation.Loss.Eligible.gap
#print axioms GaussianActivation.Loss.Eligible.gap
#check GaussianActivation.Loss.Eligible.mp
#print axioms GaussianActivation.Loss.Eligible.mp
#check GaussianActivation.Loss.Eligible.deficit
#print axioms GaussianActivation.Loss.Eligible.deficit
#check GaussianActivation.Loss.Eligible.fp
#print axioms GaussianActivation.Loss.Eligible.fp
#check GaussianActivation.Loss.modulated_left
#print axioms GaussianActivation.Loss.modulated_left
#check GaussianActivation.Loss.modulated_right
#print axioms GaussianActivation.Loss.modulated_right
#check GaussianActivation.Loss.modulated
#print axioms GaussianActivation.Loss.modulated
#check GaussianActivation.Loss.log_scale
#print axioms GaussianActivation.Loss.log_scale
#check GaussianActivation.Loss.log_identity
#print axioms GaussianActivation.Loss.log_identity
#check GaussianActivation.Loss.exact_rate
#print axioms GaussianActivation.Loss.exact_rate

-- GaussianActivationFull.FiniteParameters
#check GaussianActivation.Loss.penalty
#print axioms GaussianActivation.Loss.penalty
#check GaussianActivation.Loss.weighted_log
#print axioms GaussianActivation.Loss.weighted_log
#check GaussianActivation.Loss.Eligible.cost
#print axioms GaussianActivation.Loss.Eligible.cost
#check GaussianActivation.Loss.margin
#print axioms GaussianActivation.Loss.margin
#check GaussianActivation.Loss.exponent
#print axioms GaussianActivation.Loss.exponent
#check GaussianActivation.Loss.target
#print axioms GaussianActivation.Loss.target
#check GaussianActivation.Loss.exponent_val
#print axioms GaussianActivation.Loss.exponent_val
#check GaussianActivation.Loss.exp_estimate
#print axioms GaussianActivation.Loss.exp_estimate
#check GaussianActivation.Loss.threshold
#print axioms GaussianActivation.Loss.threshold
#check GaussianActivation.Loss.ratio_formula
#print axioms GaussianActivation.Loss.ratio_formula
#check GaussianActivation.Loss.eligible_target
#print axioms GaussianActivation.Loss.eligible_target
#check GaussianActivation.Loss.strict_limit
#print axioms GaussianActivation.Loss.strict_limit
#check GaussianActivation.Loss.finite_parameters
#print axioms GaussianActivation.Loss.finite_parameters
#check GaussianActivation.Loss.quantitative_input
#print axioms GaussianActivation.Loss.quantitative_input

-- GaussianActivationFull.EnsembleBound
#check GaussianActivation.Truncation.cost_mono
#print axioms GaussianActivation.Truncation.cost_mono
#check GaussianActivation.Truncation.subadditive
#print axioms GaussianActivation.Truncation.subadditive
#check GaussianActivation.Truncation.entropy_diag
#print axioms GaussianActivation.Truncation.entropy_diag
#check GaussianActivation.Truncation.outer
#print axioms GaussianActivation.Truncation.outer
#check GaussianActivation.Truncation.outer_psd
#print axioms GaussianActivation.Truncation.outer_psd
#check GaussianActivation.Truncation.tr_outer
#print axioms GaussianActivation.Truncation.tr_outer
#check GaussianActivation.Truncation.entropy_outer
#print axioms GaussianActivation.Truncation.entropy_outer
#check GaussianActivation.Truncation.sum_form
#print axioms GaussianActivation.Truncation.sum_form
#check GaussianActivation.Truncation.sum_trace
#print axioms GaussianActivation.Truncation.sum_trace
#check GaussianActivation.Truncation.sum_energy
#print axioms GaussianActivation.Truncation.sum_energy
#check GaussianActivation.Truncation.ensemble_order
#print axioms GaussianActivation.Truncation.ensemble_order
#check GaussianActivation.Truncation.ensemble_budget
#print axioms GaussianActivation.Truncation.ensemble_budget
#check GaussianActivation.Truncation.diagonal_upper
#print axioms GaussianActivation.Truncation.diagonal_upper

-- GaussianActivationFull.FiniteCompression
#check GaussianActivation.Truncation.mul_adj_entry
#print axioms GaussianActivation.Truncation.mul_adj_entry
#check GaussianActivation.Truncation.push_entry
#print axioms GaussianActivation.Truncation.push_entry
#check GaussianActivation.Truncation.push_mass
#print axioms GaussianActivation.Truncation.push_mass
#check GaussianActivation.Truncation.normalized
#print axioms GaussianActivation.Truncation.normalized
#check GaussianActivation.Truncation.split_root
#print axioms GaussianActivation.Truncation.split_root
#check GaussianActivation.Truncation.accepted
#print axioms GaussianActivation.Truncation.accepted
#check GaussianActivation.Truncation.erased
#print axioms GaussianActivation.Truncation.erased
#check GaussianActivation.Truncation.split_gram
#print axioms GaussianActivation.Truncation.split_gram
#check GaussianActivation.Truncation.erased_mass
#print axioms GaussianActivation.Truncation.erased_mass
#check GaussianActivation.Truncation.accepted_entry
#print axioms GaussianActivation.Truncation.accepted_entry
#check GaussianActivation.Truncation.environment_upper
#print axioms GaussianActivation.Truncation.environment_upper

-- GaussianActivationFull.EntropyTails
#check GaussianActivation.Truncation.small_entropy
#print axioms GaussianActivation.Truncation.small_entropy
#check GaussianActivation.Truncation.receiver_lower
#print axioms GaussianActivation.Truncation.receiver_lower
#check GaussianActivation.Truncation.uniform_tail
#print axioms GaussianActivation.Truncation.uniform_tail
#check GaussianActivation.Truncation.select
#print axioms GaussianActivation.Truncation.select

-- GaussianActivationFull.SpectralReadout
#check GaussianActivation.Truncation.test
#print axioms GaussianActivation.Truncation.test
#check GaussianActivation.Truncation.test_tp
#print axioms GaussianActivation.Truncation.test_tp
#check GaussianActivation.Truncation.test_good
#print axioms GaussianActivation.Truncation.test_good
#check GaussianActivation.Truncation.test_bad
#print axioms GaussianActivation.Truncation.test_bad
#check GaussianActivation.Truncation.test_cp
#print axioms GaussianActivation.Truncation.test_cp
#check GaussianActivation.Truncation.scan
#print axioms GaussianActivation.Truncation.scan
#check GaussianActivation.Truncation.scan_positive
#print axioms GaussianActivation.Truncation.scan_positive
#check GaussianActivation.Truncation.tail
#print axioms GaussianActivation.Truncation.tail
#check GaussianActivation.Truncation.tail_pos
#print axioms GaussianActivation.Truncation.tail_pos
#check GaussianActivation.Truncation.measured
#print axioms GaussianActivation.Truncation.measured
#check GaussianActivation.Truncation.scan_diag
#print axioms GaussianActivation.Truncation.scan_diag
#check GaussianActivation.Truncation.measured_mass
#print axioms GaussianActivation.Truncation.measured_mass
#check GaussianActivation.Truncation.measured_bound
#print axioms GaussianActivation.Truncation.measured_bound

-- GaussianActivationFull.SpectralEnergy
#check GaussianActivation.Truncation.portion
#print axioms GaussianActivation.Truncation.portion
#check GaussianActivation.Truncation.portion_pair
#print axioms GaussianActivation.Truncation.portion_pair
#check GaussianActivation.Truncation.portion_remainder
#print axioms GaussianActivation.Truncation.portion_remainder
#check GaussianActivation.Truncation.columns
#print axioms GaussianActivation.Truncation.columns
#check GaussianActivation.Truncation.diagonal_cost
#print axioms GaussianActivation.Truncation.diagonal_cost
#check GaussianActivation.Truncation.bounded
#print axioms GaussianActivation.Truncation.bounded
#check GaussianActivation.Truncation.eigen_bounded
#print axioms GaussianActivation.Truncation.eigen_bounded
#check GaussianActivation.Truncation.bounded_add
#print axioms GaussianActivation.Truncation.bounded_add
#check GaussianActivation.Truncation.bounded_scale
#print axioms GaussianActivation.Truncation.bounded_scale
#check GaussianActivation.Truncation.diagonal_limit
#print axioms GaussianActivation.Truncation.diagonal_limit
#check GaussianActivation.Truncation.cross_limit
#print axioms GaussianActivation.Truncation.cross_limit
#check GaussianActivation.Truncation.cross_energy
#print axioms GaussianActivation.Truncation.cross_energy

-- GaussianActivationFull.SpectralGate
#check GaussianActivation.Truncation.device
#print axioms GaussianActivation.Truncation.device
#check GaussianActivation.Truncation.spectral_gate
#print axioms GaussianActivation.Truncation.spectral_gate
#check GaussianActivation.Truncation.Records
#print axioms GaussianActivation.Truncation.Records
#check GaussianActivation.Truncation.records_push
#print axioms GaussianActivation.Truncation.records_push
#check GaussianActivation.Truncation.receiver_estimate
#print axioms GaussianActivation.Truncation.receiver_estimate

-- GaussianActivationFull.ExchangeBound
#check GaussianActivation.Truncation.weighted_gram
#print axioms GaussianActivation.Truncation.weighted_gram
#check GaussianActivation.Truncation.section_bound
#print axioms GaussianActivation.Truncation.section_bound
#check GaussianActivation.Truncation.fail
#print axioms GaussianActivation.Truncation.fail
#check GaussianActivation.Truncation.state_at
#print axioms GaussianActivation.Truncation.state_at
#check GaussianActivation.Truncation.fail_small
#print axioms GaussianActivation.Truncation.fail_small
#check GaussianActivation.Truncation.exchange_estimate
#print axioms GaussianActivation.Truncation.exchange_estimate

-- GaussianActivationFull.QuantitativeLoss
#check GaussianActivation.Truncation.gate_rate
#print axioms GaussianActivation.Truncation.gate_rate
#check GaussianActivation.Truncation.finite_rate
#print axioms GaussianActivation.Truncation.finite_rate
#check GaussianActivation.Loss.loss_rate
#print axioms GaussianActivation.Loss.loss_rate
#check GaussianActivation.Loss.quantitative_loss
#print axioms GaussianActivation.Loss.quantitative_loss

-- GaussianActivationFull.SeparableWitness
#check GaussianActivation.Oscillator.Cut
#print axioms GaussianActivation.Oscillator.Cut
#check GaussianActivation.Oscillator.Cut.add
#print axioms GaussianActivation.Oscillator.Cut.add
#check GaussianActivation.Oscillator.Cut.scale
#print axioms GaussianActivation.Oscillator.Cut.scale
#check GaussianActivation.Oscillator.entry_trace
#print axioms GaussianActivation.Oscillator.entry_trace
#check GaussianActivation.Oscillator.cut_closed
#print axioms GaussianActivation.Oscillator.cut_closed
#check GaussianActivation.Oscillator.grams
#print axioms GaussianActivation.Oscillator.grams
#check GaussianActivation.Oscillator.grams_pos
#print axioms GaussianActivation.Oscillator.grams_pos
#check GaussianActivation.Oscillator.grams_sum
#print axioms GaussianActivation.Oscillator.grams_sum
#check GaussianActivation.Oscillator.cut_product
#print axioms GaussianActivation.Oscillator.cut_product
#check GaussianActivation.Oscillator.moment
#print axioms GaussianActivation.Oscillator.moment
#check GaussianActivation.Oscillator.moment_add
#print axioms GaussianActivation.Oscillator.moment_add
#check GaussianActivation.Oscillator.moment_scale
#print axioms GaussianActivation.Oscillator.moment_scale
#check GaussianActivation.Oscillator.moment_continuous
#print axioms GaussianActivation.Oscillator.moment_continuous
#check GaussianActivation.Oscillator.moment_pure
#print axioms GaussianActivation.Oscillator.moment_pure
#check GaussianActivation.Oscillator.moment_cut
#print axioms GaussianActivation.Oscillator.moment_cut
#check GaussianActivation.Oscillator.moment_dyad
#print axioms GaussianActivation.Oscillator.moment_dyad
#check GaussianActivation.Oscillator.observed
#print axioms GaussianActivation.Oscillator.observed
#check GaussianActivation.Oscillator.corrected
#print axioms GaussianActivation.Oscillator.corrected
#check GaussianActivation.Oscillator.imaginary_product
#print axioms GaussianActivation.Oscillator.imaginary_product
#check GaussianActivation.Oscillator.separable_cut
#print axioms GaussianActivation.Oscillator.separable_cut
#check GaussianActivation.Oscillator.dyad_product
#print axioms GaussianActivation.Oscillator.dyad_product
#check GaussianActivation.Oscillator.observed_cut
#print axioms GaussianActivation.Oscillator.observed_cut

-- GaussianActivationFull.WeylProbes
#check GaussianActivation.Oscillator.centered
#print axioms GaussianActivation.Oscillator.centered
#check GaussianActivation.Oscillator.response
#print axioms GaussianActivation.Oscillator.response
#check GaussianActivation.Oscillator.response_val
#print axioms GaussianActivation.Oscillator.response_val
#check GaussianActivation.Oscillator.centered_pair
#print axioms GaussianActivation.Oscillator.centered_pair
#check GaussianActivation.Oscillator.centered_adj
#print axioms GaussianActivation.Oscillator.centered_adj
#check GaussianActivation.Oscillator.reflected_corr
#print axioms GaussianActivation.Oscillator.reflected_corr
#check GaussianActivation.Oscillator.centered_product
#print axioms GaussianActivation.Oscillator.centered_product
#check GaussianActivation.Oscillator.observed_corr
#print axioms GaussianActivation.Oscillator.observed_corr
#check GaussianActivation.Oscillator.sineOp
#print axioms GaussianActivation.Oscillator.sineOp
#check GaussianActivation.Oscillator.oddVector
#print axioms GaussianActivation.Oscillator.oddVector
#check GaussianActivation.Oscillator.sine_imaginary
#print axioms GaussianActivation.Oscillator.sine_imaginary
#check GaussianActivation.Oscillator.odd_response
#print axioms GaussianActivation.Oscillator.odd_response
#check GaussianActivation.Oscillator.oddKernel
#print axioms GaussianActivation.Oscillator.oddKernel
#check GaussianActivation.Oscillator.odd_reflected
#print axioms GaussianActivation.Oscillator.odd_reflected
#check GaussianActivation.Oscillator.odd_observed
#print axioms GaussianActivation.Oscillator.odd_observed
#check GaussianActivation.Oscillator.samples
#print axioms GaussianActivation.Oscillator.samples
#check GaussianActivation.Oscillator.eb_probes
#print axioms GaussianActivation.Oscillator.eb_probes

-- GaussianActivationFull.NoiseSplitting
#check GaussianActivation.Oscillator.odd_slope
#print axioms GaussianActivation.Oscillator.odd_slope
#check GaussianActivation.Oscillator.sample_limit
#print axioms GaussianActivation.Oscillator.sample_limit
#check GaussianActivation.Oscillator.breaking_tangent
#print axioms GaussianActivation.Oscillator.breaking_tangent
#check GaussianActivation.Oscillator.extend_positive
#print axioms GaussianActivation.Oscillator.extend_positive
#check GaussianActivation.Oscillator.noise_splitting
#print axioms GaussianActivation.Oscillator.noise_splitting
#check GaussianActivation.Oscillator.entanglement_breaking_iff
#print axioms GaussianActivation.Oscillator.entanglement_breaking_iff

-- GaussianActivationFull.OperationKernel
#check GaussianActivation.Oscillator.trace_class_iff
#print axioms GaussianActivation.Oscillator.trace_class_iff
#check GaussianActivation.Oscillator.Operation.contraction
#print axioms GaussianActivation.Oscillator.Operation.contraction
#check GaussianActivation.Oscillator.Operation.bounded
#print axioms GaussianActivation.Oscillator.Operation.bounded
#check GaussianActivation.Oscillator.Operation.adjoint_exists
#print axioms GaussianActivation.Oscillator.Operation.adjoint_exists
#check GaussianActivation.Oscillator.Operation.adj
#print axioms GaussianActivation.Oscillator.Operation.adj
#check GaussianActivation.Oscillator.Operation.adj_eval
#print axioms GaussianActivation.Oscillator.Operation.adj_eval
#check GaussianActivation.Oscillator.Operation.determined
#print axioms GaussianActivation.Oscillator.Operation.determined
#check GaussianActivation.Oscillator.Operation.kernel
#print axioms GaussianActivation.Oscillator.Operation.kernel
#check GaussianActivation.Oscillator.Operation.kernel_positive
#print axioms GaussianActivation.Oscillator.Operation.kernel_positive
#check GaussianActivation.Oscillator.Operation.factor_kernel
#print axioms GaussianActivation.Oscillator.Operation.factor_kernel
#check GaussianActivation.Oscillator.Operation.vectors
#print axioms GaussianActivation.Oscillator.Operation.vectors

-- GaussianActivationFull.Stinespring
#check GaussianActivation.Oscillator.Operation.columns
#print axioms GaussianActivation.Oscillator.Operation.columns
#check GaussianActivation.Oscillator.Operation.reverse_element
#print axioms GaussianActivation.Oscillator.Operation.reverse_element
#check GaussianActivation.Oscillator.Operation.rev_norm
#print axioms GaussianActivation.Oscillator.Operation.rev_norm
#check GaussianActivation.Oscillator.Operation.basis_eq
#print axioms GaussianActivation.Oscillator.Operation.basis_eq
#check GaussianActivation.Oscillator.Operation.basis_identifies
#print axioms GaussianActivation.Oscillator.Operation.basis_identifies
#check GaussianActivation.Oscillator.Operation.representation
#print axioms GaussianActivation.Oscillator.Operation.representation
#check GaussianActivation.Oscillator.Operation.branch
#print axioms GaussianActivation.Oscillator.Operation.branch
#check GaussianActivation.Oscillator.Operation.branch_pure
#print axioms GaussianActivation.Oscillator.Operation.branch_pure
#check GaussianActivation.Oscillator.Operation.stinespring
#print axioms GaussianActivation.Oscillator.Operation.stinespring
#check GaussianActivation.Oscillator.Channel.toOperation
#print axioms GaussianActivation.Oscillator.Channel.toOperation
#check GaussianActivation.Oscillator.Channel.stinespring
#print axioms GaussianActivation.Oscillator.Channel.stinespring
#check GaussianActivation.Oscillator.Channel.general_linked
#print axioms GaussianActivation.Oscillator.Channel.general_linked

-- GaussianActivationFull.ReferenceOperation
#check GaussianActivation.Oscillator.matrix_slices
#print axioms GaussianActivation.Oscillator.matrix_slices
#check GaussianActivation.Oscillator.slice
#print axioms GaussianActivation.Oscillator.slice
#check GaussianActivation.Oscillator.slice_eval
#print axioms GaussianActivation.Oscillator.slice_eval
#check GaussianActivation.Oscillator.slice_dyad
#print axioms GaussianActivation.Oscillator.slice_dyad
#check GaussianActivation.Oscillator.slice_blocks
#print axioms GaussianActivation.Oscillator.slice_blocks
#check GaussianActivation.Oscillator.slice_unique
#print axioms GaussianActivation.Oscillator.slice_unique
#check GaussianActivation.Oscillator.Operation.over
#print axioms GaussianActivation.Oscillator.Operation.over
#check GaussianActivation.Oscillator.Operation.over_norm
#print axioms GaussianActivation.Oscillator.Operation.over_norm
#check GaussianActivation.Oscillator.Operation.Lifts
#print axioms GaussianActivation.Oscillator.Operation.Lifts
#check GaussianActivation.Oscillator.Operation.branch_dyad
#print axioms GaussianActivation.Oscillator.Operation.branch_dyad
#check GaussianActivation.Oscillator.Operation.over_lifts
#print axioms GaussianActivation.Oscillator.Operation.over_lifts
#check GaussianActivation.Oscillator.Operation.amplification
#print axioms GaussianActivation.Oscillator.Operation.amplification
#check GaussianActivation.Oscillator.Operation.extension
#print axioms GaussianActivation.Oscillator.Operation.extension
#check GaussianActivation.Oscillator.Operation.extension_lifts
#print axioms GaussianActivation.Oscillator.Operation.extension_lifts
#check GaussianActivation.Oscillator.Operation.reference
#print axioms GaussianActivation.Oscillator.Operation.reference
#check GaussianActivation.Oscillator.Operation.over_act
#print axioms GaussianActivation.Oscillator.Operation.over_act
#check GaussianActivation.Oscillator.Operation.branch_dual
#print axioms GaussianActivation.Oscillator.Operation.branch_dual
#check GaussianActivation.Oscillator.Operation.extension_dual
#print axioms GaussianActivation.Oscillator.Operation.extension_dual

-- GaussianActivationFull.Heisenberg
#check GaussianActivation.Oscillator.Observables.PositiveMatrix
#print axioms GaussianActivation.Oscillator.Observables.PositiveMatrix
#check GaussianActivation.Oscillator.Observables.rank_positive
#print axioms GaussianActivation.Oscillator.Observables.rank_positive
#check GaussianActivation.Oscillator.Observables.PositiveMatrix.amp
#print axioms GaussianActivation.Oscillator.Observables.PositiveMatrix.amp
#check GaussianActivation.Oscillator.Observables.positive_block
#print axioms GaussianActivation.Oscillator.Observables.positive_block
#check GaussianActivation.Oscillator.Observables.NormalBranch
#print axioms GaussianActivation.Oscillator.Observables.NormalBranch
#check GaussianActivation.Oscillator.Observables.by_adjoint
#print axioms GaussianActivation.Oscillator.Observables.by_adjoint
#check GaussianActivation.Oscillator.Observables.NormalBranch.predual
#print axioms GaussianActivation.Oscillator.Observables.NormalBranch.predual
#check GaussianActivation.Oscillator.Observables.duality
#print axioms GaussianActivation.Oscillator.Observables.duality
#check GaussianActivation.Oscillator.Observables.matrix_order
#print axioms GaussianActivation.Oscillator.Observables.matrix_order

-- GaussianActivationFull.NormalInstrument
#check GaussianActivation.Oscillator.branch_probability
#print axioms GaussianActivation.Oscillator.branch_probability
#check GaussianActivation.Oscillator.Outcomes.on_purification
#print axioms GaussianActivation.Oscillator.Outcomes.on_purification
#check GaussianActivation.Oscillator.Operation.act_one
#print axioms GaussianActivation.Oscillator.Operation.act_one
#check GaussianActivation.Oscillator.Operation.extension_trace
#print axioms GaussianActivation.Oscillator.Operation.extension_trace
#check GaussianActivation.Oscillator.Operation.branch_norm
#print axioms GaussianActivation.Oscillator.Operation.branch_norm
#check GaussianActivation.Oscillator.Instrument.extension_sum
#print axioms GaussianActivation.Oscillator.Instrument.extension_sum
#check GaussianActivation.Oscillator.Instrument.extension
#print axioms GaussianActivation.Oscillator.Instrument.extension
#check GaussianActivation.Oscillator.Observables.IsInstrument
#print axioms GaussianActivation.Oscillator.Observables.IsInstrument
#check GaussianActivation.Oscillator.Observables.instrument_iff
#print axioms GaussianActivation.Oscillator.Observables.instrument_iff

-- GaussianActivationFull.Layout
#check GaussianActivation.Oscillator.Layout
#print axioms GaussianActivation.Oscillator.Layout
#check GaussianActivation.Oscillator.Layout.id
#print axioms GaussianActivation.Oscillator.Layout.id
#check GaussianActivation.Oscillator.Layout.zero
#print axioms GaussianActivation.Oscillator.Layout.zero
#check GaussianActivation.Oscillator.Layout.comp
#print axioms GaussianActivation.Oscillator.Layout.comp
#check GaussianActivation.Oscillator.Layout.tensor
#print axioms GaussianActivation.Oscillator.Layout.tensor
#check GaussianActivation.Oscillator.Layout.omitLeft
#print axioms GaussianActivation.Oscillator.Layout.omitLeft
#check GaussianActivation.Oscillator.Layout.addLeft
#print axioms GaussianActivation.Oscillator.Layout.addLeft
#check GaussianActivation.Oscillator.Layout.omitRight
#print axioms GaussianActivation.Oscillator.Layout.omitRight
#check GaussianActivation.Oscillator.Layout.addRight
#print axioms GaussianActivation.Oscillator.Layout.addRight
#check GaussianActivation.Oscillator.Layout.assoc
#print axioms GaussianActivation.Oscillator.Layout.assoc
#check GaussianActivation.Oscillator.Layout.unassoc
#print axioms GaussianActivation.Oscillator.Layout.unassoc
#check GaussianActivation.Oscillator.Layout.pull
#print axioms GaussianActivation.Oscillator.Layout.pull
#check GaussianActivation.Oscillator.Layout.pull_eval
#print axioms GaussianActivation.Oscillator.Layout.pull_eval
#check GaussianActivation.Oscillator.Layout.normal
#print axioms GaussianActivation.Oscillator.Layout.normal
#check GaussianActivation.Oscillator.Layout.photon
#print axioms GaussianActivation.Oscillator.Layout.photon
#check GaussianActivation.Oscillator.Layout.budget
#print axioms GaussianActivation.Oscillator.Layout.budget
#check GaussianActivation.Oscillator.Layout.decoder
#print axioms GaussianActivation.Oscillator.Layout.decoder

-- GaussianActivationFull.Regrouping
#check GaussianActivation.Oscillator.Transfer
#print axioms GaussianActivation.Oscillator.Transfer
#check GaussianActivation.Oscillator.Transfer.refl
#print axioms GaussianActivation.Oscillator.Transfer.refl
#check GaussianActivation.Oscillator.Transfer.trans
#print axioms GaussianActivation.Oscillator.Transfer.trans
#check GaussianActivation.Oscillator.Transfer.prod
#print axioms GaussianActivation.Oscillator.Transfer.prod
#check GaussianActivation.Oscillator.Transfer.pulled
#print axioms GaussianActivation.Oscillator.Transfer.pulled
#check GaussianActivation.Oscillator.Transfer.read
#print axioms GaussianActivation.Oscillator.Transfer.read
#check GaussianActivation.Oscillator.Transfer.split
#print axioms GaussianActivation.Oscillator.Transfer.split
#check GaussianActivation.Oscillator.Transfer.codes
#print axioms GaussianActivation.Oscillator.Transfer.codes
#check GaussianActivation.Oscillator.Parallel.space
#print axioms GaussianActivation.Oscillator.Parallel.space
#check GaussianActivation.Oscillator.Parallel.wire
#print axioms GaussianActivation.Oscillator.Parallel.wire
#check GaussianActivation.Oscillator.Parallel.modes
#print axioms GaussianActivation.Oscillator.Parallel.modes
#check GaussianActivation.Oscillator.Parallel.block
#print axioms GaussianActivation.Oscillator.Parallel.block
#check GaussianActivation.Oscillator.Parallel.combine
#print axioms GaussianActivation.Oscillator.Parallel.combine
#check GaussianActivation.Oscillator.Parallel.regroup
#print axioms GaussianActivation.Oscillator.Parallel.regroup
#check GaussianActivation.Oscillator.Parallel.fixed_order
#print axioms GaussianActivation.Oscillator.Parallel.fixed_order

-- GaussianActivationFull.OperatorCapacity
#check GaussianActivation.Oscillator.Parallel.Process
#print axioms GaussianActivation.Oscillator.Parallel.Process
#check GaussianActivation.Oscillator.Parallel.Product
#print axioms GaussianActivation.Oscillator.Parallel.Product
#check GaussianActivation.Oscillator.Parallel.by_coherent_dyads
#print axioms GaussianActivation.Oscillator.Parallel.by_coherent_dyads
#check GaussianActivation.Oscillator.Parallel.Product.unique
#print axioms GaussianActivation.Oscillator.Parallel.Product.unique
#check GaussianActivation.Oscillator.Parallel.emptyChannel
#print axioms GaussianActivation.Oscillator.Parallel.emptyChannel
#check GaussianActivation.Oscillator.Parallel.Power
#print axioms GaussianActivation.Oscillator.Parallel.Power
#check GaussianActivation.Oscillator.Parallel.Power.unique
#print axioms GaussianActivation.Oscillator.Parallel.Power.unique
#check GaussianActivation.Oscillator.Parallel.power_action
#print axioms GaussianActivation.Oscillator.Parallel.power_action
#check GaussianActivation.Oscillator.Parallel.experiment
#print axioms GaussianActivation.Oscillator.Parallel.experiment
#check GaussianActivation.Oscillator.Parallel.code
#print axioms GaussianActivation.Oscillator.Parallel.code
#check GaussianActivation.Oscillator.Parallel.transmits
#print axioms GaussianActivation.Oscillator.Parallel.transmits
#check GaussianActivation.Oscillator.Parallel.capacity
#print axioms GaussianActivation.Oscillator.Parallel.capacity
#check GaussianActivation.Oscillator.Parallel.finite
#print axioms GaussianActivation.Oscillator.Parallel.finite
#check GaussianActivation.Oscillator.Parallel.experiment_iff
#print axioms GaussianActivation.Oscillator.Parallel.experiment_iff
#check GaussianActivation.Oscillator.Parallel.code_iff
#print axioms GaussianActivation.Oscillator.Parallel.code_iff
#check GaussianActivation.Oscillator.Parallel.transmits_iff
#print axioms GaussianActivation.Oscillator.Parallel.transmits_iff
#check GaussianActivation.Oscillator.Parallel.capacity_eq
#print axioms GaussianActivation.Oscillator.Parallel.capacity_eq
#check GaussianActivation.Oscillator.Parallel.finite_eq
#print axioms GaussianActivation.Oscillator.Parallel.finite_eq

-- GaussianActivationFull.TensorChannels
#check GaussianActivation.Oscillator.Parallel.product_pair
#print axioms GaussianActivation.Oscillator.Parallel.product_pair
#check GaussianActivation.Oscillator.Parallel.joint_eq
#print axioms GaussianActivation.Oscillator.Parallel.joint_eq
#check GaussianActivation.Oscillator.Parallel.joint_formula
#print axioms GaussianActivation.Oscillator.Parallel.joint_formula
#check GaussianActivation.Oscillator.Channel.comp
#print axioms GaussianActivation.Oscillator.Channel.comp
#check GaussianActivation.Oscillator.Channel.extension
#print axioms GaussianActivation.Oscillator.Channel.extension
#check GaussianActivation.Oscillator.Channel.reverse_compress
#print axioms GaussianActivation.Oscillator.Channel.reverse_compress
#check GaussianActivation.Oscillator.Parallel.right_tensor
#print axioms GaussianActivation.Oscillator.Parallel.right_tensor
#check GaussianActivation.Oscillator.Parallel.exchange
#print axioms GaussianActivation.Oscillator.Parallel.exchange
#check GaussianActivation.Oscillator.Parallel.tensor_exists
#print axioms GaussianActivation.Oscillator.Parallel.tensor_exists
#check GaussianActivation.Oscillator.Parallel.power_exists
#print axioms GaussianActivation.Oscillator.Parallel.power_exists
#check GaussianActivation.Oscillator.Parallel.tensor_acts
#print axioms GaussianActivation.Oscillator.Parallel.tensor_acts

-- GaussianActivationFull.UniversalCapacity
#check GaussianActivation.Oscillator.Parallel.realize
#print axioms GaussianActivation.Oscillator.Parallel.realize
#check GaussianActivation.Oscillator.Parallel.realize_acts
#print axioms GaussianActivation.Oscillator.Parallel.realize_acts
#check GaussianActivation.Oscillator.Parallel.tensor
#print axioms GaussianActivation.Oscillator.Parallel.tensor
#check GaussianActivation.Oscillator.Parallel.tensor_product
#print axioms GaussianActivation.Oscillator.Parallel.tensor_product
#check GaussianActivation.Oscillator.Parallel.tensor_capacity
#print axioms GaussianActivation.Oscillator.Parallel.tensor_capacity
#check GaussianActivation.Oscillator.Parallel.Zero
#print axioms GaussianActivation.Oscillator.Parallel.Zero
#check GaussianActivation.Oscillator.Parallel.zero_iff
#print axioms GaussianActivation.Oscillator.Parallel.zero_iff
#check GaussianActivation.Oscillator.Parallel.optical
#print axioms GaussianActivation.Oscillator.Parallel.optical
#check GaussianActivation.Oscillator.Parallel.optical_action
#print axioms GaussianActivation.Oscillator.Parallel.optical_action
#check GaussianActivation.Oscillator.Parallel.helper
#print axioms GaussianActivation.Oscillator.Parallel.helper
#check GaussianActivation.Oscillator.Parallel.helper_action
#print axioms GaussianActivation.Oscillator.Parallel.helper_action
#check GaussianActivation.Oscillator.Parallel.ssy
#print axioms GaussianActivation.Oscillator.Parallel.ssy
#check GaussianActivation.Oscillator.Parallel.ssy_action
#print axioms GaussianActivation.Oscillator.Parallel.ssy_action
#check GaussianActivation.Oscillator.Parallel.zero_helper
#print axioms GaussianActivation.Oscillator.Parallel.zero_helper
#check GaussianActivation.Oscillator.Parallel.zero_ssy
#print axioms GaussianActivation.Oscillator.Parallel.zero_ssy
#check GaussianActivation.Oscillator.Parallel.zero_ppt
#print axioms GaussianActivation.Oscillator.Parallel.zero_ppt
#check GaussianActivation.Oscillator.Parallel.jointCapacity
#print axioms GaussianActivation.Oscillator.Parallel.jointCapacity
#check GaussianActivation.Oscillator.Parallel.universal
#print axioms GaussianActivation.Oscillator.Parallel.universal
#check GaussianActivation.Oscillator.Parallel.universal_physical
#print axioms GaussianActivation.Oscillator.Parallel.universal_physical
#check GaussianActivation.Oscillator.Parallel.universal_ssy
#print axioms GaussianActivation.Oscillator.Parallel.universal_ssy
#check GaussianActivation.Oscillator.Parallel.same_budget
#print axioms GaussianActivation.Oscillator.Parallel.same_budget
#check GaussianActivation.Oscillator.Parallel.Activates
#print axioms GaussianActivation.Oscillator.Parallel.Activates
#check GaussianActivation.Oscillator.Parallel.activates_iff
#print axioms GaussianActivation.Oscillator.Parallel.activates_iff
#check GaussianActivation.Oscillator.Parallel.zoo
#print axioms GaussianActivation.Oscillator.Parallel.zoo
#check GaussianActivation.Oscillator.Parallel.perturbed
#print axioms GaussianActivation.Oscillator.Parallel.perturbed
#check GaussianActivation.Oscillator.Parallel.added_noise
#print axioms GaussianActivation.Oscillator.Parallel.added_noise
#check GaussianActivation.Oscillator.Parallel.single
#print axioms GaussianActivation.Oscillator.Parallel.single
#check GaussianActivation.Oscillator.Parallel.attenuator
#print axioms GaussianActivation.Oscillator.Parallel.attenuator
#check GaussianActivation.Oscillator.Parallel.quantitative_loss
#print axioms GaussianActivation.Oscillator.Parallel.quantitative_loss

-- GaussianActivationFull.ExponentialVectors
#check GaussianActivation.Oscillator.Occupations.expVec
#print axioms GaussianActivation.Oscillator.Occupations.expVec
#check GaussianActivation.Oscillator.Occupations.fock_exponential
#print axioms GaussianActivation.Oscillator.Occupations.fock_exponential
#check GaussianActivation.Oscillator.Occupations.scaled_exp
#print axioms GaussianActivation.Oscillator.Occupations.scaled_exp
#check GaussianActivation.Oscillator.Occupations.homogeneous
#print axioms GaussianActivation.Oscillator.Occupations.homogeneous
#check GaussianActivation.Oscillator.Occupations.passive
#print axioms GaussianActivation.Oscillator.Occupations.passive
#check GaussianActivation.Oscillator.Occupations.change_basis
#print axioms GaussianActivation.Oscillator.Occupations.change_basis
#check GaussianActivation.Oscillator.Occupations.tensor_exponential
#print axioms GaussianActivation.Oscillator.Occupations.tensor_exponential
#check GaussianActivation.Oscillator.Occupations.mono
#print axioms GaussianActivation.Oscillator.Occupations.mono
#check GaussianActivation.Oscillator.Occupations.one_coeff
#print axioms GaussianActivation.Oscillator.Occupations.one_coeff

-- GaussianActivationFull.OccupationNumbers
#check GaussianActivation.Oscillator.Occupations.empty
#print axioms GaussianActivation.Oscillator.Occupations.empty
#check GaussianActivation.Oscillator.Occupations.quad
#print axioms GaussianActivation.Oscillator.Occupations.quad
#check GaussianActivation.Oscillator.Occupations.basis
#print axioms GaussianActivation.Oscillator.Occupations.basis
#check GaussianActivation.Oscillator.Occupations.occupation_basis
#print axioms GaussianActivation.Oscillator.Occupations.occupation_basis

-- GaussianActivationFull.NumberGraph
#check GaussianActivation.Oscillator.Occupations.select_level
#print axioms GaussianActivation.Oscillator.Occupations.select_level
#check GaussianActivation.Oscillator.Occupations.diagonal_observable
#print axioms GaussianActivation.Oscillator.Occupations.diagonal_observable
#check GaussianActivation.Oscillator.Occupations.total_count
#print axioms GaussianActivation.Oscillator.Occupations.total_count
#check GaussianActivation.Oscillator.Occupations.diagonal_applies
#print axioms GaussianActivation.Oscillator.Occupations.diagonal_applies
#check GaussianActivation.Oscillator.Occupations.occupation_calculus
#print axioms GaussianActivation.Oscillator.Occupations.occupation_calculus
#check GaussianActivation.Oscillator.Occupations.photon_number
#print axioms GaussianActivation.Oscillator.Occupations.photon_number

-- GaussianActivationFull.DisplacementIntegral
#check GaussianActivation.Sensitivity.Noise.sample
#print axioms GaussianActivation.Sensitivity.Noise.sample
#check GaussianActivation.Sensitivity.Noise.sample_bound
#print axioms GaussianActivation.Sensitivity.Noise.sample_bound
#check GaussianActivation.Sensitivity.Noise.sample_measurable
#print axioms GaussianActivation.Sensitivity.Noise.sample_measurable
#check GaussianActivation.Sensitivity.Noise.integrable
#print axioms GaussianActivation.Sensitivity.Noise.integrable
#check GaussianActivation.Sensitivity.Noise.bochner_channel
#print axioms GaussianActivation.Sensitivity.Noise.bochner_channel
#check GaussianActivation.Sensitivity.Noise.average_continuous
#print axioms GaussianActivation.Sensitivity.Noise.average_continuous
#check GaussianActivation.Sensitivity.Noise.average_limit
#print axioms GaussianActivation.Sensitivity.Noise.average_limit

-- GaussianActivationFull.NoiseNeighborhood
#check GaussianActivation.Sensitivity.Small
#print axioms GaussianActivation.Sensitivity.Small
#check GaussianActivation.Sensitivity.perturbed
#print axioms GaussianActivation.Sensitivity.perturbed
#check GaussianActivation.Sensitivity.perturbed_path
#print axioms GaussianActivation.Sensitivity.perturbed_path
#check GaussianActivation.Sensitivity.covariance_ball
#print axioms GaussianActivation.Sensitivity.covariance_ball
#check GaussianActivation.Sensitivity.noise_neighborhood
#print axioms GaussianActivation.Sensitivity.noise_neighborhood

-- GaussianActivationFull.UniformKeys
#check GaussianActivation.Oscillator.KeyModel.scale_dyad
#print axioms GaussianActivation.Oscillator.KeyModel.scale_dyad
#check GaussianActivation.Oscillator.KeyModel.coin
#print axioms GaussianActivation.Oscillator.KeyModel.coin
#check GaussianActivation.Oscillator.KeyModel.coinBranch
#print axioms GaussianActivation.Oscillator.KeyModel.coinBranch
#check GaussianActivation.Oscillator.KeyModel.coin_eval
#print axioms GaussianActivation.Oscillator.KeyModel.coin_eval
#check GaussianActivation.Oscillator.KeyModel.randomKey
#print axioms GaussianActivation.Oscillator.KeyModel.randomKey
#check GaussianActivation.Oscillator.KeyModel.alwaysGuess
#print axioms GaussianActivation.Oscillator.KeyModel.alwaysGuess
#check GaussianActivation.Oscillator.KeyModel.fraction
#print axioms GaussianActivation.Oscillator.KeyModel.fraction
#check GaussianActivation.Oscillator.KeyModel.fraction_trace
#print axioms GaussianActivation.Oscillator.KeyModel.fraction_trace
#check GaussianActivation.Oscillator.KeyModel.uniform_outcomes
#print axioms GaussianActivation.Oscillator.KeyModel.uniform_outcomes

-- GaussianActivationFull.KeyExamples
#check GaussianActivation.Oscillator.KeyModel.uniform_secrecy
#print axioms GaussianActivation.Oscillator.KeyModel.uniform_secrecy
#check GaussianActivation.Oscillator.KeyModel.uniform_success
#print axioms GaussianActivation.Oscillator.KeyModel.uniform_success
#check GaussianActivation.Oscillator.KeyModel.attains_equality
#print axioms GaussianActivation.Oscillator.KeyModel.attains_equality
#check GaussianActivation.Oscillator.KeyModel.copies
#print axioms GaussianActivation.Oscillator.KeyModel.copies
#check GaussianActivation.Oscillator.KeyModel.block_equality
#print axioms GaussianActivation.Oscillator.KeyModel.block_equality
#check GaussianActivation.Oscillator.KeyModel.zero_achievable
#print axioms GaussianActivation.Oscillator.KeyModel.zero_achievable

-- GaussianActivationFull.TensorGaussian
#check GaussianActivation.GaussianInputs.exists_output
#print axioms GaussianActivation.GaussianInputs.exists_output
#check GaussianActivation.GaussianInputs.physical_output
#print axioms GaussianActivation.GaussianInputs.physical_output
#check GaussianActivation.GaussianInputs.box_product
#print axioms GaussianActivation.GaussianInputs.box_product

-- GaussianActivationFull.ManyUses
#check GaussianActivation.GaussianInputs.empty
#print axioms GaussianActivation.GaussianInputs.empty
#check GaussianActivation.GaussianInputs.empty_valid
#print axioms GaussianActivation.GaussianInputs.empty_valid
#check GaussianActivation.GaussianInputs.power_factors
#print axioms GaussianActivation.GaussianInputs.power_factors
#check GaussianActivation.GaussianInputs.Ordered
#print axioms GaussianActivation.GaussianInputs.Ordered
#check GaussianActivation.GaussianInputs.ordered
#print axioms GaussianActivation.GaussianInputs.ordered
#check GaussianActivation.GaussianInputs.block_obstruction
#print axioms GaussianActivation.GaussianInputs.block_obstruction
#check GaussianActivation.GaussianInputs.finite_product
#print axioms GaussianActivation.GaussianInputs.finite_product

-- GaussianActivationFull.CompactSpectrum
#check GaussianActivation.Oscillator.compact_rank
#print axioms GaussianActivation.Oscillator.compact_rank
#check GaussianActivation.Oscillator.operator_compact
#print axioms GaussianActivation.Oscillator.operator_compact
#check GaussianActivation.Oscillator.spectral_subspace
#print axioms GaussianActivation.Oscillator.spectral_subspace
#check GaussianActivation.Oscillator.spectral_basis
#print axioms GaussianActivation.Oscillator.spectral_basis

-- GaussianActivationFull.ExchangeEntropy
#check GaussianActivation.Oscillator.admits_diagonal
#print axioms GaussianActivation.Oscillator.admits_diagonal
#check GaussianActivation.Oscillator.transfer_gram_entropy
#print axioms GaussianActivation.Oscillator.transfer_gram_entropy
#check GaussianActivation.Oscillator.exchange_entropy
#print axioms GaussianActivation.Oscillator.exchange_entropy
#check GaussianActivation.Oscillator.Information.every_environment
#print axioms GaussianActivation.Oscillator.Information.every_environment
#check GaussianActivation.Oscillator.basis_determines
#print axioms GaussianActivation.Oscillator.basis_determines
#check GaussianActivation.Oscillator.transpose_gram
#print axioms GaussianActivation.Oscillator.transpose_gram

-- GaussianActivationFull.PurifiedInformation
#check GaussianActivation.Oscillator.schmidt_sum
#print axioms GaussianActivation.Oscillator.schmidt_sum
#check GaussianActivation.Oscillator.column_entropy
#print axioms GaussianActivation.Oscillator.column_entropy
#check GaussianActivation.Oscillator.Channel.withReference
#print axioms GaussianActivation.Oscillator.Channel.withReference
#check GaussianActivation.Oscillator.slice_pure
#print axioms GaussianActivation.Oscillator.slice_pure
#check GaussianActivation.Oscillator.reference_gram
#print axioms GaussianActivation.Oscillator.reference_gram
#check GaussianActivation.Oscillator.entropy_iff_columns
#print axioms GaussianActivation.Oscillator.entropy_iff_columns
#check GaussianActivation.Oscillator.reference_entropy
#print axioms GaussianActivation.Oscillator.reference_entropy
#check GaussianActivation.Oscillator.information_iff_reference
#print axioms GaussianActivation.Oscillator.information_iff_reference
#check GaussianActivation.Oscillator.reference_exists
#print axioms GaussianActivation.Oscillator.reference_exists

-- GaussianActivationFull.ExchangeFactors
#check GaussianActivation.Oscillator.Layout.exchange
#print axioms GaussianActivation.Oscillator.Layout.exchange
#check GaussianActivation.Oscillator.Transfer.exchange
#print axioms GaussianActivation.Oscillator.Transfer.exchange
#check GaussianActivation.Oscillator.Transfer.power
#print axioms GaussianActivation.Oscillator.Transfer.power
#check GaussianActivation.Oscillator.Transfer.achievable
#print axioms GaussianActivation.Oscillator.Transfer.achievable
#check GaussianActivation.Oscillator.exchange_capacity
#print axioms GaussianActivation.Oscillator.exchange_capacity
#check GaussianActivation.Oscillator.Parallel.exchange_order
#print axioms GaussianActivation.Oscillator.Parallel.exchange_order
#check GaussianActivation.Oscillator.Parallel.loss_ssy_equal
#print axioms GaussianActivation.Oscillator.Parallel.loss_ssy_equal
#check GaussianActivation.Oscillator.Parallel.quantitative_ssy
#print axioms GaussianActivation.Oscillator.Parallel.quantitative_ssy

-- GaussianActivationFull.Strip
#check GaussianActivation.Oscillator.Parallel.strip
#print axioms GaussianActivation.Oscillator.Parallel.strip
#check GaussianActivation.Oscillator.Parallel.upper
#print axioms GaussianActivation.Oscillator.Parallel.upper
#check GaussianActivation.Oscillator.Parallel.breaking
#print axioms GaussianActivation.Oscillator.Parallel.breaking
#check GaussianActivation.Oscillator.Parallel.least_modes
#print axioms GaussianActivation.Oscillator.Parallel.least_modes

-- GaussianActivationFull.VectorFidelity
#check GaussianActivation.Oscillator.Strong.pure_sum
#print axioms GaussianActivation.Oscillator.Strong.pure_sum
#check GaussianActivation.Oscillator.Strong.vector_symbol
#print axioms GaussianActivation.Oscillator.Strong.vector_symbol
#check GaussianActivation.Oscillator.Strong.vector_pos
#print axioms GaussianActivation.Oscillator.Strong.vector_pos
#check GaussianActivation.Oscillator.Strong.dual_vector
#print axioms GaussianActivation.Oscillator.Strong.dual_vector
#check GaussianActivation.Oscillator.Strong.experiment
#print axioms GaussianActivation.Oscillator.Strong.experiment
#check GaussianActivation.Oscillator.Strong.realize
#print axioms GaussianActivation.Oscillator.Strong.realize

-- GaussianActivationFull.StrongCapacity
#check GaussianActivation.Oscillator.Strong.transfer
#print axioms GaussianActivation.Oscillator.Strong.transfer
#check GaussianActivation.Oscillator.Strong.pad
#print axioms GaussianActivation.Oscillator.Strong.pad
#check GaussianActivation.Oscillator.Strong.Sends
#print axioms GaussianActivation.Oscillator.Strong.Sends
#check GaussianActivation.Oscillator.Strong.strong_sequence
#print axioms GaussianActivation.Oscillator.Strong.strong_sequence
#check GaussianActivation.Oscillator.Strong.to_transmits
#print axioms GaussianActivation.Oscillator.Strong.to_transmits
#check GaussianActivation.Oscillator.Parallel.positive_of_strong
#print axioms GaussianActivation.Oscillator.Parallel.positive_of_strong
#check GaussianActivation.Oscillator.Parallel.universal_strong
#print axioms GaussianActivation.Oscillator.Parallel.universal_strong
#check GaussianActivation.Oscillator.Parallel.ssy_strong
#print axioms GaussianActivation.Oscillator.Parallel.ssy_strong

-- GaussianActivationFull.PositionBasis
#check GaussianActivation.Oscillator.Occupations.unit_basis
#print axioms GaussianActivation.Oscillator.Occupations.unit_basis
#check GaussianActivation.Oscillator.Occupations.position_basis
#print axioms GaussianActivation.Oscillator.Occupations.position_basis
#check GaussianActivation.Oscillator.Occupations.reflectMomentum
#print axioms GaussianActivation.Oscillator.Occupations.reflectMomentum
#check GaussianActivation.Oscillator.Occupations.reflect_coord
#print axioms GaussianActivation.Oscillator.Occupations.reflect_coord
#check GaussianActivation.Oscillator.Occupations.reflect_add
#print axioms GaussianActivation.Oscillator.Occupations.reflect_add
#check GaussianActivation.Oscillator.Occupations.reflect_neg
#print axioms GaussianActivation.Oscillator.Occupations.reflect_neg
#check GaussianActivation.Oscillator.Occupations.reflect_twice
#print axioms GaussianActivation.Oscillator.Occupations.reflect_twice
#check GaussianActivation.Oscillator.Occupations.reflect_inner
#print axioms GaussianActivation.Oscillator.Occupations.reflect_inner
#check GaussianActivation.Oscillator.Occupations.reflect_real
#print axioms GaussianActivation.Oscillator.Occupations.reflect_real
#check GaussianActivation.Oscillator.Occupations.reflect_imaginary
#print axioms GaussianActivation.Oscillator.Occupations.reflect_imaginary

-- GaussianActivationFull.MomentumReflection
#check GaussianActivation.Oscillator.Occupations.conjugate_ket
#print axioms GaussianActivation.Oscillator.Occupations.conjugate_ket
#check GaussianActivation.Oscillator.Occupations.adjoint_weyl
#print axioms GaussianActivation.Oscillator.Occupations.adjoint_weyl
#check GaussianActivation.Oscillator.Occupations.conjugate_phase
#print axioms GaussianActivation.Oscillator.Occupations.conjugate_phase
#check GaussianActivation.Oscillator.Occupations.transpose_action
#print axioms GaussianActivation.Oscillator.Occupations.transpose_action
#check GaussianActivation.Oscillator.Occupations.transpose_characteristic
#print axioms GaussianActivation.Oscillator.Occupations.transpose_characteristic

-- GaussianActivationFull.Divergence
#check GaussianActivation.Oscillator.Chart.finite_of_frequent_bound
#print axioms GaussianActivation.Oscillator.Chart.finite_of_frequent_bound
#check GaussianActivation.Oscillator.Chart.infinite_photons
#print axioms GaussianActivation.Oscillator.Chart.infinite_photons

-- GaussianActivationFull.Ultraweak
#check GaussianActivation.Oscillator.Observables.UltraContinuous
#print axioms GaussianActivation.Oscillator.Observables.UltraContinuous
#check GaussianActivation.Oscillator.Observables.finite_probes
#print axioms GaussianActivation.Oscillator.Observables.finite_probes
#check GaussianActivation.Oscillator.Observables.ultraweak_iff
#print axioms GaussianActivation.Oscillator.Observables.ultraweak_iff
#check GaussianActivation.Oscillator.Observables.ultraweak_duality
#print axioms GaussianActivation.Oscillator.Observables.ultraweak_duality

-- GaussianActivationFull.Field
#check GaussianActivation.Oscillator.Quadrature.orbit
#print axioms GaussianActivation.Oscillator.Quadrature.orbit
#check GaussianActivation.Oscillator.Quadrature.zero_time
#print axioms GaussianActivation.Oscillator.Quadrature.zero_time
#check GaussianActivation.Oscillator.Quadrature.continuous_orbit
#print axioms GaussianActivation.Oscillator.Quadrature.continuous_orbit
#check GaussianActivation.Oscillator.Quadrature.orbit_add
#print axioms GaussianActivation.Oscillator.Quadrature.orbit_add
#check GaussianActivation.Oscillator.Quadrature.adjoint_orbit
#print axioms GaussianActivation.Oscillator.Quadrature.adjoint_orbit
#check GaussianActivation.Oscillator.Quadrature.Field
#print axioms GaussianActivation.Oscillator.Quadrature.Field
#check GaussianActivation.Oscillator.Quadrature.primitive
#print axioms GaussianActivation.Oscillator.Quadrature.primitive
#check GaussianActivation.Oscillator.Quadrature.deriv_primitive
#print axioms GaussianActivation.Oscillator.Quadrature.deriv_primitive
#check GaussianActivation.Oscillator.Quadrature.translate_primitive
#print axioms GaussianActivation.Oscillator.Quadrature.translate_primitive
#check GaussianActivation.Oscillator.Quadrature.field_primitive
#print axioms GaussianActivation.Oscillator.Quadrature.field_primitive
#check GaussianActivation.Oscillator.Quadrature.adjoint_primitive
#print axioms GaussianActivation.Oscillator.Quadrature.adjoint_primitive
#check GaussianActivation.Oscillator.Quadrature.Field.unique
#print axioms GaussianActivation.Oscillator.Quadrature.Field.unique
#check GaussianActivation.Oscillator.Quadrature.Field.symmetric
#print axioms GaussianActivation.Oscillator.Quadrature.Field.symmetric
#check GaussianActivation.Oscillator.Quadrature.selfadjoint
#print axioms GaussianActivation.Oscillator.Quadrature.selfadjoint

-- GaussianActivationFull.Differential
#check GaussianActivation.Oscillator.Quadrature.step
#print axioms GaussianActivation.Oscillator.Quadrature.step
#check GaussianActivation.Oscillator.Quadrature.field_iff
#print axioms GaussianActivation.Oscillator.Quadrature.field_iff
#check GaussianActivation.Oscillator.Quadrature.step_inner
#print axioms GaussianActivation.Oscillator.Quadrature.step_inner
#check GaussianActivation.Oscillator.Quadrature.of_inner_limit
#print axioms GaussianActivation.Oscillator.Quadrature.of_inner_limit
#check GaussianActivation.Oscillator.Quadrature.slope_limit
#print axioms GaussianActivation.Oscillator.Quadrature.slope_limit
#check GaussianActivation.Oscillator.Quadrature.exp_limit
#print axioms GaussianActivation.Oscillator.Quadrature.exp_limit
#check GaussianActivation.Oscillator.Quadrature.near
#print axioms GaussianActivation.Oscillator.Quadrature.near
#check GaussianActivation.Oscillator.Quadrature.grid
#print axioms GaussianActivation.Oscillator.Quadrature.grid
#check GaussianActivation.Oscillator.Quadrature.along
#print axioms GaussianActivation.Oscillator.Quadrature.along
#check GaussianActivation.Oscillator.Quadrature.atPair
#print axioms GaussianActivation.Oscillator.Quadrature.atPair
#check GaussianActivation.Oscillator.Quadrature.apart
#print axioms GaussianActivation.Oscillator.Quadrature.apart
#check GaussianActivation.Oscillator.Quadrature.covDiff
#print axioms GaussianActivation.Oscillator.Quadrature.covDiff
#check GaussianActivation.Oscillator.Quadrature.Differential
#print axioms GaussianActivation.Oscillator.Quadrature.Differential
#check GaussianActivation.Oscillator.Quadrature.nearby_left
#print axioms GaussianActivation.Oscillator.Quadrature.nearby_left
#check GaussianActivation.Oscillator.Quadrature.nearby_right
#print axioms GaussianActivation.Oscillator.Quadrature.nearby_right
#check GaussianActivation.Oscillator.Quadrature.pair_limit
#print axioms GaussianActivation.Oscillator.Quadrature.pair_limit
#check GaussianActivation.Oscillator.Quadrature.apart_limit
#print axioms GaussianActivation.Oscillator.Quadrature.apart_limit
#check GaussianActivation.Oscillator.Quadrature.Differential.mul
#print axioms GaussianActivation.Oscillator.Quadrature.Differential.mul
#check GaussianActivation.Oscillator.Quadrature.Differential.pull
#print axioms GaussianActivation.Oscillator.Quadrature.Differential.pull

-- GaussianActivationFull.WeakCCR
#check GaussianActivation.Oscillator.Quadrature.char_along
#print axioms GaussianActivation.Oscillator.Quadrature.char_along
#check GaussianActivation.Oscillator.Quadrature.split_pair
#print axioms GaussianActivation.Oscillator.Quadrature.split_pair
#check GaussianActivation.Oscillator.Quadrature.gaussian_differential
#print axioms GaussianActivation.Oscillator.Quadrature.gaussian_differential
#check GaussianActivation.Oscillator.Quadrature.coeff
#print axioms GaussianActivation.Oscillator.Quadrature.coeff
#check GaussianActivation.Oscillator.Quadrature.continuous_coeff
#print axioms GaussianActivation.Oscillator.Quadrature.continuous_coeff
#check GaussianActivation.Oscillator.Quadrature.inner_pair
#print axioms GaussianActivation.Oscillator.Quadrature.inner_pair
#check GaussianActivation.Oscillator.Quadrature.adjustment
#print axioms GaussianActivation.Oscillator.Quadrature.adjustment
#check GaussianActivation.Oscillator.Quadrature.step_expansion
#print axioms GaussianActivation.Oscillator.Quadrature.step_expansion
#check GaussianActivation.Oscillator.Quadrature.correction
#print axioms GaussianActivation.Oscillator.Quadrature.correction
#check GaussianActivation.Oscillator.Quadrature.Field.cross_limit
#print axioms GaussianActivation.Oscillator.Quadrature.Field.cross_limit
#check GaussianActivation.Oscillator.Quadrature.neg_near
#print axioms GaussianActivation.Oscillator.Quadrature.neg_near
#check GaussianActivation.Oscillator.Quadrature.reversed_grid
#print axioms GaussianActivation.Oscillator.Quadrature.reversed_grid
#check GaussianActivation.Oscillator.Quadrature.commutator_difference
#print axioms GaussianActivation.Oscillator.Quadrature.commutator_difference
#check GaussianActivation.Oscillator.Quadrature.weak_ccr
#print axioms GaussianActivation.Oscillator.Quadrature.weak_ccr

-- GaussianActivationFull.Moments
#check GaussianActivation.Oscillator.Quadrature.VectorMoments
#print axioms GaussianActivation.Oscillator.Quadrature.VectorMoments
#check GaussianActivation.Oscillator.Quadrature.Field.first
#print axioms GaussianActivation.Oscillator.Quadrature.Field.first
#check GaussianActivation.Oscillator.Quadrature.Field.moment_pair
#print axioms GaussianActivation.Oscillator.Quadrature.Field.moment_pair
#check GaussianActivation.Oscillator.Quadrature.VectorMoments.diff
#print axioms GaussianActivation.Oscillator.Quadrature.VectorMoments.diff
#check GaussianActivation.Oscillator.Quadrature.Differential.moments
#print axioms GaussianActivation.Oscillator.Quadrature.Differential.moments
#check GaussianActivation.Oscillator.Quadrature.differential_iff
#print axioms GaussianActivation.Oscillator.Quadrature.differential_iff
#check GaussianActivation.Oscillator.Quadrature.Moments
#print axioms GaussianActivation.Oscillator.Quadrature.Moments
#check GaussianActivation.Oscillator.Quadrature.read
#print axioms GaussianActivation.Oscillator.Quadrature.read
#check GaussianActivation.Oscillator.Quadrature.read_continuous
#print axioms GaussianActivation.Oscillator.Quadrature.read_continuous
#check GaussianActivation.Oscillator.Quadrature.moments_iff
#print axioms GaussianActivation.Oscillator.Quadrature.moments_iff
#check GaussianActivation.Oscillator.Quadrature.moments_unique
#print axioms GaussianActivation.Oscillator.Quadrature.moments_unique
#check GaussianActivation.Oscillator.Quadrature.gaussian_moments
#print axioms GaussianActivation.Oscillator.Quadrature.gaussian_moments
#check GaussianActivation.Oscillator.Quadrature.covariance_action
#print axioms GaussianActivation.Oscillator.Quadrature.covariance_action

-- GaussianActivationFull.StrongCCR
#check GaussianActivation.Oscillator.Quadrature.Field.zero
#print axioms GaussianActivation.Oscillator.Quadrature.Field.zero
#check GaussianActivation.Oscillator.Quadrature.Field.plus
#print axioms GaussianActivation.Oscillator.Quadrature.Field.plus
#check GaussianActivation.Oscillator.Quadrature.Field.scale
#print axioms GaussianActivation.Oscillator.Quadrature.Field.scale
#check GaussianActivation.Oscillator.Quadrature.domain
#print axioms GaussianActivation.Oscillator.Quadrature.domain
#check GaussianActivation.Oscillator.Quadrature.action
#print axioms GaussianActivation.Oscillator.Quadrature.action
#check GaussianActivation.Oscillator.Quadrature.acts
#print axioms GaussianActivation.Oscillator.Quadrature.acts
#check GaussianActivation.Oscillator.Quadrature.dense_domain
#print axioms GaussianActivation.Oscillator.Quadrature.dense_domain
#check GaussianActivation.Oscillator.Quadrature.weak_bound
#print axioms GaussianActivation.Oscillator.Quadrature.weak_bound
#check GaussianActivation.Oscillator.Quadrature.bounded_steps
#print axioms GaussianActivation.Oscillator.Quadrature.bounded_steps
#check GaussianActivation.Oscillator.Quadrature.commutation
#print axioms GaussianActivation.Oscillator.Quadrature.commutation
#check GaussianActivation.Oscillator.Quadrature.linear_exp
#print axioms GaussianActivation.Oscillator.Quadrature.linear_exp
#check GaussianActivation.Oscillator.Quadrature.Field.displace
#print axioms GaussianActivation.Oscillator.Quadrature.Field.displace
#check GaussianActivation.Oscillator.Quadrature.strong_ccr
#print axioms GaussianActivation.Oscillator.Quadrature.strong_ccr

-- GaussianActivationFull.JointDomain
#check GaussianActivation.Oscillator.Quadrature.Field.direction_zero
#print axioms GaussianActivation.Oscillator.Quadrature.Field.direction_zero
#check GaussianActivation.Oscillator.Quadrature.Field.scale_direction
#print axioms GaussianActivation.Oscillator.Quadrature.Field.scale_direction
#check GaussianActivation.Oscillator.Quadrature.varying
#print axioms GaussianActivation.Oscillator.Quadrature.varying
#check GaussianActivation.Oscillator.Quadrature.direction_group
#print axioms GaussianActivation.Oscillator.Quadrature.direction_group
#check GaussianActivation.Oscillator.Quadrature.Field.add_direction
#print axioms GaussianActivation.Oscillator.Quadrature.Field.add_direction
#check GaussianActivation.Oscillator.Quadrature.directions
#print axioms GaussianActivation.Oscillator.Quadrature.directions
#check GaussianActivation.Oscillator.Quadrature.directions_full
#print axioms GaussianActivation.Oscillator.Quadrature.directions_full
#check GaussianActivation.Oscillator.Quadrature.full_action
#print axioms GaussianActivation.Oscillator.Quadrature.full_action
#check GaussianActivation.Oscillator.Quadrature.joint_moments
#print axioms GaussianActivation.Oscillator.Quadrature.joint_moments
#check GaussianActivation.Oscillator.Quadrature.field_variance
#print axioms GaussianActivation.Oscillator.Quadrature.field_variance
#check GaussianActivation.Oscillator.Quadrature.variance_order
#print axioms GaussianActivation.Oscillator.Quadrature.variance_order
#check GaussianActivation.Oscillator.Quadrature.physical_uncertainty
#print axioms GaussianActivation.Oscillator.Quadrature.physical_uncertainty

-- GaussianActivationFull.PhysicalMoments
#check GaussianActivation.Oscillator.Quadrature.step_square
#print axioms GaussianActivation.Oscillator.Quadrature.step_square
#check GaussianActivation.Oscillator.Quadrature.sum_square
#print axioms GaussianActivation.Oscillator.Quadrature.sum_square
#check GaussianActivation.Oscillator.Quadrature.directions_of_mean
#print axioms GaussianActivation.Oscillator.Quadrature.directions_of_mean
#check GaussianActivation.Oscillator.Quadrature.moments_of_mean
#print axioms GaussianActivation.Oscillator.Quadrature.moments_of_mean
#check GaussianActivation.Oscillator.Quadrature.mean_of_moments
#print axioms GaussianActivation.Oscillator.Quadrature.mean_of_moments
#check GaussianActivation.Oscillator.Quadrature.finite_energy_iff
#print axioms GaussianActivation.Oscillator.Quadrature.finite_energy_iff
#check GaussianActivation.Oscillator.Quadrature.finite_output
#print axioms GaussianActivation.Oscillator.Quadrature.finite_output
#check GaussianActivation.Oscillator.Quadrature.GaussianLaw
#print axioms GaussianActivation.Oscillator.Quadrature.GaussianLaw
#check GaussianActivation.Oscillator.Quadrature.physical_test
#print axioms GaussianActivation.Oscillator.Quadrature.physical_test
#check GaussianActivation.Oscillator.Quadrature.gaussian_iff
#print axioms GaussianActivation.Oscillator.Quadrature.gaussian_iff
#check GaussianActivation.Oscillator.Quadrature.realization
#print axioms GaussianActivation.Oscillator.Quadrature.realization
#check GaussianActivation.Oscillator.Quadrature.action_on_gaussians
#print axioms GaussianActivation.Oscillator.Quadrature.action_on_gaussians

-- GaussianActivationFull.GaussianAction
#check GaussianActivation.Oscillator.Quadrature.attenuation
#print axioms GaussianActivation.Oscillator.Quadrature.attenuation
#check GaussianActivation.Oscillator.Quadrature.summable_attenuation
#print axioms GaussianActivation.Oscillator.Quadrature.summable_attenuation
#check GaussianActivation.Oscillator.Quadrature.damping
#print axioms GaussianActivation.Oscillator.Quadrature.damping
#check GaussianActivation.Oscillator.Quadrature.bounded_tomography
#print axioms GaussianActivation.Oscillator.Quadrature.bounded_tomography
#check GaussianActivation.Oscillator.Quadrature.coherentState
#print axioms GaussianActivation.Oscillator.Quadrature.coherentState
#check GaussianActivation.Oscillator.Quadrature.coherent_gaussian
#print axioms GaussianActivation.Oscillator.Quadrature.coherent_gaussian
#check GaussianActivation.Oscillator.Quadrature.GaussianAction
#print axioms GaussianActivation.Oscillator.Quadrature.GaussianAction
#check GaussianActivation.Oscillator.Quadrature.action_iff
#print axioms GaussianActivation.Oscillator.Quadrature.action_iff
#check GaussianActivation.Oscillator.Quadrature.Describes
#print axioms GaussianActivation.Oscillator.Quadrature.Describes
#check GaussianActivation.Oscillator.Quadrature.equivalent
#print axioms GaussianActivation.Oscillator.Quadrature.equivalent
#check GaussianActivation.Oscillator.Quadrature.physical_channel
#print axioms GaussianActivation.Oscillator.Quadrature.physical_channel
#check GaussianActivation.Oscillator.Quadrature.operator_criterion
#print axioms GaussianActivation.Oscillator.Quadrature.operator_criterion

-- GaussianActivationFull.ClassicalRegister
#check GaussianActivation.Oscillator.RegisterOp.record
#print axioms GaussianActivation.Oscillator.RegisterOp.record
#check GaussianActivation.Oscillator.RegisterOp.diagonal
#print axioms GaussianActivation.Oscillator.RegisterOp.diagonal
#check GaussianActivation.Oscillator.RegisterOp.diagonal_apply
#print axioms GaussianActivation.Oscillator.RegisterOp.diagonal_apply
#check GaussianActivation.Oscillator.RegisterOp.diagonal_contractive
#print axioms GaussianActivation.Oscillator.RegisterOp.diagonal_contractive
#check GaussianActivation.Oscillator.RegisterOp.embed_adjoint
#print axioms GaussianActivation.Oscillator.RegisterOp.embed_adjoint
#check GaussianActivation.Oscillator.RegisterOp.embed_norm
#print axioms GaussianActivation.Oscillator.RegisterOp.embed_norm
#check GaussianActivation.Oscillator.RegisterOp.record_eval
#print axioms GaussianActivation.Oscillator.RegisterOp.record_eval
#check GaussianActivation.Oscillator.RegisterOp.record_diag
#print axioms GaussianActivation.Oscillator.RegisterOp.record_diag
#check GaussianActivation.Oscillator.RegisterOp.norm_attained
#print axioms GaussianActivation.Oscillator.RegisterOp.norm_attained
#check GaussianActivation.Oscillator.RegisterOp.record_norm
#print axioms GaussianActivation.Oscillator.RegisterOp.record_norm
#check GaussianActivation.Oscillator.RegisterOp.record_sub
#print axioms GaussianActivation.Oscillator.RegisterOp.record_sub
#check GaussianActivation.Oscillator.RegisterOp.tr_record
#print axioms GaussianActivation.Oscillator.RegisterOp.tr_record
#check GaussianActivation.Oscillator.RegisterOp.reduce_record
#print axioms GaussianActivation.Oscillator.RegisterOp.reduce_record
#check GaussianActivation.Oscillator.RegisterOp.record_pair
#print axioms GaussianActivation.Oscillator.RegisterOp.record_pair
#check GaussianActivation.Oscillator.RegisterOp.record_positive
#print axioms GaussianActivation.Oscillator.RegisterOp.record_positive
#check GaussianActivation.Oscillator.RegisterOp.send
#print axioms GaussianActivation.Oscillator.RegisterOp.send
#check GaussianActivation.Oscillator.RegisterOp.independent
#print axioms GaussianActivation.Oscillator.RegisterOp.independent
#check GaussianActivation.Oscillator.RegisterOp.normalized
#print axioms GaussianActivation.Oscillator.RegisterOp.normalized
#check GaussianActivation.Oscillator.RegisterOp.environment_marginal
#print axioms GaussianActivation.Oscillator.RegisterOp.environment_marginal
#check GaussianActivation.Oscillator.RegisterOp.operator_distance
#print axioms GaussianActivation.Oscillator.RegisterOp.operator_distance

-- GaussianActivationFull.PrivateMeasurement
#check GaussianActivation.Oscillator.RegisterOp.message_marginal
#print axioms GaussianActivation.Oscillator.RegisterOp.message_marginal
#check GaussianActivation.Oscillator.RegisterOp.product_marginals
#print axioms GaussianActivation.Oscillator.RegisterOp.product_marginals
#check GaussianActivation.Oscillator.RegisterOp.secret_operator
#print axioms GaussianActivation.Oscillator.RegisterOp.secret_operator
#check GaussianActivation.Oscillator.RegisterOp.key_operator
#print axioms GaussianActivation.Oscillator.RegisterOp.key_operator
#check GaussianActivation.Oscillator.RegisterOp.integral_operator
#print axioms GaussianActivation.Oscillator.RegisterOp.integral_operator
#check GaussianActivation.Oscillator.RegisterOp.tests
#print axioms GaussianActivation.Oscillator.RegisterOp.tests
#check GaussianActivation.Oscillator.RegisterOp.readout_povm
#print axioms GaussianActivation.Oscillator.RegisterOp.readout_povm
#check GaussianActivation.Oscillator.RegisterOp.secure
#print axioms GaussianActivation.Oscillator.RegisterOp.secure
#check GaussianActivation.Oscillator.RegisterOp.private_secure
#print axioms GaussianActivation.Oscillator.RegisterOp.private_secure

-- GaussianActivationFull.BellOperator
#check GaussianActivation.Oscillator.Bell.bell
#print axioms GaussianActivation.Oscillator.Bell.bell
#check GaussianActivation.Oscillator.Bell.extend
#print axioms GaussianActivation.Oscillator.Bell.extend
#check GaussianActivation.Oscillator.Bell.block_bell
#print axioms GaussianActivation.Oscillator.Bell.block_bell
#check GaussianActivation.Oscillator.Bell.extend_bell
#print axioms GaussianActivation.Oscillator.Bell.extend_bell
#check GaussianActivation.Oscillator.Bell.bell_trace
#print axioms GaussianActivation.Oscillator.Bell.bell_trace
#check GaussianActivation.Oscillator.Bell.overlap
#print axioms GaussianActivation.Oscillator.Bell.overlap
#check GaussianActivation.Oscillator.Bell.bell_positive
#print axioms GaussianActivation.Oscillator.Bell.bell_positive
#check GaussianActivation.Oscillator.Bell.marginal
#print axioms GaussianActivation.Oscillator.Bell.marginal
#check GaussianActivation.Oscillator.Bell.projector
#print axioms GaussianActivation.Oscillator.Bell.projector
#check GaussianActivation.Oscillator.Bell.through
#print axioms GaussianActivation.Oscillator.Bell.through
#check GaussianActivation.Oscillator.Bell.positive
#print axioms GaussianActivation.Oscillator.Bell.positive
#check GaussianActivation.Oscillator.Bell.trace
#print axioms GaussianActivation.Oscillator.Bell.trace
#check GaussianActivation.Oscillator.Bell.output_state
#print axioms GaussianActivation.Oscillator.Bell.output_state
#check GaussianActivation.Oscillator.Bell.transmission
#print axioms GaussianActivation.Oscillator.Bell.transmission

-- GaussianActivationFull.ZooObstruction
#check GaussianActivation.GaussianInputs.Ordered.sign
#print axioms GaussianActivation.GaussianInputs.Ordered.sign
#check GaussianActivation.GaussianInputs.Ordered.physical
#print axioms GaussianActivation.GaussianInputs.Ordered.physical
#check GaussianActivation.GaussianInputs.operator_product
#print axioms GaussianActivation.GaussianInputs.operator_product
#check GaussianActivation.GaussianInputs.AllPowers
#print axioms GaussianActivation.GaussianInputs.AllPowers
#check GaussianActivation.GaussianInputs.alongside
#print axioms GaussianActivation.GaussianInputs.alongside
#check GaussianActivation.GaussianInputs.optical_acts
#print axioms GaussianActivation.GaussianInputs.optical_acts
#check GaussianActivation.GaussianInputs.helper_acts
#print axioms GaussianActivation.GaussianInputs.helper_acts
#check GaussianActivation.GaussianInputs.ssy_acts
#print axioms GaussianActivation.GaussianInputs.ssy_acts
#check GaussianActivation.GaussianInputs.phase_obstruction
#print axioms GaussianActivation.GaussianInputs.phase_obstruction
#check GaussianActivation.GaussianInputs.zoo
#print axioms GaussianActivation.GaussianInputs.zoo

-- GaussianActivationFull.BipartiteLaw
#check GaussianActivation.Oscillator.bipartite_gaussian
#print axioms GaussianActivation.Oscillator.bipartite_gaussian
#check GaussianActivation.Oscillator.covariance_ppt
#print axioms GaussianActivation.Oscillator.covariance_ppt
#check GaussianActivation.Oscillator.KeyModel.instrument_bound
#print axioms GaussianActivation.Oscillator.KeyModel.instrument_bound

-- GaussianActivationFull.OutcomeUniqueness
#check GaussianActivation.Oscillator.common_exception
#print axioms GaussianActivation.Oscillator.common_exception
#check GaussianActivation.Oscillator.Outcomes.common
#print axioms GaussianActivation.Oscillator.Outcomes.common
#check GaussianActivation.Oscillator.receiver_commutes
#print axioms GaussianActivation.Oscillator.receiver_commutes
#check GaussianActivation.Oscillator.receiver_effect
#print axioms GaussianActivation.Oscillator.receiver_effect
#check GaussianActivation.Oscillator.Outcomes.receiver_ae
#print axioms GaussianActivation.Oscillator.Outcomes.receiver_ae
#check GaussianActivation.Oscillator.Outcomes.eve_ae
#print axioms GaussianActivation.Oscillator.Outcomes.eve_ae
#check GaussianActivation.Oscillator.Outcomes.unique_statistics
#print axioms GaussianActivation.Oscillator.Outcomes.unique_statistics

-- GaussianActivationFull.EveryPurification
#check GaussianActivation.Oscillator.KeyModel.marginal_id
#print axioms GaussianActivation.Oscillator.KeyModel.marginal_id
#check GaussianActivation.Oscillator.KeyModel.every_purification
#print axioms GaussianActivation.Oscillator.KeyModel.every_purification

-- GaussianActivationFull.LossExamples
#check GaussianActivation.Loss.tensor_device
#print axioms GaussianActivation.Loss.tensor_device
#check GaussianActivation.Loss.HalfLoss
#print axioms GaussianActivation.Loss.HalfLoss
#check GaussianActivation.Loss.VerifiedExample.physical
#print axioms GaussianActivation.Loss.VerifiedExample.physical
#check GaussianActivation.Loss.half_loss_operators
#print axioms GaussianActivation.Loss.half_loss_operators

-- GaussianActivationFull.PPTBoundary
#check GaussianActivation.Sensitivity.perturbGain
#print axioms GaussianActivation.Sensitivity.perturbGain
#check GaussianActivation.Sensitivity.nearby
#print axioms GaussianActivation.Sensitivity.nearby
#check GaussianActivation.Sensitivity.nearby_zero
#print axioms GaussianActivation.Sensitivity.nearby_zero
#check GaussianActivation.Sensitivity.nearby_skew
#print axioms GaussianActivation.Sensitivity.nearby_skew
#check GaussianActivation.Sensitivity.nearby_cp
#print axioms GaussianActivation.Sensitivity.nearby_cp
#check GaussianActivation.Sensitivity.firstTest
#print axioms GaussianActivation.Sensitivity.firstTest
#check GaussianActivation.Sensitivity.secondTest
#print axioms GaussianActivation.Sensitivity.secondTest
#check GaussianActivation.Sensitivity.skew_test_pair
#print axioms GaussianActivation.Sensitivity.skew_test_pair
#check GaussianActivation.Sensitivity.tight_ppt
#print axioms GaussianActivation.Sensitivity.tight_ppt
#check GaussianActivation.Sensitivity.nearby_not_ppt
#print axioms GaussianActivation.Sensitivity.nearby_not_ppt
#check GaussianActivation.Sensitivity.helper_ppt_boundary
#print axioms GaussianActivation.Sensitivity.helper_ppt_boundary
