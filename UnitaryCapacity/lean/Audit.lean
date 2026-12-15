import UnitaryCapacity

-- Check the type and transitive axioms of every named public result
-- and of each accompanying definition. No proof search runs here.


-- Additivity
#check UnitaryCapacity.Additivity.heterogeneous
#print axioms UnitaryCapacity.Additivity.heterogeneous
#check UnitaryCapacity.Additivity.power
#print axioms UnitaryCapacity.Additivity.power
#check UnitaryCapacity.Additivity.tensor_powers
#print axioms UnitaryCapacity.Additivity.tensor_powers

-- Amplitude
#check UnitaryCapacity.Amplitude.Bit
#print axioms UnitaryCapacity.Amplitude.Bit
#check UnitaryCapacity.Amplitude.Sq
#print axioms UnitaryCapacity.Amplitude.Sq
#check UnitaryCapacity.Amplitude.block
#print axioms UnitaryCapacity.Amplitude.block
#check UnitaryCapacity.Amplitude.K
#print axioms UnitaryCapacity.Amplitude.K
#check UnitaryCapacity.Amplitude.state
#print axioms UnitaryCapacity.Amplitude.state
#check UnitaryCapacity.Amplitude.H
#print axioms UnitaryCapacity.Amplitude.H
#check UnitaryCapacity.Amplitude.Z
#print axioms UnitaryCapacity.Amplitude.Z
#check UnitaryCapacity.Amplitude.norm_sq
#print axioms UnitaryCapacity.Amplitude.norm_sq
#check UnitaryCapacity.Amplitude.receiver
#print axioms UnitaryCapacity.Amplitude.receiver
#check UnitaryCapacity.Amplitude.complement
#print axioms UnitaryCapacity.Amplitude.complement
#check UnitaryCapacity.Amplitude.tp
#print axioms UnitaryCapacity.Amplitude.tp
#check UnitaryCapacity.Amplitude.normalized
#print axioms UnitaryCapacity.Amplitude.normalized
#check UnitaryCapacity.Amplitude.valid
#print axioms UnitaryCapacity.Amplitude.valid
#check UnitaryCapacity.Amplitude.faithful
#print axioms UnitaryCapacity.Amplitude.faithful
#check UnitaryCapacity.Amplitude.acts
#print axioms UnitaryCapacity.Amplitude.acts
#check UnitaryCapacity.Amplitude.other
#print axioms UnitaryCapacity.Amplitude.other
#check UnitaryCapacity.Amplitude.binary
#print axioms UnitaryCapacity.Amplitude.binary
#check UnitaryCapacity.Amplitude.value
#print axioms UnitaryCapacity.Amplitude.value
#check UnitaryCapacity.Amplitude.sign_adj
#print axioms UnitaryCapacity.Amplitude.sign_adj
#check UnitaryCapacity.Amplitude.sign_unit
#print axioms UnitaryCapacity.Amplitude.sign_unit
#check UnitaryCapacity.Amplitude.sign_action
#print axioms UnitaryCapacity.Amplitude.sign_action
#check UnitaryCapacity.Amplitude.phase
#print axioms UnitaryCapacity.Amplitude.phase
#check UnitaryCapacity.Amplitude.diagonal
#print axioms UnitaryCapacity.Amplitude.diagonal
#check UnitaryCapacity.Amplitude.half
#print axioms UnitaryCapacity.Amplitude.half

-- Arrays
#check UnitaryCapacity.Arrays.signs
#print axioms UnitaryCapacity.Arrays.signs
#check UnitaryCapacity.Arrays.bilinear
#print axioms UnitaryCapacity.Arrays.bilinear
#check UnitaryCapacity.Arrays.bilinear_mean
#print axioms UnitaryCapacity.Arrays.bilinear_mean
#check UnitaryCapacity.Arrays.mean_hs
#print axioms UnitaryCapacity.Arrays.mean_hs
#check UnitaryCapacity.Arrays.bundle
#print axioms UnitaryCapacity.Arrays.bundle
#check UnitaryCapacity.Arrays.gram
#print axioms UnitaryCapacity.Arrays.gram
#check UnitaryCapacity.Arrays.gram_entry
#print axioms UnitaryCapacity.Arrays.gram_entry
#check UnitaryCapacity.Arrays.gram_psd
#print axioms UnitaryCapacity.Arrays.gram_psd
#check UnitaryCapacity.Arrays.gram_trace
#print axioms UnitaryCapacity.Arrays.gram_trace
#check UnitaryCapacity.Arrays.bundle_gram
#print axioms UnitaryCapacity.Arrays.bundle_gram
#check UnitaryCapacity.Arrays.bundle_mean
#print axioms UnitaryCapacity.Arrays.bundle_mean
#check UnitaryCapacity.Arrays.entry_var
#print axioms UnitaryCapacity.Arrays.entry_var
#check UnitaryCapacity.Arrays.variance
#print axioms UnitaryCapacity.Arrays.variance

-- BallConverse
#check UnitaryCapacity.BallConverse.exponential
#print axioms UnitaryCapacity.BallConverse.exponential

-- BellRotation
#check UnitaryCapacity.BellRotation.receiver
#print axioms UnitaryCapacity.BellRotation.receiver
#check UnitaryCapacity.BellRotation.transfer
#print axioms UnitaryCapacity.BellRotation.transfer

-- BellTest
#check UnitaryCapacity.BellTest.lower
#print axioms UnitaryCapacity.BellTest.lower
#check UnitaryCapacity.BellTest.necessary
#print axioms UnitaryCapacity.BellTest.necessary

-- Bias
#check UnitaryCapacity.Bias.response_eq
#print axioms UnitaryCapacity.Bias.response_eq
#check UnitaryCapacity.Bias.within
#print axioms UnitaryCapacity.Bias.within
#check UnitaryCapacity.Bias.response_pd
#print axioms UnitaryCapacity.Bias.response_pd
#check UnitaryCapacity.Bias.biased
#print axioms UnitaryCapacity.Bias.biased
#check UnitaryCapacity.Bias.biased_pd
#print axioms UnitaryCapacity.Bias.biased_pd
#check UnitaryCapacity.Bias.compare
#print axioms UnitaryCapacity.Bias.compare
#check UnitaryCapacity.Bias.flip_bias
#print axioms UnitaryCapacity.Bias.flip_bias
#check UnitaryCapacity.Bias.sign_linear
#print axioms UnitaryCapacity.Bias.sign_linear
#check UnitaryCapacity.Bias.difference
#print axioms UnitaryCapacity.Bias.difference
#check UnitaryCapacity.Bias.deriv
#print axioms UnitaryCapacity.Bias.deriv

-- Biased
#check UnitaryCapacity.Biased.weights
#print axioms UnitaryCapacity.Biased.weights
#check UnitaryCapacity.Biased.separate
#print axioms UnitaryCapacity.Biased.separate

-- Binary
#check UnitaryCapacity.kron_mono
#print axioms UnitaryCapacity.kron_mono
#check UnitaryCapacity.Binary.z
#print axioms UnitaryCapacity.Binary.z
#check UnitaryCapacity.Binary.v
#print axioms UnitaryCapacity.Binary.v
#check UnitaryCapacity.Binary.a
#print axioms UnitaryCapacity.Binary.a
#check UnitaryCapacity.Binary.b
#print axioms UnitaryCapacity.Binary.b
#check UnitaryCapacity.Binary.d
#print axioms UnitaryCapacity.Binary.d
#check UnitaryCapacity.Binary.e
#print axioms UnitaryCapacity.Binary.e
#check UnitaryCapacity.Binary.k
#print axioms UnitaryCapacity.Binary.k
#check UnitaryCapacity.Binary.q
#print axioms UnitaryCapacity.Binary.q
#check UnitaryCapacity.Binary.u
#print axioms UnitaryCapacity.Binary.u
#check UnitaryCapacity.Binary.c
#print axioms UnitaryCapacity.Binary.c
#check UnitaryCapacity.Binary.w
#print axioms UnitaryCapacity.Binary.w
#check UnitaryCapacity.Binary.L
#print axioms UnitaryCapacity.Binary.L
#check UnitaryCapacity.Binary.M
#print axioms UnitaryCapacity.Binary.M
#check UnitaryCapacity.Binary.F
#print axioms UnitaryCapacity.Binary.F
#check UnitaryCapacity.Binary.gram_margin
#print axioms UnitaryCapacity.Binary.gram_margin
#check UnitaryCapacity.Binary.shift_margin
#print axioms UnitaryCapacity.Binary.shift_margin
#check UnitaryCapacity.Binary.bias_margin
#print axioms UnitaryCapacity.Binary.bias_margin
#check UnitaryCapacity.Binary.fourth_margin
#print axioms UnitaryCapacity.Binary.fourth_margin
#check UnitaryCapacity.Binary.block_margin
#print axioms UnitaryCapacity.Binary.block_margin
#check UnitaryCapacity.Binary.k_pos
#print axioms UnitaryCapacity.Binary.k_pos
#check UnitaryCapacity.Binary.c_pos
#print axioms UnitaryCapacity.Binary.c_pos
#check UnitaryCapacity.Binary.v_pos
#print axioms UnitaryCapacity.Binary.v_pos
#check UnitaryCapacity.Binary.v_lt
#print axioms UnitaryCapacity.Binary.v_lt
#check UnitaryCapacity.Binary.u_pos
#print axioms UnitaryCapacity.Binary.u_pos
#check UnitaryCapacity.Binary.u_lt
#print axioms UnitaryCapacity.Binary.u_lt
#check UnitaryCapacity.Binary.rem
#print axioms UnitaryCapacity.Binary.rem
#check UnitaryCapacity.Binary.rem_id
#print axioms UnitaryCapacity.Binary.rem_id
#check UnitaryCapacity.Binary.rem_bound
#print axioms UnitaryCapacity.Binary.rem_bound
#check UnitaryCapacity.Binary.rem_polarized
#print axioms UnitaryCapacity.Binary.rem_polarized
#check UnitaryCapacity.Binary.sign
#print axioms UnitaryCapacity.Binary.sign
#check UnitaryCapacity.Binary.sign_sq
#print axioms UnitaryCapacity.Binary.sign_sq
#check UnitaryCapacity.Binary.time
#print axioms UnitaryCapacity.Binary.time
#check UnitaryCapacity.Binary.A
#print axioms UnitaryCapacity.Binary.A
#check UnitaryCapacity.Binary.B
#print axioms UnitaryCapacity.Binary.B
#check UnitaryCapacity.Binary.D
#print axioms UnitaryCapacity.Binary.D
#check UnitaryCapacity.Binary.W
#print axioms UnitaryCapacity.Binary.W
#check UnitaryCapacity.Binary.gap_pos
#print axioms UnitaryCapacity.Binary.gap_pos
#check UnitaryCapacity.Binary.time_start
#print axioms UnitaryCapacity.Binary.time_start
#check UnitaryCapacity.Binary.time_end
#print axioms UnitaryCapacity.Binary.time_end
#check UnitaryCapacity.Binary.time_mem
#print axioms UnitaryCapacity.Binary.time_mem
#check UnitaryCapacity.Binary.pair
#print axioms UnitaryCapacity.Binary.pair
#check UnitaryCapacity.Binary.law
#print axioms UnitaryCapacity.Binary.law
#check UnitaryCapacity.Binary.law_start
#print axioms UnitaryCapacity.Binary.law_start
#check UnitaryCapacity.Binary.law_end
#print axioms UnitaryCapacity.Binary.law_end
#check UnitaryCapacity.Binary.effect_pos
#print axioms UnitaryCapacity.Binary.effect_pos
#check UnitaryCapacity.Binary.law_nonneg
#print axioms UnitaryCapacity.Binary.law_nonneg
#check UnitaryCapacity.Binary.psd_weight
#print axioms UnitaryCapacity.Binary.psd_weight
#check UnitaryCapacity.Binary.psd_start
#print axioms UnitaryCapacity.Binary.psd_start
#check UnitaryCapacity.Binary.psd_end
#print axioms UnitaryCapacity.Binary.psd_end
#check UnitaryCapacity.Binary.psd_prod
#print axioms UnitaryCapacity.Binary.psd_prod
#check UnitaryCapacity.Binary.psd_total
#print axioms UnitaryCapacity.Binary.psd_total
#check UnitaryCapacity.Binary.weight
#print axioms UnitaryCapacity.Binary.weight
#check UnitaryCapacity.Binary.bias_bounds
#print axioms UnitaryCapacity.Binary.bias_bounds
#check UnitaryCapacity.Binary.weight_pos
#print axioms UnitaryCapacity.Binary.weight_pos
#check UnitaryCapacity.Binary.weight_ratio
#print axioms UnitaryCapacity.Binary.weight_ratio
#check UnitaryCapacity.Binary.weight_deriv
#print axioms UnitaryCapacity.Binary.weight_deriv
#check UnitaryCapacity.Binary.av
#print axioms UnitaryCapacity.Binary.av
#check UnitaryCapacity.Binary.dif
#print axioms UnitaryCapacity.Binary.dif
#check UnitaryCapacity.Binary.response
#print axioms UnitaryCapacity.Binary.response
#check UnitaryCapacity.Binary.residual
#print axioms UnitaryCapacity.Binary.residual
#check UnitaryCapacity.Binary.response_deriv
#print axioms UnitaryCapacity.Binary.response_deriv
#check UnitaryCapacity.Binary.raw
#print axioms UnitaryCapacity.Binary.raw
#check UnitaryCapacity.Binary.tilt
#print axioms UnitaryCapacity.Binary.tilt
#check UnitaryCapacity.Binary.speed
#print axioms UnitaryCapacity.Binary.speed
#check UnitaryCapacity.Binary.speed_pos
#print axioms UnitaryCapacity.Binary.speed_pos
#check UnitaryCapacity.Binary.psd_tilt
#print axioms UnitaryCapacity.Binary.psd_tilt
#check UnitaryCapacity.Binary.pair_sum
#print axioms UnitaryCapacity.Binary.pair_sum
#check UnitaryCapacity.Binary.pair_deriv
#print axioms UnitaryCapacity.Binary.pair_deriv
#check UnitaryCapacity.Binary.residual_two
#print axioms UnitaryCapacity.Binary.residual_two
#check UnitaryCapacity.Binary.residual_pair
#print axioms UnitaryCapacity.Binary.residual_pair
#check UnitaryCapacity.Binary.step
#print axioms UnitaryCapacity.Binary.step
#check UnitaryCapacity.Binary.lower
#print axioms UnitaryCapacity.Binary.lower
#check UnitaryCapacity.Binary.step_estimate
#print axioms UnitaryCapacity.Binary.step_estimate
#check UnitaryCapacity.Binary.step_mono
#print axioms UnitaryCapacity.Binary.step_mono
#check UnitaryCapacity.Binary.smooth
#print axioms UnitaryCapacity.Binary.smooth
#check UnitaryCapacity.Binary.test
#print axioms UnitaryCapacity.Binary.test
#check UnitaryCapacity.Binary.cost
#print axioms UnitaryCapacity.Binary.cost
#check UnitaryCapacity.Binary.smooth_sum
#print axioms UnitaryCapacity.Binary.smooth_sum
#check UnitaryCapacity.Binary.weighted_pos
#print axioms UnitaryCapacity.Binary.weighted_pos
#check UnitaryCapacity.Binary.smooth_pos
#print axioms UnitaryCapacity.Binary.smooth_pos
#check UnitaryCapacity.Binary.test_norm
#print axioms UnitaryCapacity.Binary.test_norm
#check UnitaryCapacity.Binary.replace
#print axioms UnitaryCapacity.Binary.replace
#check UnitaryCapacity.Binary.replace_sum
#print axioms UnitaryCapacity.Binary.replace_sum
#check UnitaryCapacity.Binary.replace_pair
#print axioms UnitaryCapacity.Binary.replace_pair
#check UnitaryCapacity.Binary.rest
#print axioms UnitaryCapacity.Binary.rest
#check UnitaryCapacity.Binary.offset
#print axioms UnitaryCapacity.Binary.offset
#check UnitaryCapacity.Binary.bias
#print axioms UnitaryCapacity.Binary.bias
#check UnitaryCapacity.Binary.offset_bounds
#print axioms UnitaryCapacity.Binary.offset_bounds
#check UnitaryCapacity.Binary.test_update
#print axioms UnitaryCapacity.Binary.test_update
#check UnitaryCapacity.Binary.context
#print axioms UnitaryCapacity.Binary.context
#check UnitaryCapacity.Binary.context_good
#print axioms UnitaryCapacity.Binary.context_good
#check UnitaryCapacity.Binary.cost_step
#print axioms UnitaryCapacity.Binary.cost_step
#check UnitaryCapacity.Binary.cost_mono_one
#print axioms UnitaryCapacity.Binary.cost_mono_one
#check UnitaryCapacity.Binary.cost_mono
#print axioms UnitaryCapacity.Binary.cost_mono
#check UnitaryCapacity.Binary.terminal_prod
#print axioms UnitaryCapacity.Binary.terminal_prod
#check UnitaryCapacity.Binary.terminal_cost
#print axioms UnitaryCapacity.Binary.terminal_cost
#check UnitaryCapacity.Binary.comparison
#print axioms UnitaryCapacity.Binary.comparison

-- BinaryArray
#check UnitaryCapacity.BinaryArray.Bits
#print axioms UnitaryCapacity.BinaryArray.Bits
#check UnitaryCapacity.BinaryArray.Index
#print axioms UnitaryCapacity.BinaryArray.Index
#check UnitaryCapacity.BinaryArray.Row
#print axioms UnitaryCapacity.BinaryArray.Row
#check UnitaryCapacity.BinaryArray.Cross
#print axioms UnitaryCapacity.BinaryArray.Cross
#check UnitaryCapacity.BinaryArray.value
#print axioms UnitaryCapacity.BinaryArray.value
#check UnitaryCapacity.BinaryArray.factor
#print axioms UnitaryCapacity.BinaryArray.factor
#check UnitaryCapacity.BinaryArray.bounds
#print axioms UnitaryCapacity.BinaryArray.bounds
#check UnitaryCapacity.BinaryArray.interval
#print axioms UnitaryCapacity.BinaryArray.interval
#check UnitaryCapacity.BinaryArray.factor_good
#print axioms UnitaryCapacity.BinaryArray.factor_good
#check UnitaryCapacity.BinaryArray.value_step
#print axioms UnitaryCapacity.BinaryArray.value_step
#check UnitaryCapacity.BinaryArray.local_order
#print axioms UnitaryCapacity.BinaryArray.local_order
#check UnitaryCapacity.BinaryArray.compare
#print axioms UnitaryCapacity.BinaryArray.compare

-- BinaryPadding
#check UnitaryCapacity.BinaryPadding.supply
#print axioms UnitaryCapacity.BinaryPadding.supply

-- BinarySite
#check UnitaryCapacity.BinarySite.supply
#print axioms UnitaryCapacity.BinarySite.supply

-- BinaryStep
#check UnitaryCapacity.BinaryStep.law
#print axioms UnitaryCapacity.BinaryStep.law
#check UnitaryCapacity.BinaryStep.kernel
#print axioms UnitaryCapacity.BinaryStep.kernel
#check UnitaryCapacity.BinaryStep.initial
#print axioms UnitaryCapacity.BinaryStep.initial
#check UnitaryCapacity.BinaryStep.final
#print axioms UnitaryCapacity.BinaryStep.final
#check UnitaryCapacity.BinaryStep.pair_first
#print axioms UnitaryCapacity.BinaryStep.pair_first
#check UnitaryCapacity.BinaryStep.cross
#print axioms UnitaryCapacity.BinaryStep.cross
#check UnitaryCapacity.BinaryStep.contract
#print axioms UnitaryCapacity.BinaryStep.contract
#check UnitaryCapacity.BinaryStep.permute
#print axioms UnitaryCapacity.BinaryStep.permute
#check UnitaryCapacity.BinaryStep.convert_cost
#print axioms UnitaryCapacity.BinaryStep.convert_cost
#check UnitaryCapacity.BinaryStep.transition
#print axioms UnitaryCapacity.BinaryStep.transition

-- Bins
#check UnitaryCapacity.Bins.split_sq
#print axioms UnitaryCapacity.Bins.split_sq
#check UnitaryCapacity.Bins.split_output
#print axioms UnitaryCapacity.Bins.split_output
#check UnitaryCapacity.Bins.fiber_sum
#print axioms UnitaryCapacity.Bins.fiber_sum
#check UnitaryCapacity.Bins.kept
#print axioms UnitaryCapacity.Bins.kept
#check UnitaryCapacity.Bins.pure
#print axioms UnitaryCapacity.Bins.pure
#check UnitaryCapacity.Bins.hs_trace
#print axioms UnitaryCapacity.Bins.hs_trace
#check UnitaryCapacity.Bins.scaled
#print axioms UnitaryCapacity.Bins.scaled
#check UnitaryCapacity.Bins.code
#print axioms UnitaryCapacity.Bins.code

-- Bloch
#check UnitaryCapacity.Bloch.identity
#print axioms UnitaryCapacity.Bloch.identity
#check UnitaryCapacity.Bloch.commute
#print axioms UnitaryCapacity.Bloch.commute
#check UnitaryCapacity.Bloch.conjugate
#print axioms UnitaryCapacity.Bloch.conjugate
#check UnitaryCapacity.Bloch.involution
#print axioms UnitaryCapacity.Bloch.involution
#check UnitaryCapacity.Bloch.anti
#print axioms UnitaryCapacity.Bloch.anti
#check UnitaryCapacity.Bloch.sumP
#print axioms UnitaryCapacity.Bloch.sumP
#check UnitaryCapacity.Bloch.symmetric
#print axioms UnitaryCapacity.Bloch.symmetric
#check UnitaryCapacity.Bloch.square
#print axioms UnitaryCapacity.Bloch.square
#check UnitaryCapacity.Bloch.coordinates
#print axioms UnitaryCapacity.Bloch.coordinates
#check UnitaryCapacity.Bloch.coord
#print axioms UnitaryCapacity.Bloch.coord
#check UnitaryCapacity.Bloch.shifted
#print axioms UnitaryCapacity.Bloch.shifted
#check UnitaryCapacity.Bloch.semidefinite
#print axioms UnitaryCapacity.Bloch.semidefinite
#check UnitaryCapacity.Bloch.lift_pos
#print axioms UnitaryCapacity.Bloch.lift_pos
#check UnitaryCapacity.Bloch.definite
#print axioms UnitaryCapacity.Bloch.definite
#check UnitaryCapacity.Bloch.test_effect
#print axioms UnitaryCapacity.Bloch.test_effect

-- Blocks
#check UnitaryCapacity.Blocks.order
#print axioms UnitaryCapacity.Blocks.order
#check UnitaryCapacity.Blocks.contract
#print axioms UnitaryCapacity.Blocks.contract
#check UnitaryCapacity.Blocks.stack
#print axioms UnitaryCapacity.Blocks.stack
#check UnitaryCapacity.Blocks.stack_eq
#print axioms UnitaryCapacity.Blocks.stack_eq
#check UnitaryCapacity.Blocks.row_bound
#print axioms UnitaryCapacity.Blocks.row_bound
#check UnitaryCapacity.Blocks.ins
#print axioms UnitaryCapacity.Blocks.ins
#check UnitaryCapacity.Blocks.slice
#print axioms UnitaryCapacity.Blocks.slice
#check UnitaryCapacity.Blocks.attach
#print axioms UnitaryCapacity.Blocks.attach
#check UnitaryCapacity.Blocks.unit_sum
#print axioms UnitaryCapacity.Blocks.unit_sum
#check UnitaryCapacity.Blocks.block
#print axioms UnitaryCapacity.Blocks.block
#check UnitaryCapacity.Blocks.recover
#print axioms UnitaryCapacity.Blocks.recover
#check UnitaryCapacity.Blocks.partial_trace
#print axioms UnitaryCapacity.Blocks.partial_trace
#check UnitaryCapacity.Blocks.root_unique
#print axioms UnitaryCapacity.Blocks.root_unique
#check UnitaryCapacity.Blocks.root_kronecker
#print axioms UnitaryCapacity.Blocks.root_kronecker
#check UnitaryCapacity.Blocks.block_budget
#print axioms UnitaryCapacity.Blocks.block_budget

-- Bottleneck
#check UnitaryCapacity.Bottleneck.trace_bound
#print axioms UnitaryCapacity.Bottleneck.trace_bound
#check UnitaryCapacity.Bottleneck.transmission
#print axioms UnitaryCapacity.Bottleneck.transmission
#check UnitaryCapacity.Bottleneck.preparation
#print axioms UnitaryCapacity.Bottleneck.preparation
#check UnitaryCapacity.Bottleneck.powers
#print axioms UnitaryCapacity.Bottleneck.powers
#check UnitaryCapacity.Bottleneck.capacity_le
#print axioms UnitaryCapacity.Bottleneck.capacity_le

-- BoundedBall
#check UnitaryCapacity.BoundedBall.estimates
#print axioms UnitaryCapacity.BoundedBall.estimates

-- BoundedMixed
#check UnitaryCapacity.BoundedMixed.supply
#print axioms UnitaryCapacity.BoundedMixed.supply
#check UnitaryCapacity.BoundedMixed.exact_capacity
#print axioms UnitaryCapacity.BoundedMixed.exact_capacity
#check UnitaryCapacity.BoundedMixed.estimates
#print axioms UnitaryCapacity.BoundedMixed.estimates

-- BoundedPauli
#check UnitaryCapacity.BoundedPauli.floors
#print axioms UnitaryCapacity.BoundedPauli.floors

-- Capacity
#check UnitaryCapacity.Capacity.closed
#print axioms UnitaryCapacity.Capacity.closed
#check UnitaryCapacity.Capacity.identify
#print axioms UnitaryCapacity.Capacity.identify
#check UnitaryCapacity.Capacity.unitary
#print axioms UnitaryCapacity.Capacity.unitary

-- CappedBins
#check UnitaryCapacity.CappedBins.count
#print axioms UnitaryCapacity.CappedBins.count
#check UnitaryCapacity.CappedBins.partition
#print axioms UnitaryCapacity.CappedBins.partition
#check UnitaryCapacity.CappedBins.boundaries
#print axioms UnitaryCapacity.CappedBins.boundaries

-- Censor
#check UnitaryCapacity.Censor.change
#print axioms UnitaryCapacity.Censor.change
#check UnitaryCapacity.Censor.exchange
#print axioms UnitaryCapacity.Censor.exchange
#check UnitaryCapacity.Censor.integral
#print axioms UnitaryCapacity.Censor.integral
#check UnitaryCapacity.Censor.comparison
#print axioms UnitaryCapacity.Censor.comparison

-- CenteredMoment
#check UnitaryCapacity.CenteredMoment.expansion
#print axioms UnitaryCapacity.CenteredMoment.expansion
#check UnitaryCapacity.CenteredMoment.shift
#print axioms UnitaryCapacity.CenteredMoment.shift
#check UnitaryCapacity.CenteredMoment.bounded
#print axioms UnitaryCapacity.CenteredMoment.bounded

-- Channel
#check UnitaryCapacity.Channel.recv
#print axioms UnitaryCapacity.Channel.recv
#check UnitaryCapacity.Channel.joint
#print axioms UnitaryCapacity.Channel.joint
#check UnitaryCapacity.Channel.env
#print axioms UnitaryCapacity.Channel.env
#check UnitaryCapacity.Channel.spec
#print axioms UnitaryCapacity.Channel.spec
#check UnitaryCapacity.Channel.root
#print axioms UnitaryCapacity.Channel.root
#check UnitaryCapacity.Channel.filterD
#print axioms UnitaryCapacity.Channel.filterD
#check UnitaryCapacity.Channel.weighted
#print axioms UnitaryCapacity.Channel.weighted
#check UnitaryCapacity.Channel.recv_pos
#print axioms UnitaryCapacity.Channel.recv_pos
#check UnitaryCapacity.Channel.recv_trace
#print axioms UnitaryCapacity.Channel.recv_trace
#check UnitaryCapacity.Channel.joint_trace
#print axioms UnitaryCapacity.Channel.joint_trace
#check UnitaryCapacity.Channel.joint_self
#print axioms UnitaryCapacity.Channel.joint_self
#check UnitaryCapacity.Channel.joint_pos
#print axioms UnitaryCapacity.Channel.joint_pos
#check UnitaryCapacity.Channel.root_self
#print axioms UnitaryCapacity.Channel.root_self
#check UnitaryCapacity.Channel.filter_self
#print axioms UnitaryCapacity.Channel.filter_self
#check UnitaryCapacity.Channel.weighted_self
#print axioms UnitaryCapacity.Channel.weighted_self
#check UnitaryCapacity.Channel.root_sq
#print axioms UnitaryCapacity.Channel.root_sq
#check UnitaryCapacity.Channel.weighted_entry
#print axioms UnitaryCapacity.Channel.weighted_entry
#check UnitaryCapacity.Channel.weighted_ref
#print axioms UnitaryCapacity.Channel.weighted_ref
#check UnitaryCapacity.Channel.weighted_trace
#print axioms UnitaryCapacity.Channel.weighted_trace
#check UnitaryCapacity.Channel.weighted_sum
#print axioms UnitaryCapacity.Channel.weighted_sum
#check UnitaryCapacity.Channel.weighted_sum_right
#print axioms UnitaryCapacity.Channel.weighted_sum_right
#check UnitaryCapacity.Channel.weighted_pos
#print axioms UnitaryCapacity.Channel.weighted_pos
#check UnitaryCapacity.Channel.env_trace
#print axioms UnitaryCapacity.Channel.env_trace
#check UnitaryCapacity.Channel.spec_tensor_form
#print axioms UnitaryCapacity.Channel.spec_tensor_form
#check UnitaryCapacity.Channel.prodK
#print axioms UnitaryCapacity.Channel.prodK
#check UnitaryCapacity.Channel.prodR
#print axioms UnitaryCapacity.Channel.prodR
#check UnitaryCapacity.Channel.prodK_tp
#print axioms UnitaryCapacity.Channel.prodK_tp
#check UnitaryCapacity.Channel.recv_tensor
#print axioms UnitaryCapacity.Channel.recv_tensor
#check UnitaryCapacity.Channel.joint_tensor
#print axioms UnitaryCapacity.Channel.joint_tensor
#check UnitaryCapacity.Channel.weighted_tensor
#print axioms UnitaryCapacity.Channel.weighted_tensor
#check UnitaryCapacity.Channel.env_tensor
#print axioms UnitaryCapacity.Channel.env_tensor
#check UnitaryCapacity.Channel.spec_tensor
#print axioms UnitaryCapacity.Channel.spec_tensor

-- Choi
#check UnitaryCapacity.Choi.amplify
#print axioms UnitaryCapacity.Choi.amplify
#check UnitaryCapacity.Choi.choi
#print axioms UnitaryCapacity.Choi.choi
#check UnitaryCapacity.Choi.amplified
#print axioms UnitaryCapacity.Choi.amplified
#check UnitaryCapacity.Choi.test
#print axioms UnitaryCapacity.Choi.test
#check UnitaryCapacity.Choi.single
#print axioms UnitaryCapacity.Choi.single
#check UnitaryCapacity.Choi.represent
#print axioms UnitaryCapacity.Choi.represent
#check UnitaryCapacity.Choi.trace_preserving
#print axioms UnitaryCapacity.Choi.trace_preserving
#check UnitaryCapacity.Choi.cp_iff
#print axioms UnitaryCapacity.Choi.cp_iff
#check UnitaryCapacity.Choi.kraus
#print axioms UnitaryCapacity.Choi.kraus

-- ChoiOuter
#check UnitaryCapacity.ChoiOuter.ket
#print axioms UnitaryCapacity.ChoiOuter.ket
#check UnitaryCapacity.ChoiOuter.ket_sq
#print axioms UnitaryCapacity.ChoiOuter.ket_sq
#check UnitaryCapacity.ChoiOuter.entry
#print axioms UnitaryCapacity.ChoiOuter.entry
#check UnitaryCapacity.ChoiOuter.sides
#print axioms UnitaryCapacity.ChoiOuter.sides
#check UnitaryCapacity.ChoiOuter.outer
#print axioms UnitaryCapacity.ChoiOuter.outer
#check UnitaryCapacity.ChoiOuter.polar
#print axioms UnitaryCapacity.ChoiOuter.polar
#check UnitaryCapacity.ChoiOuter.via_choi
#print axioms UnitaryCapacity.ChoiOuter.via_choi

-- ChoiState
#check UnitaryCapacity.ChoiState.column_scale
#print axioms UnitaryCapacity.ChoiState.column_scale
#check UnitaryCapacity.ChoiState.purify
#print axioms UnitaryCapacity.ChoiState.purify
#check UnitaryCapacity.ChoiState.exchange_value
#print axioms UnitaryCapacity.ChoiState.exchange_value
#check UnitaryCapacity.ChoiState.rank_one
#print axioms UnitaryCapacity.ChoiState.rank_one

-- Coding
#check UnitaryCapacity.Coding.fidelity
#print axioms UnitaryCapacity.Coding.fidelity
#check UnitaryCapacity.Coding.fidelity_nonneg
#print axioms UnitaryCapacity.Coding.fidelity_nonneg
#check UnitaryCapacity.Coding.kraus_total
#print axioms UnitaryCapacity.Coding.kraus_total
#check UnitaryCapacity.Coding.trace_sq
#print axioms UnitaryCapacity.Coding.trace_sq
#check UnitaryCapacity.Coding.tp_mass
#print axioms UnitaryCapacity.Coding.tp_mass
#check UnitaryCapacity.Coding.fidelity_le_one
#print axioms UnitaryCapacity.Coding.fidelity_le_one
#check UnitaryCapacity.Coding.composite
#print axioms UnitaryCapacity.Coding.composite
#check UnitaryCapacity.Coding.composite_tp
#print axioms UnitaryCapacity.Coding.composite_tp
#check UnitaryCapacity.Coding.column_entry
#print axioms UnitaryCapacity.Coding.column_entry
#check UnitaryCapacity.Coding.vector
#print axioms UnitaryCapacity.Coding.vector
#check UnitaryCapacity.Coding.vector_id
#print axioms UnitaryCapacity.Coding.vector_id
#check UnitaryCapacity.Coding.bell
#print axioms UnitaryCapacity.Coding.bell
#check UnitaryCapacity.Coding.bell_state
#print axioms UnitaryCapacity.Coding.bell_state
#check UnitaryCapacity.Coding.overlap
#print axioms UnitaryCapacity.Coding.overlap
#check UnitaryCapacity.Coding.fidelity_overlap
#print axioms UnitaryCapacity.Coding.fidelity_overlap
#check UnitaryCapacity.Coding.composite_recv
#print axioms UnitaryCapacity.Coding.composite_recv
#check UnitaryCapacity.Coding.fidelity_congr
#print axioms UnitaryCapacity.Coding.fidelity_congr
#check UnitaryCapacity.Coding.decode_rotation
#print axioms UnitaryCapacity.Coding.decode_rotation
#check UnitaryCapacity.Coding.rotate_fidelity
#print axioms UnitaryCapacity.Coding.rotate_fidelity

-- CombinedGain
#check UnitaryCapacity.CombinedGain.weaker
#print axioms UnitaryCapacity.CombinedGain.weaker
#check UnitaryCapacity.CombinedGain.estimates
#print axioms UnitaryCapacity.CombinedGain.estimates
#check UnitaryCapacity.CombinedGain.small
#print axioms UnitaryCapacity.CombinedGain.small
#check UnitaryCapacity.CombinedGain.ball
#print axioms UnitaryCapacity.CombinedGain.ball

-- Complement
#check UnitaryCapacity.Complement.other
#print axioms UnitaryCapacity.Complement.other
#check UnitaryCapacity.Complement.twice
#print axioms UnitaryCapacity.Complement.twice
#check UnitaryCapacity.Complement.receives
#print axioms UnitaryCapacity.Complement.receives
#check UnitaryCapacity.Complement.environment
#print axioms UnitaryCapacity.Complement.environment
#check UnitaryCapacity.Complement.tp
#print axioms UnitaryCapacity.Complement.tp
#check UnitaryCapacity.Complement.neg
#print axioms UnitaryCapacity.Complement.neg
#check UnitaryCapacity.Complement.block
#print axioms UnitaryCapacity.Complement.block
#check UnitaryCapacity.Complement.block_tp
#print axioms UnitaryCapacity.Complement.block_tp
#check UnitaryCapacity.Complement.swap
#print axioms UnitaryCapacity.Complement.swap
#check UnitaryCapacity.Complement.powers
#print axioms UnitaryCapacity.Complement.powers

-- Completion
#check UnitaryCapacity.Completion.fill
#print axioms UnitaryCapacity.Completion.fill
#check UnitaryCapacity.Completion.retain
#print axioms UnitaryCapacity.Completion.retain
#check UnitaryCapacity.Completion.branches
#print axioms UnitaryCapacity.Completion.branches

-- Compound
#check UnitaryCapacity.Compound.exponential
#print axioms UnitaryCapacity.Compound.exponential
#check UnitaryCapacity.Compound.align
#print axioms UnitaryCapacity.Compound.align

-- Compression
#check UnitaryCapacity.Compression.dual_eq
#print axioms UnitaryCapacity.Compression.dual_eq
#check UnitaryCapacity.Compression.tp_eq
#print axioms UnitaryCapacity.Compression.tp_eq
#check UnitaryCapacity.Compression.mix
#print axioms UnitaryCapacity.Compression.mix
#check UnitaryCapacity.Compression.joint_mix
#print axioms UnitaryCapacity.Compression.joint_mix
#check UnitaryCapacity.Compression.recv_mix
#print axioms UnitaryCapacity.Compression.recv_mix
#check UnitaryCapacity.Compression.orthogonalize
#print axioms UnitaryCapacity.Compression.orthogonalize
#check UnitaryCapacity.Compression.zero_direction
#print axioms UnitaryCapacity.Compression.zero_direction
#check UnitaryCapacity.Compression.recv_trim
#print axioms UnitaryCapacity.Compression.recv_trim
#check UnitaryCapacity.Compression.trim_env
#print axioms UnitaryCapacity.Compression.trim_env
#check UnitaryCapacity.Compression.card_bound
#print axioms UnitaryCapacity.Compression.card_bound
#check UnitaryCapacity.Compression.weights
#print axioms UnitaryCapacity.Compression.weights
#check UnitaryCapacity.Compression.mass_one
#print axioms UnitaryCapacity.Compression.mass_one
#check UnitaryCapacity.Compression.compress
#print axioms UnitaryCapacity.Compression.compress

-- Construction
#check UnitaryCapacity.Construction.signed
#print axioms UnitaryCapacity.Construction.signed
#check UnitaryCapacity.Construction.split_signs
#print axioms UnitaryCapacity.Construction.split_signs
#check UnitaryCapacity.Construction.signed_self
#print axioms UnitaryCapacity.Construction.signed_self
#check UnitaryCapacity.Construction.signed_norm
#print axioms UnitaryCapacity.Construction.signed_norm
#check UnitaryCapacity.Construction.single_norm
#print axioms UnitaryCapacity.Construction.single_norm
#check UnitaryCapacity.Construction.centered
#print axioms UnitaryCapacity.Construction.centered
#check UnitaryCapacity.Construction.centered_self
#print axioms UnitaryCapacity.Construction.centered_self
#check UnitaryCapacity.Construction.centered_norm
#print axioms UnitaryCapacity.Construction.centered_norm
#check UnitaryCapacity.Construction.centered_signs
#print axioms UnitaryCapacity.Construction.centered_signs
#check UnitaryCapacity.Construction.R
#print axioms UnitaryCapacity.Construction.R
#check UnitaryCapacity.Construction.D
#print axioms UnitaryCapacity.Construction.D
#check UnitaryCapacity.Construction.frame_adjoint
#print axioms UnitaryCapacity.Construction.frame_adjoint
#check UnitaryCapacity.Construction.frame_dual
#print axioms UnitaryCapacity.Construction.frame_dual
#check UnitaryCapacity.Construction.frame_scale
#print axioms UnitaryCapacity.Construction.frame_scale
#check UnitaryCapacity.Construction.frame_norm
#print axioms UnitaryCapacity.Construction.frame_norm
#check UnitaryCapacity.Construction.positive_signs
#print axioms UnitaryCapacity.Construction.positive_signs
#check UnitaryCapacity.Construction.map_signs
#print axioms UnitaryCapacity.Construction.map_signs
#check UnitaryCapacity.Construction.receiver_frame
#print axioms UnitaryCapacity.Construction.receiver_frame
#check UnitaryCapacity.Construction.trace_match
#print axioms UnitaryCapacity.Construction.trace_match
#check UnitaryCapacity.Construction.scale_exists
#print axioms UnitaryCapacity.Construction.scale_exists
#check UnitaryCapacity.Construction.frames
#print axioms UnitaryCapacity.Construction.frames

-- Context
#check UnitaryCapacity.Context.Tuple
#print axioms UnitaryCapacity.Context.Tuple
#check UnitaryCapacity.Context.Test
#print axioms UnitaryCapacity.Context.Test
#check UnitaryCapacity.Context.Kernel
#print axioms UnitaryCapacity.Context.Kernel
#check UnitaryCapacity.Context.mass
#print axioms UnitaryCapacity.Context.mass
#check UnitaryCapacity.Context.amplitude
#print axioms UnitaryCapacity.Context.amplitude
#check UnitaryCapacity.Context.bilinear
#print axioms UnitaryCapacity.Context.bilinear
#check UnitaryCapacity.Context.globalCost
#print axioms UnitaryCapacity.Context.globalCost
#check UnitaryCapacity.Context.extractSite
#print axioms UnitaryCapacity.Context.extractSite
#check UnitaryCapacity.Context.marginal
#print axioms UnitaryCapacity.Context.marginal
#check UnitaryCapacity.Context.marginal_form
#print axioms UnitaryCapacity.Context.marginal_form
#check UnitaryCapacity.Context.outside
#print axioms UnitaryCapacity.Context.outside
#check UnitaryCapacity.Context.reduce
#print axioms UnitaryCapacity.Context.reduce
#check UnitaryCapacity.Context.reduce_psd
#print axioms UnitaryCapacity.Context.reduce_psd
#check UnitaryCapacity.Context.swap_four
#print axioms UnitaryCapacity.Context.swap_four
#check UnitaryCapacity.Context.reduce_form
#print axioms UnitaryCapacity.Context.reduce_form
#check UnitaryCapacity.Context.mean_eq
#print axioms UnitaryCapacity.Context.mean_eq
#check UnitaryCapacity.Context.integrate_eq
#print axioms UnitaryCapacity.Context.integrate_eq

-- Corners
#check UnitaryCapacity.Corners.Vec
#print axioms UnitaryCapacity.Corners.Vec
#check UnitaryCapacity.Corners.z
#print axioms UnitaryCapacity.Corners.z
#check UnitaryCapacity.Corners.pMax
#print axioms UnitaryCapacity.Corners.pMax
#check UnitaryCapacity.Corners.R
#print axioms UnitaryCapacity.Corners.R
#check UnitaryCapacity.Corners.upper
#print axioms UnitaryCapacity.Corners.upper
#check UnitaryCapacity.Corners.vertex
#print axioms UnitaryCapacity.Corners.vertex
#check UnitaryCapacity.Corners.unit
#print axioms UnitaryCapacity.Corners.unit
#check UnitaryCapacity.Corners.qform
#print axioms UnitaryCapacity.Corners.qform
#check UnitaryCapacity.Corners.off
#print axioms UnitaryCapacity.Corners.off
#check UnitaryCapacity.Corners.centre
#print axioms UnitaryCapacity.Corners.centre
#check UnitaryCapacity.Corners.constantBlock
#print axioms UnitaryCapacity.Corners.constantBlock
#check UnitaryCapacity.Corners.singleBlock
#print axioms UnitaryCapacity.Corners.singleBlock
#check UnitaryCapacity.Corners.pairBlock
#print axioms UnitaryCapacity.Corners.pairBlock
#check UnitaryCapacity.Corners.B
#print axioms UnitaryCapacity.Corners.B
#check UnitaryCapacity.Corners.centre_scaled
#print axioms UnitaryCapacity.Corners.centre_scaled
#check UnitaryCapacity.Corners.off_scaled
#print axioms UnitaryCapacity.Corners.off_scaled
#check UnitaryCapacity.Corners.constant_scaled
#print axioms UnitaryCapacity.Corners.constant_scaled
#check UnitaryCapacity.Corners.single_scaled
#print axioms UnitaryCapacity.Corners.single_scaled
#check UnitaryCapacity.Corners.pair_scaled
#print axioms UnitaryCapacity.Corners.pair_scaled
#check UnitaryCapacity.Corners.scaled
#print axioms UnitaryCapacity.Corners.scaled
#check UnitaryCapacity.Corners.clear_powers
#print axioms UnitaryCapacity.Corners.clear_powers
#check UnitaryCapacity.Corners.clear
#print axioms UnitaryCapacity.Corners.clear
#check UnitaryCapacity.Corners.corner
#print axioms UnitaryCapacity.Corners.corner
#check UnitaryCapacity.Corners.qform_psd
#print axioms UnitaryCapacity.Corners.qform_psd
#check UnitaryCapacity.Corners.convexM
#print axioms UnitaryCapacity.Corners.convexM
#check UnitaryCapacity.Corners.convex_outer
#print axioms UnitaryCapacity.Corners.convex_outer
#check UnitaryCapacity.Corners.convexM.add
#print axioms UnitaryCapacity.Corners.convexM.add
#check UnitaryCapacity.Corners.convexM.smul
#print axioms UnitaryCapacity.Corners.convexM.smul
#check UnitaryCapacity.Corners.convex_constant
#print axioms UnitaryCapacity.Corners.convex_constant
#check UnitaryCapacity.Corners.convex_single
#print axioms UnitaryCapacity.Corners.convex_single
#check UnitaryCapacity.Corners.convex_pair
#print axioms UnitaryCapacity.Corners.convex_pair
#check UnitaryCapacity.Corners.convex_B
#print axioms UnitaryCapacity.Corners.convex_B
#check UnitaryCapacity.Corners.vertices
#print axioms UnitaryCapacity.Corners.vertices
#check UnitaryCapacity.Corners.convex_bound
#print axioms UnitaryCapacity.Corners.convex_bound
#check UnitaryCapacity.Corners.box
#print axioms UnitaryCapacity.Corners.box

-- Coupling
#check UnitaryCapacity.Coupling.encoder
#print axioms UnitaryCapacity.Coupling.encoder
#check UnitaryCapacity.Coupling.encoder_le
#print axioms UnitaryCapacity.Coupling.encoder_le
#check UnitaryCapacity.Coupling.bundle_eq
#print axioms UnitaryCapacity.Coupling.bundle_eq
#check UnitaryCapacity.Coupling.expansion
#print axioms UnitaryCapacity.Coupling.expansion
#check UnitaryCapacity.Coupling.match_trace
#print axioms UnitaryCapacity.Coupling.match_trace
#check UnitaryCapacity.Coupling.amplitude
#print axioms UnitaryCapacity.Coupling.amplitude
#check UnitaryCapacity.Coupling.fidelity_lower
#print axioms UnitaryCapacity.Coupling.fidelity_lower

-- Covariant
#check UnitaryCapacity.Covariant.value
#print axioms UnitaryCapacity.Covariant.value
#check UnitaryCapacity.Covariant.fixed
#print axioms UnitaryCapacity.Covariant.fixed
#check UnitaryCapacity.Covariant.invariant
#print axioms UnitaryCapacity.Covariant.invariant
#check UnitaryCapacity.Covariant.optimizer
#print axioms UnitaryCapacity.Covariant.optimizer

-- Criterion
#check UnitaryCapacity.Criterion.product
#print axioms UnitaryCapacity.Criterion.product

-- Cut
#check UnitaryCapacity.Cut.project
#print axioms UnitaryCapacity.Cut.project
#check UnitaryCapacity.Cut.self
#print axioms UnitaryCapacity.Cut.self
#check UnitaryCapacity.Cut.idem
#print axioms UnitaryCapacity.Cut.idem
#check UnitaryCapacity.Cut.le_one
#print axioms UnitaryCapacity.Cut.le_one
#check UnitaryCapacity.Cut.diagonal_cut
#print axioms UnitaryCapacity.Cut.diagonal_cut
#check UnitaryCapacity.Cut.cut_entries
#print axioms UnitaryCapacity.Cut.cut_entries
#check UnitaryCapacity.Cut.diag_cost
#print axioms UnitaryCapacity.Cut.diag_cost
#check UnitaryCapacity.Cut.cost
#print axioms UnitaryCapacity.Cut.cost
#check UnitaryCapacity.Cut.select_cost
#print axioms UnitaryCapacity.Cut.select_cost
#check UnitaryCapacity.Cut.cut_diagonal
#print axioms UnitaryCapacity.Cut.cut_diagonal
#check UnitaryCapacity.Cut.cut_dominated
#print axioms UnitaryCapacity.Cut.cut_dominated
#check UnitaryCapacity.Cut.coordinate
#print axioms UnitaryCapacity.Cut.coordinate
#check UnitaryCapacity.Cut.omit_energy
#print axioms UnitaryCapacity.Cut.omit_energy
#check UnitaryCapacity.Cut.kept_trace
#print axioms UnitaryCapacity.Cut.kept_trace

-- DampingAxis
#check UnitaryCapacity.DampingAxis.term
#print axioms UnitaryCapacity.DampingAxis.term
#check UnitaryCapacity.DampingAxis.large
#print axioms UnitaryCapacity.DampingAxis.large
#check UnitaryCapacity.DampingAxis.small
#print axioms UnitaryCapacity.DampingAxis.small
#check UnitaryCapacity.DampingAxis.pairing
#print axioms UnitaryCapacity.DampingAxis.pairing
#check UnitaryCapacity.DampingAxis.slope
#print axioms UnitaryCapacity.DampingAxis.slope
#check UnitaryCapacity.DampingAxis.equation
#print axioms UnitaryCapacity.DampingAxis.equation
#check UnitaryCapacity.DampingAxis.below
#print axioms UnitaryCapacity.DampingAxis.below

-- DampingDistance
#check UnitaryCapacity.DampingDistance.difference
#print axioms UnitaryCapacity.DampingDistance.difference
#check UnitaryCapacity.DampingDistance.flip
#print axioms UnitaryCapacity.DampingDistance.flip
#check UnitaryCapacity.DampingDistance.pinched
#print axioms UnitaryCapacity.DampingDistance.pinched
#check UnitaryCapacity.DampingDistance.preserves
#print axioms UnitaryCapacity.DampingDistance.preserves
#check UnitaryCapacity.DampingDistance.formula
#print axioms UnitaryCapacity.DampingDistance.formula
#check UnitaryCapacity.DampingDistance.parameter
#print axioms UnitaryCapacity.DampingDistance.parameter
#check UnitaryCapacity.DampingDistance.upper
#print axioms UnitaryCapacity.DampingDistance.upper
#check UnitaryCapacity.DampingDistance.lower
#print axioms UnitaryCapacity.DampingDistance.lower
#check UnitaryCapacity.DampingDistance.sharp
#print axioms UnitaryCapacity.DampingDistance.sharp

-- DampingResult
#check UnitaryCapacity.DampingResult.optimal
#print axioms UnitaryCapacity.DampingResult.optimal

-- Decoder
#check UnitaryCapacity.Decoder.columns
#print axioms UnitaryCapacity.Decoder.columns
#check UnitaryCapacity.Decoder.dot
#print axioms UnitaryCapacity.Decoder.dot
#check UnitaryCapacity.Decoder.gram_hs
#print axioms UnitaryCapacity.Decoder.gram_hs
#check UnitaryCapacity.Decoder.gram_cauchy
#print axioms UnitaryCapacity.Decoder.gram_cauchy
#check UnitaryCapacity.Decoder.decoder_mass
#print axioms UnitaryCapacity.Decoder.decoder_mass
#check UnitaryCapacity.Decoder.decoder_cost
#print axioms UnitaryCapacity.Decoder.decoder_cost
#check UnitaryCapacity.Decoder.filtered_bound
#print axioms UnitaryCapacity.Decoder.filtered_bound
#check UnitaryCapacity.Decoder.select_sum
#print axioms UnitaryCapacity.Decoder.select_sum
#check UnitaryCapacity.Decoder.gram_entry
#print axioms UnitaryCapacity.Decoder.gram_entry
#check UnitaryCapacity.Decoder.gram_cost
#print axioms UnitaryCapacity.Decoder.gram_cost
#check UnitaryCapacity.Decoder.undo
#print axioms UnitaryCapacity.Decoder.undo

-- Depolarizing
#check UnitaryCapacity.Depolarizing.capacity_total
#print axioms UnitaryCapacity.Depolarizing.capacity_total
#check UnitaryCapacity.Depolarizing.replacement
#print axioms UnitaryCapacity.Depolarizing.replacement

-- Diamond
#check UnitaryCapacity.Diamond.zero
#print axioms UnitaryCapacity.Diamond.zero
#check UnitaryCapacity.Diamond.upper_pair
#print axioms UnitaryCapacity.Diamond.upper_pair
#check UnitaryCapacity.Diamond.scale
#print axioms UnitaryCapacity.Diamond.scale
#check UnitaryCapacity.Diamond.triangle
#print axioms UnitaryCapacity.Diamond.triangle
#check UnitaryCapacity.Diamond.contract
#print axioms UnitaryCapacity.Diamond.contract
#check UnitaryCapacity.Diamond.tests
#print axioms UnitaryCapacity.Diamond.tests
#check UnitaryCapacity.Diamond.diamondNorm
#print axioms UnitaryCapacity.Diamond.diamondNorm
#check UnitaryCapacity.Diamond.zero_mem
#print axioms UnitaryCapacity.Diamond.zero_mem
#check UnitaryCapacity.Diamond.linear
#print axioms UnitaryCapacity.Diamond.linear
#check UnitaryCapacity.Diamond.scales
#print axioms UnitaryCapacity.Diamond.scales
#check UnitaryCapacity.Diamond.two
#print axioms UnitaryCapacity.Diamond.two
#check UnitaryCapacity.Diamond.bounded
#print axioms UnitaryCapacity.Diamond.bounded
#check UnitaryCapacity.Diamond.range_bound
#print axioms UnitaryCapacity.Diamond.range_bound
#check UnitaryCapacity.Diamond.controls
#print axioms UnitaryCapacity.Diamond.controls
#check UnitaryCapacity.Diamond.least
#print axioms UnitaryCapacity.Diamond.least

-- DiamondResult
#check UnitaryCapacity.DiamondResult.conjugate
#print axioms UnitaryCapacity.DiamondResult.conjugate
#check UnitaryCapacity.DiamondResult.halfDistance
#print axioms UnitaryCapacity.DiamondResult.halfDistance
#check UnitaryCapacity.DiamondResult.action
#print axioms UnitaryCapacity.DiamondResult.action
#check UnitaryCapacity.DiamondResult.bounds
#print axioms UnitaryCapacity.DiamondResult.bounds
#check UnitaryCapacity.DiamondResult.exact_test
#print axioms UnitaryCapacity.DiamondResult.exact_test
#check UnitaryCapacity.DiamondResult.unitary
#print axioms UnitaryCapacity.DiamondResult.unitary

-- DirectMap
#check UnitaryCapacity.DirectMap.local_data
#print axioms UnitaryCapacity.DirectMap.local_data
#check UnitaryCapacity.DirectMap.unitary
#print axioms UnitaryCapacity.DirectMap.unitary

-- DirectPauli
#check UnitaryCapacity.DirectPauli.exact_capacity
#print axioms UnitaryCapacity.DirectPauli.exact_capacity

-- DirectProducts
#check UnitaryCapacity.DirectProducts.unitary
#print axioms UnitaryCapacity.DirectProducts.unitary

-- Distance
#check UnitaryCapacity.Distance.dual
#print axioms UnitaryCapacity.Distance.dual
#check UnitaryCapacity.Distance.dualL
#print axioms UnitaryCapacity.Distance.dualL
#check UnitaryCapacity.Distance.trace_dual
#print axioms UnitaryCapacity.Distance.trace_dual
#check UnitaryCapacity.Distance.dual_adj
#print axioms UnitaryCapacity.Distance.dual_adj
#check UnitaryCapacity.Distance.dual_self
#print axioms UnitaryCapacity.Distance.dual_self
#check UnitaryCapacity.Distance.near
#print axioms UnitaryCapacity.Distance.near
#check UnitaryCapacity.Distance.diamondAtMost
#print axioms UnitaryCapacity.Distance.diamondAtMost
#check UnitaryCapacity.Distance.output_error
#print axioms UnitaryCapacity.Distance.output_error
#check UnitaryCapacity.Distance.recoverable
#print axioms UnitaryCapacity.Distance.recoverable
#check UnitaryCapacity.Distance.rotate
#print axioms UnitaryCapacity.Distance.rotate
#check UnitaryCapacity.Distance.rotate_tp
#print axioms UnitaryCapacity.Distance.rotate_tp
#check UnitaryCapacity.Distance.recv_rotate
#print axioms UnitaryCapacity.Distance.recv_rotate
#check UnitaryCapacity.Distance.dual_rotate
#print axioms UnitaryCapacity.Distance.dual_rotate
#check UnitaryCapacity.Distance.env_rotate
#print axioms UnitaryCapacity.Distance.env_rotate
#check UnitaryCapacity.Distance.rotated_near
#print axioms UnitaryCapacity.Distance.rotated_near
#check UnitaryCapacity.Distance.amplification
#print axioms UnitaryCapacity.Distance.amplification
#check UnitaryCapacity.Distance.projector_test
#print axioms UnitaryCapacity.Distance.projector_test
#check UnitaryCapacity.Distance.column_proj
#print axioms UnitaryCapacity.Distance.column_proj

-- DualBoundary
#check UnitaryCapacity.DualBoundary.diagonal_factor
#print axioms UnitaryCapacity.DualBoundary.diagonal_factor
#check UnitaryCapacity.DualBoundary.expand
#print axioms UnitaryCapacity.DualBoundary.expand
#check UnitaryCapacity.DualBoundary.left
#print axioms UnitaryCapacity.DualBoundary.left
#check UnitaryCapacity.DualBoundary.mass
#print axioms UnitaryCapacity.DualBoundary.mass
#check UnitaryCapacity.DualBoundary.slope
#print axioms UnitaryCapacity.DualBoundary.slope

-- DualRotation
#check UnitaryCapacity.DualRotation.product
#print axioms UnitaryCapacity.DualRotation.product
#check UnitaryCapacity.DualRotation.inv
#print axioms UnitaryCapacity.DualRotation.inv
#check UnitaryCapacity.DualRotation.positive
#print axioms UnitaryCapacity.DualRotation.positive
#check UnitaryCapacity.DualRotation.logarithm
#print axioms UnitaryCapacity.DualRotation.logarithm
#check UnitaryCapacity.DualRotation.expectation
#print axioms UnitaryCapacity.DualRotation.expectation
#check UnitaryCapacity.DualRotation.relative
#print axioms UnitaryCapacity.DualRotation.relative
#check UnitaryCapacity.DualRotation.receiver
#print axioms UnitaryCapacity.DualRotation.receiver

-- DualSlope
#check UnitaryCapacity.DualSlope.formula
#print axioms UnitaryCapacity.DualSlope.formula
#check UnitaryCapacity.DualSlope.reference
#print axioms UnitaryCapacity.DualSlope.reference
#check UnitaryCapacity.DualSlope.evaluation
#print axioms UnitaryCapacity.DualSlope.evaluation
#check UnitaryCapacity.DualSlope.lower
#print axioms UnitaryCapacity.DualSlope.lower

-- Edge
#check UnitaryCapacity.Edge.sharp
#print axioms UnitaryCapacity.Edge.sharp
#check UnitaryCapacity.Edge.excess
#print axioms UnitaryCapacity.Edge.excess

-- Effects
#check UnitaryCapacity.Effects.effect
#print axioms UnitaryCapacity.Effects.effect
#check UnitaryCapacity.Effects.positive
#print axioms UnitaryCapacity.Effects.positive
#check UnitaryCapacity.Effects.pairing
#print axioms UnitaryCapacity.Effects.pairing
#check UnitaryCapacity.Effects.determine
#print axioms UnitaryCapacity.Effects.determine
#check UnitaryCapacity.Effects.scaled
#print axioms UnitaryCapacity.Effects.scaled
#check UnitaryCapacity.Effects.contract
#print axioms UnitaryCapacity.Effects.contract
#check UnitaryCapacity.Effects.factor
#print axioms UnitaryCapacity.Effects.factor
#check UnitaryCapacity.Effects.tested
#print axioms UnitaryCapacity.Effects.tested

-- Endpoint
#check UnitaryCapacity.Endpoint.depolarizing
#print axioms UnitaryCapacity.Endpoint.depolarizing

-- EndpointRate
#check UnitaryCapacity.EndpointRate.base
#print axioms UnitaryCapacity.EndpointRate.base
#check UnitaryCapacity.EndpointRate.interval
#print axioms UnitaryCapacity.EndpointRate.interval

-- Ensemble
#check UnitaryCapacity.Ensemble.holevo
#print axioms UnitaryCapacity.Ensemble.holevo
#check UnitaryCapacity.Ensemble.information
#print axioms UnitaryCapacity.Ensemble.information
#check UnitaryCapacity.Ensemble.identity
#print axioms UnitaryCapacity.Ensemble.identity
#check UnitaryCapacity.Ensemble.average
#print axioms UnitaryCapacity.Ensemble.average
#check UnitaryCapacity.Ensemble.resolution
#print axioms UnitaryCapacity.Ensemble.resolution
#check UnitaryCapacity.Ensemble.floor
#print axioms UnitaryCapacity.Ensemble.floor
#check UnitaryCapacity.Ensemble.advantage
#print axioms UnitaryCapacity.Ensemble.advantage

-- Estimates
#check UnitaryCapacity.Estimates.cauchy
#print axioms UnitaryCapacity.Estimates.cauchy
#check UnitaryCapacity.Estimates.inner_cauchy
#print axioms UnitaryCapacity.Estimates.inner_cauchy
#check UnitaryCapacity.Estimates.adjoint_sq
#print axioms UnitaryCapacity.Estimates.adjoint_sq
#check UnitaryCapacity.Estimates.product_sq
#print axioms UnitaryCapacity.Estimates.product_sq
#check UnitaryCapacity.Estimates.contraction
#print axioms UnitaryCapacity.Estimates.contraction
#check UnitaryCapacity.Estimates.bessel
#print axioms UnitaryCapacity.Estimates.bessel
#check UnitaryCapacity.Estimates.row_bound
#print axioms UnitaryCapacity.Estimates.row_bound
#check UnitaryCapacity.Estimates.raw_bound
#print axioms UnitaryCapacity.Estimates.raw_bound
#check UnitaryCapacity.Estimates.kraus_sq
#print axioms UnitaryCapacity.Estimates.kraus_sq
#check UnitaryCapacity.Estimates.synthesis_entry
#print axioms UnitaryCapacity.Estimates.synthesis_entry
#check UnitaryCapacity.Estimates.entry_bound
#print axioms UnitaryCapacity.Estimates.entry_bound
#check UnitaryCapacity.Estimates.mass_eq
#print axioms UnitaryCapacity.Estimates.mass_eq
#check UnitaryCapacity.Estimates.remove_constant
#print axioms UnitaryCapacity.Estimates.remove_constant
#check UnitaryCapacity.Estimates.double_square
#print axioms UnitaryCapacity.Estimates.double_square
#check UnitaryCapacity.Estimates.tail_entry
#print axioms UnitaryCapacity.Estimates.tail_entry
#check UnitaryCapacity.Estimates.tail_residual
#print axioms UnitaryCapacity.Estimates.tail_residual
#check UnitaryCapacity.Estimates.tail_mass
#print axioms UnitaryCapacity.Estimates.tail_mass
#check UnitaryCapacity.Estimates.spectral_scale
#print axioms UnitaryCapacity.Estimates.spectral_scale
#check UnitaryCapacity.Estimates.tail_scale
#print axioms UnitaryCapacity.Estimates.tail_scale
#check UnitaryCapacity.Estimates.coefficient_scale
#print axioms UnitaryCapacity.Estimates.coefficient_scale
#check UnitaryCapacity.Estimates.no_floor
#print axioms UnitaryCapacity.Estimates.no_floor
#check UnitaryCapacity.Estimates.local_residual
#print axioms UnitaryCapacity.Estimates.local_residual

-- Exact
#check UnitaryCapacity.Exact.GI
#print axioms UnitaryCapacity.Exact.GI
#check UnitaryCapacity.Exact.Table
#print axioms UnitaryCapacity.Exact.Table
#check UnitaryCapacity.Exact.conjG
#print axioms UnitaryCapacity.Exact.conjG
#check UnitaryCapacity.Exact.mulG
#print axioms UnitaryCapacity.Exact.mulG
#check UnitaryCapacity.Exact.scaleG
#print axioms UnitaryCapacity.Exact.scaleG
#check UnitaryCapacity.Exact.subG
#print axioms UnitaryCapacity.Exact.subG
#check UnitaryCapacity.Exact.addG
#print axioms UnitaryCapacity.Exact.addG
#check UnitaryCapacity.Exact.evalG
#print axioms UnitaryCapacity.Exact.evalG
#check UnitaryCapacity.Exact.matrix
#print axioms UnitaryCapacity.Exact.matrix
#check UnitaryCapacity.Exact.conj_eval
#print axioms UnitaryCapacity.Exact.conj_eval
#check UnitaryCapacity.Exact.mul_eval
#print axioms UnitaryCapacity.Exact.mul_eval
#check UnitaryCapacity.Exact.add_eval
#print axioms UnitaryCapacity.Exact.add_eval
#check UnitaryCapacity.Exact.sub_eval
#print axioms UnitaryCapacity.Exact.sub_eval
#check UnitaryCapacity.Exact.scale_eval
#print axioms UnitaryCapacity.Exact.scale_eval
#check UnitaryCapacity.Exact.real_eval
#print axioms UnitaryCapacity.Exact.real_eval
#check UnitaryCapacity.Exact.every
#print axioms UnitaryCapacity.Exact.every
#check UnitaryCapacity.Exact.every_true
#print axioms UnitaryCapacity.Exact.every_true
#check UnitaryCapacity.Exact.tail
#print axioms UnitaryCapacity.Exact.tail
#check UnitaryCapacity.Exact.residual
#print axioms UnitaryCapacity.Exact.residual
#check UnitaryCapacity.Exact.check
#print axioms UnitaryCapacity.Exact.check
#check UnitaryCapacity.Exact.incl
#print axioms UnitaryCapacity.Exact.incl
#check UnitaryCapacity.Exact.incl_zero
#print axioms UnitaryCapacity.Exact.incl_zero
#check UnitaryCapacity.Exact.incl_succ
#print axioms UnitaryCapacity.Exact.incl_succ
#check UnitaryCapacity.Exact.pad
#print axioms UnitaryCapacity.Exact.pad
#check UnitaryCapacity.Exact.pad_zero
#print axioms UnitaryCapacity.Exact.pad_zero
#check UnitaryCapacity.Exact.pad_zero'
#print axioms UnitaryCapacity.Exact.pad_zero'
#check UnitaryCapacity.Exact.pad_succ
#print axioms UnitaryCapacity.Exact.pad_succ
#check UnitaryCapacity.Exact.zero_pivot
#print axioms UnitaryCapacity.Exact.zero_pivot
#check UnitaryCapacity.Exact.kernel_split
#print axioms UnitaryCapacity.Exact.kernel_split
#check UnitaryCapacity.Exact.unscale
#print axioms UnitaryCapacity.Exact.unscale
#check UnitaryCapacity.Exact.sound
#print axioms UnitaryCapacity.Exact.sound
#check UnitaryCapacity.Exact.sumG
#print axioms UnitaryCapacity.Exact.sumG
#check UnitaryCapacity.Exact.eval_sum
#print axioms UnitaryCapacity.Exact.eval_sum
#check UnitaryCapacity.Exact.plus
#print axioms UnitaryCapacity.Exact.plus
#check UnitaryCapacity.Exact.minus
#print axioms UnitaryCapacity.Exact.minus
#check UnitaryCapacity.Exact.times
#print axioms UnitaryCapacity.Exact.times
#check UnitaryCapacity.Exact.total
#print axioms UnitaryCapacity.Exact.total
#check UnitaryCapacity.Exact.equal
#print axioms UnitaryCapacity.Exact.equal
#check UnitaryCapacity.Exact.equal_true
#print axioms UnitaryCapacity.Exact.equal_true
#check UnitaryCapacity.Exact.matrix_plus
#print axioms UnitaryCapacity.Exact.matrix_plus
#check UnitaryCapacity.Exact.matrix_minus
#print axioms UnitaryCapacity.Exact.matrix_minus
#check UnitaryCapacity.Exact.matrix_times
#print axioms UnitaryCapacity.Exact.matrix_times
#check UnitaryCapacity.Exact.matrix_total
#print axioms UnitaryCapacity.Exact.matrix_total
#check UnitaryCapacity.Exact.checked_scaled
#print axioms UnitaryCapacity.Exact.checked_scaled
#check UnitaryCapacity.Exact.scale_psd
#print axioms UnitaryCapacity.Exact.scale_psd
#check UnitaryCapacity.Exact.sum_psd
#print axioms UnitaryCapacity.Exact.sum_psd
#check UnitaryCapacity.Exact.finite_checks
#print axioms UnitaryCapacity.Exact.finite_checks
#check UnitaryCapacity.Bernstein.basis
#print axioms UnitaryCapacity.Bernstein.basis
#check UnitaryCapacity.Bernstein.row0
#print axioms UnitaryCapacity.Bernstein.row0
#check UnitaryCapacity.Bernstein.row1
#print axioms UnitaryCapacity.Bernstein.row1
#check UnitaryCapacity.Bernstein.row2
#print axioms UnitaryCapacity.Bernstein.row2
#check UnitaryCapacity.Bernstein.row3
#print axioms UnitaryCapacity.Bernstein.row3
#check UnitaryCapacity.Bernstein.row4
#print axioms UnitaryCapacity.Bernstein.row4
#check UnitaryCapacity.Bernstein.row5
#print axioms UnitaryCapacity.Bernstein.row5
#check UnitaryCapacity.Bernstein.row6
#print axioms UnitaryCapacity.Bernstein.row6
#check UnitaryCapacity.Bernstein.row7
#print axioms UnitaryCapacity.Bernstein.row7
#check UnitaryCapacity.Bernstein.row8
#print axioms UnitaryCapacity.Bernstein.row8
#check UnitaryCapacity.Bernstein.weights
#print axioms UnitaryCapacity.Bernstein.weights
#check UnitaryCapacity.Bernstein.expand0
#print axioms UnitaryCapacity.Bernstein.expand0
#check UnitaryCapacity.Bernstein.expand1
#print axioms UnitaryCapacity.Bernstein.expand1
#check UnitaryCapacity.Bernstein.expand2
#print axioms UnitaryCapacity.Bernstein.expand2
#check UnitaryCapacity.Bernstein.expand3
#print axioms UnitaryCapacity.Bernstein.expand3
#check UnitaryCapacity.Bernstein.expand4
#print axioms UnitaryCapacity.Bernstein.expand4
#check UnitaryCapacity.Bernstein.expand5
#print axioms UnitaryCapacity.Bernstein.expand5
#check UnitaryCapacity.Bernstein.expand6
#print axioms UnitaryCapacity.Bernstein.expand6
#check UnitaryCapacity.Bernstein.expand7
#print axioms UnitaryCapacity.Bernstein.expand7
#check UnitaryCapacity.Bernstein.expand8
#print axioms UnitaryCapacity.Bernstein.expand8
#check UnitaryCapacity.Bernstein.monomial
#print axioms UnitaryCapacity.Bernstein.monomial
#check UnitaryCapacity.Bernstein.controls
#print axioms UnitaryCapacity.Bernstein.controls
#check UnitaryCapacity.Bernstein.polynomial
#print axioms UnitaryCapacity.Bernstein.polynomial
#check UnitaryCapacity.Bernstein.convert_poly
#print axioms UnitaryCapacity.Bernstein.convert_poly
#check UnitaryCapacity.Bernstein.valid
#print axioms UnitaryCapacity.Bernstein.valid
#check UnitaryCapacity.Bernstein.cover
#print axioms UnitaryCapacity.Bernstein.cover
#check UnitaryCapacity.Bernstein.join
#print axioms UnitaryCapacity.Bernstein.join

-- Exchange
#check UnitaryCapacity.Exchange.intertwined
#print axioms UnitaryCapacity.Exchange.intertwined
#check UnitaryCapacity.Exchange.entropy_swap
#print axioms UnitaryCapacity.Exchange.entropy_swap
#check UnitaryCapacity.Exchange.entropy_transpose
#print axioms UnitaryCapacity.Exchange.entropy_transpose
#check UnitaryCapacity.Exchange.amp
#print axioms UnitaryCapacity.Exchange.amp
#check UnitaryCapacity.Exchange.column
#print axioms UnitaryCapacity.Exchange.column
#check UnitaryCapacity.Exchange.array
#print axioms UnitaryCapacity.Exchange.array
#check UnitaryCapacity.Exchange.column_mul
#print axioms UnitaryCapacity.Exchange.column_mul
#check UnitaryCapacity.Exchange.column_trace
#print axioms UnitaryCapacity.Exchange.column_trace
#check UnitaryCapacity.Exchange.purification
#print axioms UnitaryCapacity.Exchange.purification
#check UnitaryCapacity.Exchange.exchange
#print axioms UnitaryCapacity.Exchange.exchange
#check UnitaryCapacity.Exchange.exchange_entropy
#print axioms UnitaryCapacity.Exchange.exchange_entropy
#check UnitaryCapacity.Exchange.amp_tp
#print axioms UnitaryCapacity.Exchange.amp_tp
#check UnitaryCapacity.Exchange.amplified_entry
#print axioms UnitaryCapacity.Exchange.amplified_entry
#check UnitaryCapacity.Exchange.amplified_eq
#print axioms UnitaryCapacity.Exchange.amplified_eq
#check UnitaryCapacity.Exchange.env_entropy_congr
#print axioms UnitaryCapacity.Exchange.env_entropy_congr
#check UnitaryCapacity.Exchange.unitary_entropy
#print axioms UnitaryCapacity.Exchange.unitary_entropy

-- Expect
#check UnitaryCapacity.Expect.strict
#print axioms UnitaryCapacity.Expect.strict
#check UnitaryCapacity.Expect.Family
#print axioms UnitaryCapacity.Expect.Family
#check UnitaryCapacity.Expect.expansion
#print axioms UnitaryCapacity.Expect.expansion
#check UnitaryCapacity.Expect.coefficient
#print axioms UnitaryCapacity.Expect.coefficient
#check UnitaryCapacity.Expect.form
#print axioms UnitaryCapacity.Expect.form
#check UnitaryCapacity.Expect.positive
#print axioms UnitaryCapacity.Expect.positive
#check UnitaryCapacity.Expect.at_site
#print axioms UnitaryCapacity.Expect.at_site
#check UnitaryCapacity.Expect.total
#print axioms UnitaryCapacity.Expect.total
#check UnitaryCapacity.Expect.normalized
#print axioms UnitaryCapacity.Expect.normalized

-- FilterGram
#check UnitaryCapacity.FilterGram.column
#print axioms UnitaryCapacity.FilterGram.column
#check UnitaryCapacity.FilterGram.size
#print axioms UnitaryCapacity.FilterGram.size
#check UnitaryCapacity.FilterGram.measure
#print axioms UnitaryCapacity.FilterGram.measure
#check UnitaryCapacity.FilterGram.block
#print axioms UnitaryCapacity.FilterGram.block
#check UnitaryCapacity.FilterGram.allColumns
#print axioms UnitaryCapacity.FilterGram.allColumns
#check UnitaryCapacity.FilterGram.sample
#print axioms UnitaryCapacity.FilterGram.sample
#check UnitaryCapacity.FilterGram.reconstruct
#print axioms UnitaryCapacity.FilterGram.reconstruct
#check UnitaryCapacity.FilterGram.gram_le
#print axioms UnitaryCapacity.FilterGram.gram_le
#check UnitaryCapacity.FilterGram.synthesize
#print axioms UnitaryCapacity.FilterGram.synthesize
#check UnitaryCapacity.FilterGram.block_form
#print axioms UnitaryCapacity.FilterGram.block_form
#check UnitaryCapacity.FilterGram.physical
#print axioms UnitaryCapacity.FilterGram.physical

-- Filters
#check UnitaryCapacity.Filters.size_pos
#print axioms UnitaryCapacity.Filters.size_pos
#check UnitaryCapacity.Filters.definite
#print axioms UnitaryCapacity.Filters.definite
#check UnitaryCapacity.Filters.total
#print axioms UnitaryCapacity.Filters.total
#check UnitaryCapacity.Filters.uniform
#print axioms UnitaryCapacity.Filters.uniform
#check UnitaryCapacity.Filters.criterion
#print axioms UnitaryCapacity.Filters.criterion

-- FiniteDiamond
#check UnitaryCapacity.FiniteDiamond.top
#print axioms UnitaryCapacity.FiniteDiamond.top
#check UnitaryCapacity.FiniteDiamond.nonnegative
#print axioms UnitaryCapacity.FiniteDiamond.nonnegative
#check UnitaryCapacity.FiniteDiamond.controls
#print axioms UnitaryCapacity.FiniteDiamond.controls
#check UnitaryCapacity.FiniteDiamond.fixed
#print axioms UnitaryCapacity.FiniteDiamond.fixed
#check UnitaryCapacity.FiniteDiamond.sandwich
#print axioms UnitaryCapacity.FiniteDiamond.sandwich

-- FiniteGeneration
#check UnitaryCapacity.FiniteGeneration.bound
#print axioms UnitaryCapacity.FiniteGeneration.bound
#check UnitaryCapacity.FiniteGeneration.cutoff
#print axioms UnitaryCapacity.FiniteGeneration.cutoff

-- FiniteList
#check UnitaryCapacity.FiniteList.estimates
#print axioms UnitaryCapacity.FiniteList.estimates

-- FiniteTest
#check UnitaryCapacity.FiniteTest.exact_test
#print axioms UnitaryCapacity.FiniteTest.exact_test
#check UnitaryCapacity.FiniteTest.normalized
#print axioms UnitaryCapacity.FiniteTest.normalized
#check UnitaryCapacity.FiniteTest.bell_bounds
#print axioms UnitaryCapacity.FiniteTest.bell_bounds
#check UnitaryCapacity.FiniteTest.sufficient
#print axioms UnitaryCapacity.FiniteTest.sufficient

-- FourierBlocks
#check UnitaryCapacity.FourierBlocks.LabelMask
#print axioms UnitaryCapacity.FourierBlocks.LabelMask
#check UnitaryCapacity.FourierBlocks.mode
#print axioms UnitaryCapacity.FourierBlocks.mode
#check UnitaryCapacity.FourierBlocks.pack
#print axioms UnitaryCapacity.FourierBlocks.pack
#check UnitaryCapacity.FourierBlocks.response
#print axioms UnitaryCapacity.FourierBlocks.response
#check UnitaryCapacity.FourierBlocks.pair_pack
#print axioms UnitaryCapacity.FourierBlocks.pair_pack
#check UnitaryCapacity.FourierBlocks.pack_psd
#print axioms UnitaryCapacity.FourierBlocks.pack_psd
#check UnitaryCapacity.FourierBlocks.final_rank
#print axioms UnitaryCapacity.FourierBlocks.final_rank
#check UnitaryCapacity.FourierBlocks.final_pack
#print axioms UnitaryCapacity.FourierBlocks.final_pack
#check UnitaryCapacity.FourierBlocks.energy
#print axioms UnitaryCapacity.FourierBlocks.energy
#check UnitaryCapacity.FourierBlocks.transpose_five
#print axioms UnitaryCapacity.FourierBlocks.transpose_five
#check UnitaryCapacity.FourierBlocks.outcome
#print axioms UnitaryCapacity.FourierBlocks.outcome
#check UnitaryCapacity.FourierBlocks.nonneg
#print axioms UnitaryCapacity.FourierBlocks.nonneg

-- Frames
#check UnitaryCapacity.Frames.reconstruct
#print axioms UnitaryCapacity.Frames.reconstruct
#check UnitaryCapacity.Frames.signs
#print axioms UnitaryCapacity.Frames.signs
#check UnitaryCapacity.Frames.ch_sum
#print axioms UnitaryCapacity.Frames.ch_sum
#check UnitaryCapacity.Frames.signs_total
#print axioms UnitaryCapacity.Frames.signs_total
#check UnitaryCapacity.Frames.signs_zero
#print axioms UnitaryCapacity.Frames.signs_zero
#check UnitaryCapacity.Frames.uniform_trace
#print axioms UnitaryCapacity.Frames.uniform_trace
#check UnitaryCapacity.Frames.expanded
#print axioms UnitaryCapacity.Frames.expanded
#check UnitaryCapacity.Frames.jointSigns
#print axioms UnitaryCapacity.Frames.jointSigns
#check UnitaryCapacity.Frames.signs_expand
#print axioms UnitaryCapacity.Frames.signs_expand
#check UnitaryCapacity.Frames.full_card
#print axioms UnitaryCapacity.Frames.full_card
#check UnitaryCapacity.Frames.full_dual
#print axioms UnitaryCapacity.Frames.full_dual
#check UnitaryCapacity.Frames.total_signs
#print axioms UnitaryCapacity.Frames.total_signs
#check UnitaryCapacity.Frames.coeff
#print axioms UnitaryCapacity.Frames.coeff
#check UnitaryCapacity.Frames.size
#print axioms UnitaryCapacity.Frames.size
#check UnitaryCapacity.Frames.outcome
#print axioms UnitaryCapacity.Frames.outcome
#check UnitaryCapacity.Frames.size_pos
#print axioms UnitaryCapacity.Frames.size_pos
#check UnitaryCapacity.Frames.outcome_formula
#print axioms UnitaryCapacity.Frames.outcome_formula
#check UnitaryCapacity.Frames.outcome_nonneg
#print axioms UnitaryCapacity.Frames.outcome_nonneg
#check UnitaryCapacity.Frames.outcome_sum
#print axioms UnitaryCapacity.Frames.outcome_sum
#check UnitaryCapacity.Frames.reconstruct_full
#print axioms UnitaryCapacity.Frames.reconstruct_full
#check UnitaryCapacity.Frames.change_gram
#print axioms UnitaryCapacity.Frames.change_gram
#check UnitaryCapacity.Frames.cylinder
#print axioms UnitaryCapacity.Frames.cylinder
#check UnitaryCapacity.Frames.column
#print axioms UnitaryCapacity.Frames.column
#check UnitaryCapacity.Frames.physical_gram
#print axioms UnitaryCapacity.Frames.physical_gram
#check UnitaryCapacity.Frames.measure
#print axioms UnitaryCapacity.Frames.measure
#check UnitaryCapacity.Frames.allColumns
#print axioms UnitaryCapacity.Frames.allColumns
#check UnitaryCapacity.Frames.columns_gram
#print axioms UnitaryCapacity.Frames.columns_gram
#check UnitaryCapacity.Frames.joint_expansion
#print axioms UnitaryCapacity.Frames.joint_expansion
#check UnitaryCapacity.Frames.measure_pos
#print axioms UnitaryCapacity.Frames.measure_pos
#check UnitaryCapacity.Frames.measure_total
#print axioms UnitaryCapacity.Frames.measure_total
#check UnitaryCapacity.Frames.measure_uniform
#print axioms UnitaryCapacity.Frames.measure_uniform
#check UnitaryCapacity.Frames.inverse_cost
#print axioms UnitaryCapacity.Frames.inverse_cost
#check UnitaryCapacity.Frames.off_line
#print axioms UnitaryCapacity.Frames.off_line
#check UnitaryCapacity.Frames.centre
#print axioms UnitaryCapacity.Frames.centre
#check UnitaryCapacity.Frames.synthesis
#print axioms UnitaryCapacity.Frames.synthesis
#check UnitaryCapacity.Frames.centre_projection
#print axioms UnitaryCapacity.Frames.centre_projection
#check UnitaryCapacity.Frames.local_bound
#print axioms UnitaryCapacity.Frames.local_bound
#check UnitaryCapacity.Frames.finite_criterion
#print axioms UnitaryCapacity.Frames.finite_criterion

-- FullChoi
#check UnitaryCapacity.FullChoi.faithful
#print axioms UnitaryCapacity.FullChoi.faithful
#check UnitaryCapacity.FullChoi.reference
#print axioms UnitaryCapacity.FullChoi.reference
#check UnitaryCapacity.FullChoi.basis
#print axioms UnitaryCapacity.FullChoi.basis
#check UnitaryCapacity.FullChoi.negative
#print axioms UnitaryCapacity.FullChoi.negative
#check UnitaryCapacity.FullChoi.advantage
#print axioms UnitaryCapacity.FullChoi.advantage

-- Gain
#check UnitaryCapacity.Gain.comparison
#print axioms UnitaryCapacity.Gain.comparison
#check UnitaryCapacity.Gain.receiver
#print axioms UnitaryCapacity.Gain.receiver
#check UnitaryCapacity.Gain.input
#print axioms UnitaryCapacity.Gain.input

-- Generation
#check UnitaryCapacity.Generation.normalized
#print axioms UnitaryCapacity.Generation.normalized
#check UnitaryCapacity.Generation.combine
#print axioms UnitaryCapacity.Generation.combine
#check UnitaryCapacity.Generation.pick
#print axioms UnitaryCapacity.Generation.pick
#check UnitaryCapacity.Generation.pure
#print axioms UnitaryCapacity.Generation.pure
#check UnitaryCapacity.Generation.col_overlap
#print axioms UnitaryCapacity.Generation.col_overlap
#check UnitaryCapacity.Generation.received
#print axioms UnitaryCapacity.Generation.received
#check UnitaryCapacity.Generation.overlap_formula
#print axioms UnitaryCapacity.Generation.overlap_formula
#check UnitaryCapacity.Generation.decompose
#print axioms UnitaryCapacity.Generation.decompose
#check UnitaryCapacity.Generation.from_branch
#print axioms UnitaryCapacity.Generation.from_branch
#check UnitaryCapacity.Generation.mixed
#print axioms UnitaryCapacity.Generation.mixed
#check UnitaryCapacity.Generation.exponential
#print axioms UnitaryCapacity.Generation.exponential

-- GenerationCapacity
#check UnitaryCapacity.GenerationCapacity.generates
#print axioms UnitaryCapacity.GenerationCapacity.generates
#check UnitaryCapacity.GenerationCapacity.achievableRate
#print axioms UnitaryCapacity.GenerationCapacity.achievableRate
#check UnitaryCapacity.GenerationCapacity.generationCapacity
#print axioms UnitaryCapacity.GenerationCapacity.generationCapacity
#check UnitaryCapacity.GenerationCapacity.from_encoder
#print axioms UnitaryCapacity.GenerationCapacity.from_encoder
#check UnitaryCapacity.GenerationCapacity.to_encoder
#print axioms UnitaryCapacity.GenerationCapacity.to_encoder
#check UnitaryCapacity.GenerationCapacity.rates
#print axioms UnitaryCapacity.GenerationCapacity.rates
#check UnitaryCapacity.GenerationCapacity.equal
#print axioms UnitaryCapacity.GenerationCapacity.equal

-- Hellinger
#check UnitaryCapacity.Hellinger.scalar
#print axioms UnitaryCapacity.Hellinger.scalar
#check UnitaryCapacity.Hellinger.roots
#print axioms UnitaryCapacity.Hellinger.roots
#check UnitaryCapacity.Hellinger.product
#print axioms UnitaryCapacity.Hellinger.product
#check UnitaryCapacity.Hellinger.trace_bound
#print axioms UnitaryCapacity.Hellinger.trace_bound

-- Heterogeneous
#check UnitaryCapacity.Heterogeneous.exponential
#print axioms UnitaryCapacity.Heterogeneous.exponential
#check UnitaryCapacity.Heterogeneous.product
#print axioms UnitaryCapacity.Heterogeneous.product

-- Hybrid
#check UnitaryCapacity.Hybrid.Transition
#print axioms UnitaryCapacity.Hybrid.Transition
#check UnitaryCapacity.Hybrid.hybrid
#print axioms UnitaryCapacity.Hybrid.hybrid
#check UnitaryCapacity.Hybrid.diff
#print axioms UnitaryCapacity.Hybrid.diff
#check UnitaryCapacity.Hybrid.at_empty
#print axioms UnitaryCapacity.Hybrid.at_empty
#check UnitaryCapacity.Hybrid.at_univ
#print axioms UnitaryCapacity.Hybrid.at_univ
#check UnitaryCapacity.Hybrid.step
#print axioms UnitaryCapacity.Hybrid.step
#check UnitaryCapacity.Hybrid.bound
#print axioms UnitaryCapacity.Hybrid.bound

-- IID
#check UnitaryCapacity.IID.ceiling
#print axioms UnitaryCapacity.IID.ceiling
#check UnitaryCapacity.IID.price
#print axioms UnitaryCapacity.IID.price
#check UnitaryCapacity.IID.reward
#print axioms UnitaryCapacity.IID.reward
#check UnitaryCapacity.IID.limit
#print axioms UnitaryCapacity.IID.limit
#check UnitaryCapacity.IID.finite
#print axioms UnitaryCapacity.IID.finite
#check UnitaryCapacity.IID.diagonal
#print axioms UnitaryCapacity.IID.diagonal
#check UnitaryCapacity.IID.direct
#print axioms UnitaryCapacity.IID.direct
#check UnitaryCapacity.IID.single_letter
#print axioms UnitaryCapacity.IID.single_letter

-- Independent
#check UnitaryCapacity.Independent.log_abs
#print axioms UnitaryCapacity.Independent.log_abs
#check UnitaryCapacity.Independent.receiver
#print axioms UnitaryCapacity.Independent.receiver
#check UnitaryCapacity.Independent.environment
#print axioms UnitaryCapacity.Independent.environment
#check UnitaryCapacity.Independent.selected
#print axioms UnitaryCapacity.Independent.selected

-- IndependentFlips
#check UnitaryCapacity.IndependentFlips.expand
#print axioms UnitaryCapacity.IndependentFlips.expand
#check UnitaryCapacity.IndependentFlips.entropy
#print axioms UnitaryCapacity.IndependentFlips.entropy
#check UnitaryCapacity.IndependentFlips.valid
#print axioms UnitaryCapacity.IndependentFlips.valid
#check UnitaryCapacity.IndependentFlips.formula
#print axioms UnitaryCapacity.IndependentFlips.formula
#check UnitaryCapacity.IndependentFlips.symmetric
#print axioms UnitaryCapacity.IndependentFlips.symmetric

-- InformationBound
#check UnitaryCapacity.InformationBound.entropy_upper
#print axioms UnitaryCapacity.InformationBound.entropy_upper
#check UnitaryCapacity.InformationBound.coherent_bounds
#print axioms UnitaryCapacity.InformationBound.coherent_bounds
#check UnitaryCapacity.InformationBound.information_upper
#print axioms UnitaryCapacity.InformationBound.information_upper
#check UnitaryCapacity.InformationBound.log_dim
#print axioms UnitaryCapacity.InformationBound.log_dim

-- InsertChannel
#check UnitaryCapacity.InsertChannel.with_aux
#print axioms UnitaryCapacity.InsertChannel.with_aux
#check UnitaryCapacity.InsertChannel.Rest
#print axioms UnitaryCapacity.InsertChannel.Rest
#check UnitaryCapacity.InsertChannel.part
#print axioms UnitaryCapacity.InsertChannel.part
#check UnitaryCapacity.InsertChannel.single
#print axioms UnitaryCapacity.InsertChannel.single
#check UnitaryCapacity.InsertChannel.separate
#print axioms UnitaryCapacity.InsertChannel.separate
#check UnitaryCapacity.InsertChannel.order
#print axioms UnitaryCapacity.InsertChannel.order

-- Insertion
#check UnitaryCapacity.Insertion.exchange
#print axioms UnitaryCapacity.Insertion.exchange
#check UnitaryCapacity.Insertion.count
#print axioms UnitaryCapacity.Insertion.count
#check UnitaryCapacity.Insertion.cost_eq
#print axioms UnitaryCapacity.Insertion.cost_eq
#check UnitaryCapacity.Insertion.last_entry
#print axioms UnitaryCapacity.Insertion.last_entry
#check UnitaryCapacity.Insertion.last_form
#print axioms UnitaryCapacity.Insertion.last_form
#check UnitaryCapacity.Insertion.endpoint
#print axioms UnitaryCapacity.Insertion.endpoint

-- Interior
#check UnitaryCapacity.Interior.scalar_top
#print axioms UnitaryCapacity.Interior.scalar_top
#check UnitaryCapacity.Interior.scalar_tail
#print axioms UnitaryCapacity.Interior.scalar_tail
#check UnitaryCapacity.Interior.entropy_small
#print axioms UnitaryCapacity.Interior.entropy_small
set_option pp.proofs true in
#check UnitaryCapacity.Interior.max_eigen
#print axioms UnitaryCapacity.Interior.max_eigen
#check UnitaryCapacity.Interior.ent_nonneg
#print axioms UnitaryCapacity.Interior.ent_nonneg
#check UnitaryCapacity.Interior.rel_uniform
#print axioms UnitaryCapacity.Interior.rel_uniform
#check UnitaryCapacity.Interior.entropy_near
#print axioms UnitaryCapacity.Interior.entropy_near
#check UnitaryCapacity.Interior.purified_norm
#print axioms UnitaryCapacity.Interior.purified_norm
#check UnitaryCapacity.Interior.complementary_small
#print axioms UnitaryCapacity.Interior.complementary_small
#check UnitaryCapacity.Interior.diagonal_peak
#print axioms UnitaryCapacity.Interior.diagonal_peak
#check UnitaryCapacity.Interior.radius_budget
#print axioms UnitaryCapacity.Interior.radius_budget
#check UnitaryCapacity.Interior.close_floor
#print axioms UnitaryCapacity.Interior.close_floor
#check UnitaryCapacity.Interior.floors
#print axioms UnitaryCapacity.Interior.floors
#check UnitaryCapacity.Interior.interior
#print axioms UnitaryCapacity.Interior.interior

-- Isotropic
#check UnitaryCapacity.Isotropic.prob
#print axioms UnitaryCapacity.Isotropic.prob
#check UnitaryCapacity.Isotropic.valid
#print axioms UnitaryCapacity.Isotropic.valid
#check UnitaryCapacity.Isotropic.twirl
#print axioms UnitaryCapacity.Isotropic.twirl
#check UnitaryCapacity.Isotropic.channel
#print axioms UnitaryCapacity.Isotropic.channel

-- Leaves0
#check UnitaryCapacity.Pauli.first_leaf
#print axioms UnitaryCapacity.Pauli.first_leaf
#check UnitaryCapacity.Pauli.leaf_0_1_0
#print axioms UnitaryCapacity.Pauli.leaf_0_1_0
#check UnitaryCapacity.Pauli.leaf_0_1_1
#print axioms UnitaryCapacity.Pauli.leaf_0_1_1
#check UnitaryCapacity.Pauli.leaf_0_2_0
#print axioms UnitaryCapacity.Pauli.leaf_0_2_0
#check UnitaryCapacity.Pauli.leaf_0_2_1
#print axioms UnitaryCapacity.Pauli.leaf_0_2_1
#check UnitaryCapacity.Pauli.leaf_0_3_0
#print axioms UnitaryCapacity.Pauli.leaf_0_3_0
#check UnitaryCapacity.Pauli.leaf_0_4_0
#print axioms UnitaryCapacity.Pauli.leaf_0_4_0
#check UnitaryCapacity.Pauli.leaf_0_4_1
#print axioms UnitaryCapacity.Pauli.leaf_0_4_1
#check UnitaryCapacity.Pauli.leaf_0_5_0
#print axioms UnitaryCapacity.Pauli.leaf_0_5_0
#check UnitaryCapacity.Pauli.leaf_0_6_0
#print axioms UnitaryCapacity.Pauli.leaf_0_6_0
#check UnitaryCapacity.Pauli.leaf_0_7_0
#print axioms UnitaryCapacity.Pauli.leaf_0_7_0
#check UnitaryCapacity.Pauli.range0
#print axioms UnitaryCapacity.Pauli.range0

-- Leaves1
#check UnitaryCapacity.Pauli.leaf_1_0_0
#print axioms UnitaryCapacity.Pauli.leaf_1_0_0
#check UnitaryCapacity.Pauli.leaf_1_1_0
#print axioms UnitaryCapacity.Pauli.leaf_1_1_0
#check UnitaryCapacity.Pauli.leaf_1_1_1
#print axioms UnitaryCapacity.Pauli.leaf_1_1_1
#check UnitaryCapacity.Pauli.leaf_1_1_2
#print axioms UnitaryCapacity.Pauli.leaf_1_1_2
#check UnitaryCapacity.Pauli.leaf_1_2_0
#print axioms UnitaryCapacity.Pauli.leaf_1_2_0
#check UnitaryCapacity.Pauli.leaf_1_2_1
#print axioms UnitaryCapacity.Pauli.leaf_1_2_1
#check UnitaryCapacity.Pauli.leaf_1_2_2
#print axioms UnitaryCapacity.Pauli.leaf_1_2_2
#check UnitaryCapacity.Pauli.leaf_1_3_0
#print axioms UnitaryCapacity.Pauli.leaf_1_3_0
#check UnitaryCapacity.Pauli.leaf_1_4_0
#print axioms UnitaryCapacity.Pauli.leaf_1_4_0
#check UnitaryCapacity.Pauli.leaf_1_4_1
#print axioms UnitaryCapacity.Pauli.leaf_1_4_1
#check UnitaryCapacity.Pauli.leaf_1_4_2
#print axioms UnitaryCapacity.Pauli.leaf_1_4_2
#check UnitaryCapacity.Pauli.leaf_1_5_0
#print axioms UnitaryCapacity.Pauli.leaf_1_5_0
#check UnitaryCapacity.Pauli.leaf_1_6_0
#print axioms UnitaryCapacity.Pauli.leaf_1_6_0
#check UnitaryCapacity.Pauli.leaf_1_7_0
#print axioms UnitaryCapacity.Pauli.leaf_1_7_0
#check UnitaryCapacity.Pauli.range1
#print axioms UnitaryCapacity.Pauli.range1

-- Leaves2
#check UnitaryCapacity.Pauli.leaf_2_0_0
#print axioms UnitaryCapacity.Pauli.leaf_2_0_0
#check UnitaryCapacity.Pauli.leaf_2_1_0
#print axioms UnitaryCapacity.Pauli.leaf_2_1_0
#check UnitaryCapacity.Pauli.leaf_2_2_0
#print axioms UnitaryCapacity.Pauli.leaf_2_2_0
#check UnitaryCapacity.Pauli.leaf_2_3_0
#print axioms UnitaryCapacity.Pauli.leaf_2_3_0
#check UnitaryCapacity.Pauli.leaf_2_4_0
#print axioms UnitaryCapacity.Pauli.leaf_2_4_0
#check UnitaryCapacity.Pauli.leaf_2_5_0
#print axioms UnitaryCapacity.Pauli.leaf_2_5_0
#check UnitaryCapacity.Pauli.leaf_2_6_0
#print axioms UnitaryCapacity.Pauli.leaf_2_6_0
#check UnitaryCapacity.Pauli.leaf_2_7_0
#print axioms UnitaryCapacity.Pauli.leaf_2_7_0
#check UnitaryCapacity.Pauli.range2
#print axioms UnitaryCapacity.Pauli.range2

-- Leaves3
#check UnitaryCapacity.Pauli.leaf_3_0_0
#print axioms UnitaryCapacity.Pauli.leaf_3_0_0
#check UnitaryCapacity.Pauli.leaf_3_1_0
#print axioms UnitaryCapacity.Pauli.leaf_3_1_0
#check UnitaryCapacity.Pauli.leaf_3_2_0
#print axioms UnitaryCapacity.Pauli.leaf_3_2_0
#check UnitaryCapacity.Pauli.leaf_3_3_0
#print axioms UnitaryCapacity.Pauli.leaf_3_3_0
#check UnitaryCapacity.Pauli.leaf_3_4_0
#print axioms UnitaryCapacity.Pauli.leaf_3_4_0
#check UnitaryCapacity.Pauli.leaf_3_5_0
#print axioms UnitaryCapacity.Pauli.leaf_3_5_0
#check UnitaryCapacity.Pauli.leaf_3_6_0
#print axioms UnitaryCapacity.Pauli.leaf_3_6_0
#check UnitaryCapacity.Pauli.leaf_3_7_0
#print axioms UnitaryCapacity.Pauli.leaf_3_7_0
#check UnitaryCapacity.Pauli.range3
#print axioms UnitaryCapacity.Pauli.range3

-- Levels
#check UnitaryCapacity.Levels.count
#print axioms UnitaryCapacity.Levels.count
#check UnitaryCapacity.Levels.partition
#print axioms UnitaryCapacity.Levels.partition
#check UnitaryCapacity.Levels.boundaries
#print axioms UnitaryCapacity.Levels.boundaries

-- Local
#check UnitaryCapacity.Local.pair
#print axioms UnitaryCapacity.Local.pair
#check UnitaryCapacity.Local.slice
#print axioms UnitaryCapacity.Local.slice
#check UnitaryCapacity.Local.integrate
#print axioms UnitaryCapacity.Local.integrate
#check UnitaryCapacity.Local.mean
#print axioms UnitaryCapacity.Local.mean
#check UnitaryCapacity.Local.test
#print axioms UnitaryCapacity.Local.test
#check UnitaryCapacity.Local.cost
#print axioms UnitaryCapacity.Local.cost
#check UnitaryCapacity.Local.terminal
#print axioms UnitaryCapacity.Local.terminal
#check UnitaryCapacity.Local.pair_tensor
#print axioms UnitaryCapacity.Local.pair_tensor
#check UnitaryCapacity.Local.pair_rank
#print axioms UnitaryCapacity.Local.pair_rank
#check UnitaryCapacity.Local.pair_sum
#print axioms UnitaryCapacity.Local.pair_sum
#check UnitaryCapacity.Local.terminal_psd
#print axioms UnitaryCapacity.Local.terminal_psd
#check UnitaryCapacity.Local.terminal_pair
#print axioms UnitaryCapacity.Local.terminal_pair
#check UnitaryCapacity.Local.transport_psd
#print axioms UnitaryCapacity.Local.transport_psd
#check UnitaryCapacity.Local.tensor_weight
#print axioms UnitaryCapacity.Local.tensor_weight

-- LocalCapacity
#check UnitaryCapacity.LocalCapacity.exponential
#print axioms UnitaryCapacity.LocalCapacity.exponential
#check UnitaryCapacity.LocalCapacity.identify
#print axioms UnitaryCapacity.LocalCapacity.identify
#check UnitaryCapacity.LocalCapacity.compound
#print axioms UnitaryCapacity.LocalCapacity.compound
#check UnitaryCapacity.LocalCapacity.product
#print axioms UnitaryCapacity.LocalCapacity.product

-- LocalProducts
#check UnitaryCapacity.LocalProducts.comparison
#print axioms UnitaryCapacity.LocalProducts.comparison
#check UnitaryCapacity.LocalProducts.optimal
#print axioms UnitaryCapacity.LocalProducts.optimal
#check UnitaryCapacity.LocalProducts.optimized
#print axioms UnitaryCapacity.LocalProducts.optimized

-- MapBounds
#check UnitaryCapacity.MapBounds.overlap
#print axioms UnitaryCapacity.MapBounds.overlap
#check UnitaryCapacity.MapBounds.single
#print axioms UnitaryCapacity.MapBounds.single
#check UnitaryCapacity.MapBounds.powers
#print axioms UnitaryCapacity.MapBounds.powers

-- Mass
#check UnitaryCapacity.Mass.output
#print axioms UnitaryCapacity.Mass.output
#check UnitaryCapacity.Mass.output_pos
#print axioms UnitaryCapacity.Mass.output_pos
#check UnitaryCapacity.Mass.output_trace
#print axioms UnitaryCapacity.Mass.output_trace
#check UnitaryCapacity.Mass.trace_hs
#print axioms UnitaryCapacity.Mass.trace_hs
#check UnitaryCapacity.Mass.mass_le
#print axioms UnitaryCapacity.Mass.mass_le
#check UnitaryCapacity.Mass.pairs
#print axioms UnitaryCapacity.Mass.pairs
#check UnitaryCapacity.Mass.energy_le
#print axioms UnitaryCapacity.Mass.energy_le

-- Measurement
#check UnitaryCapacity.Measurement.bridge
#print axioms UnitaryCapacity.Measurement.bridge
#check UnitaryCapacity.Measurement.score
#print axioms UnitaryCapacity.Measurement.score
#check UnitaryCapacity.Measurement.curve
#print axioms UnitaryCapacity.Measurement.curve
#check UnitaryCapacity.Measurement.divergence
#print axioms UnitaryCapacity.Measurement.divergence
#check UnitaryCapacity.Measurement.bridge_pos
#print axioms UnitaryCapacity.Measurement.bridge_pos
#check UnitaryCapacity.Measurement.scalar_cont
#print axioms UnitaryCapacity.Measurement.scalar_cont
#check UnitaryCapacity.Measurement.scalar_deriv
#print axioms UnitaryCapacity.Measurement.scalar_deriv
#check UnitaryCapacity.Measurement.curve_cont
#print axioms UnitaryCapacity.Measurement.curve_cont
#check UnitaryCapacity.Measurement.curve_deriv
#print axioms UnitaryCapacity.Measurement.curve_deriv
#check UnitaryCapacity.Measurement.integrate_score
#print axioms UnitaryCapacity.Measurement.integrate_score
#check UnitaryCapacity.Measurement.cross_trace
#print axioms UnitaryCapacity.Measurement.cross_trace
#check UnitaryCapacity.Measurement.cross_linear
#print axioms UnitaryCapacity.Measurement.cross_linear
#check UnitaryCapacity.Measurement.real_square
#print axioms UnitaryCapacity.Measurement.real_square
#check UnitaryCapacity.Measurement.cross_square
#print axioms UnitaryCapacity.Measurement.cross_square
#check UnitaryCapacity.Measurement.cross_square'
#print axioms UnitaryCapacity.Measurement.cross_square'
#check UnitaryCapacity.Measurement.cross_function
#print axioms UnitaryCapacity.Measurement.cross_function
#check UnitaryCapacity.Measurement.total_overlap
#print axioms UnitaryCapacity.Measurement.total_overlap
#check UnitaryCapacity.Measurement.spectral_rel
#print axioms UnitaryCapacity.Measurement.spectral_rel
#check UnitaryCapacity.Measurement.optimize
#print axioms UnitaryCapacity.Measurement.optimize
#check UnitaryCapacity.Measurement.resolvent_bound
#print axioms UnitaryCapacity.Measurement.resolvent_bound
#check UnitaryCapacity.Measurement.outcome
#print axioms UnitaryCapacity.Measurement.outcome
#check UnitaryCapacity.Measurement.outcome_avg
#print axioms UnitaryCapacity.Measurement.outcome_avg
#check UnitaryCapacity.Measurement.outcome_sum
#print axioms UnitaryCapacity.Measurement.outcome_sum
#check UnitaryCapacity.Measurement.pullback
#print axioms UnitaryCapacity.Measurement.pullback
#check UnitaryCapacity.Measurement.data_processing
#print axioms UnitaryCapacity.Measurement.data_processing
#check UnitaryCapacity.Measurement.log_minor
#print axioms UnitaryCapacity.Measurement.log_minor
#check UnitaryCapacity.Measurement.gibbs
#print axioms UnitaryCapacity.Measurement.gibbs
#check UnitaryCapacity.Measurement.log_weight
#print axioms UnitaryCapacity.Measurement.log_weight

-- MetricControl
#check UnitaryCapacity.MetricControl.op_le
#print axioms UnitaryCapacity.MetricControl.op_le
#check UnitaryCapacity.MetricControl.control
#print axioms UnitaryCapacity.MetricControl.control
#check UnitaryCapacity.MetricControl.continuous
#print axioms UnitaryCapacity.MetricControl.continuous

-- Minimizer
#check UnitaryCapacity.Minimizer.eliminate_eq
#print axioms UnitaryCapacity.Minimizer.eliminate_eq
#check UnitaryCapacity.Minimizer.entry
#print axioms UnitaryCapacity.Minimizer.entry
#check UnitaryCapacity.Minimizer.correction
#print axioms UnitaryCapacity.Minimizer.correction
#check UnitaryCapacity.Minimizer.target
#print axioms UnitaryCapacity.Minimizer.target
#check UnitaryCapacity.Minimizer.point
#print axioms UnitaryCapacity.Minimizer.point
#check UnitaryCapacity.Minimizer.selected
#print axioms UnitaryCapacity.Minimizer.selected
#check UnitaryCapacity.Minimizer.marked
#print axioms UnitaryCapacity.Minimizer.marked
#check UnitaryCapacity.Minimizer.marked'
#print axioms UnitaryCapacity.Minimizer.marked'
#check UnitaryCapacity.Minimizer.vanishes
#print axioms UnitaryCapacity.Minimizer.vanishes
#check UnitaryCapacity.Minimizer.inverse
#print axioms UnitaryCapacity.Minimizer.inverse
#check UnitaryCapacity.Minimizer.support_cost
#print axioms UnitaryCapacity.Minimizer.support_cost

-- Minorant
#check UnitaryCapacity.Minorant.split
#print axioms UnitaryCapacity.Minorant.split
#check UnitaryCapacity.Minorant.scale
#print axioms UnitaryCapacity.Minorant.scale
#check UnitaryCapacity.Minorant.product
#print axioms UnitaryCapacity.Minorant.product

-- Mixed
#check UnitaryCapacity.Mixed.join
#print axioms UnitaryCapacity.Mixed.join
#check UnitaryCapacity.Mixed.finiteJoin
#print axioms UnitaryCapacity.Mixed.finiteJoin
#check UnitaryCapacity.Mixed.decideJoin
#print axioms UnitaryCapacity.Mixed.decideJoin
#check UnitaryCapacity.Mixed.inhabitedJoin
#print axioms UnitaryCapacity.Mixed.inhabitedJoin
#check UnitaryCapacity.Mixed.Space
#print axioms UnitaryCapacity.Mixed.Space
#check UnitaryCapacity.Mixed.Errors
#print axioms UnitaryCapacity.Mixed.Errors
#check UnitaryCapacity.Mixed.family
#print axioms UnitaryCapacity.Mixed.family
#check UnitaryCapacity.Mixed.rate
#print axioms UnitaryCapacity.Mixed.rate
#check UnitaryCapacity.Mixed.supply
#print axioms UnitaryCapacity.Mixed.supply
#check UnitaryCapacity.Mixed.exact_capacity
#print axioms UnitaryCapacity.Mixed.exact_capacity

-- MixedGain
#check UnitaryCapacity.MixedGain.residual
#print axioms UnitaryCapacity.MixedGain.residual
#check UnitaryCapacity.MixedGain.estimates
#print axioms UnitaryCapacity.MixedGain.estimates

-- Mixture
#check UnitaryCapacity.Mixture.schwarz
#print axioms UnitaryCapacity.Mixture.schwarz
#check UnitaryCapacity.Mixture.contraction
#print axioms UnitaryCapacity.Mixture.contraction
#check UnitaryCapacity.Mixture.mix
#print axioms UnitaryCapacity.Mixture.mix
#check UnitaryCapacity.Mixture.dual_formula
#print axioms UnitaryCapacity.Mixture.dual_formula
#check UnitaryCapacity.Mixture.receiver
#print axioms UnitaryCapacity.Mixture.receiver
#check UnitaryCapacity.Mixture.preserves
#print axioms UnitaryCapacity.Mixture.preserves
#check UnitaryCapacity.Mixture.unamplified
#print axioms UnitaryCapacity.Mixture.unamplified
#check UnitaryCapacity.Mixture.diamond
#print axioms UnitaryCapacity.Mixture.diamond

-- MixtureCapacity
#check UnitaryCapacity.MixtureCapacity.exact_mixture
#print axioms UnitaryCapacity.MixtureCapacity.exact_mixture

-- Moments
#check UnitaryCapacity.Moments.entry
#print axioms UnitaryCapacity.Moments.entry
#check UnitaryCapacity.Moments.moment
#print axioms UnitaryCapacity.Moments.moment
#check UnitaryCapacity.Moments.moment_apply
#print axioms UnitaryCapacity.Moments.moment_apply
#check UnitaryCapacity.Moments.observed_nonneg
#print axioms UnitaryCapacity.Moments.observed_nonneg
#check UnitaryCapacity.Moments.rows
#print axioms UnitaryCapacity.Moments.rows
#check UnitaryCapacity.Moments.cols
#print axioms UnitaryCapacity.Moments.cols
#check UnitaryCapacity.Moments.spectral_pair
#print axioms UnitaryCapacity.Moments.spectral_pair
#check UnitaryCapacity.Moments.neutral
#print axioms UnitaryCapacity.Moments.neutral
#check UnitaryCapacity.Moments.moment_tensor
#print axioms UnitaryCapacity.Moments.moment_tensor
#check UnitaryCapacity.Moments.moment_correlated
#print axioms UnitaryCapacity.Moments.moment_correlated

-- NearTies
#check UnitaryCapacity.NearTies.parity_gap
#print axioms UnitaryCapacity.NearTies.parity_gap

-- Noiseless
#check UnitaryCapacity.Noiseless.include_space
#print axioms UnitaryCapacity.Noiseless.include_space
#check UnitaryCapacity.Noiseless.attain
#print axioms UnitaryCapacity.Noiseless.attain
#check UnitaryCapacity.Noiseless.powers
#print axioms UnitaryCapacity.Noiseless.powers
#check UnitaryCapacity.Noiseless.capacity_eq
#print axioms UnitaryCapacity.Noiseless.capacity_eq

-- NoiseMixture
#check UnitaryCapacity.NoiseMixture.transfer
#print axioms UnitaryCapacity.NoiseMixture.transfer
#check UnitaryCapacity.NoiseMixture.distance
#print axioms UnitaryCapacity.NoiseMixture.distance
#check UnitaryCapacity.NoiseMixture.mono
#print axioms UnitaryCapacity.NoiseMixture.mono

-- Nondegradable
#check UnitaryCapacity.Nondegradable.eigen
#print axioms UnitaryCapacity.Nondegradable.eigen
#check UnitaryCapacity.Nondegradable.pure_axis
#print axioms UnitaryCapacity.Nondegradable.pure_axis
#check UnitaryCapacity.Nondegradable.preimage
#print axioms UnitaryCapacity.Nondegradable.preimage
#check UnitaryCapacity.Nondegradable.diag
#print axioms UnitaryCapacity.Nondegradable.diag
#check UnitaryCapacity.Nondegradable.off
#print axioms UnitaryCapacity.Nondegradable.off
#check UnitaryCapacity.Nondegradable.strict
#print axioms UnitaryCapacity.Nondegradable.strict
#check UnitaryCapacity.Nondegradable.bad_corner
#print axioms UnitaryCapacity.Nondegradable.bad_corner
#check UnitaryCapacity.Nondegradable.obstruction
#print axioms UnitaryCapacity.Nondegradable.obstruction

-- OneShot
#check UnitaryCapacity.OneShot.payoff
#print axioms UnitaryCapacity.OneShot.payoff
#check UnitaryCapacity.OneShot.selected
#print axioms UnitaryCapacity.OneShot.selected
#check UnitaryCapacity.OneShot.code
#print axioms UnitaryCapacity.OneShot.code

-- Operational
#check UnitaryCapacity.Operational.feasible
#print axioms UnitaryCapacity.Operational.feasible
#check UnitaryCapacity.Operational.achievable
#print axioms UnitaryCapacity.Operational.achievable
#check UnitaryCapacity.Operational.capacity
#print axioms UnitaryCapacity.Operational.capacity
#check UnitaryCapacity.Operational.reindex
#print axioms UnitaryCapacity.Operational.reindex
#check UnitaryCapacity.Operational.exp_decay
#print axioms UnitaryCapacity.Operational.exp_decay
#check UnitaryCapacity.Operational.achievable_le
#print axioms UnitaryCapacity.Operational.achievable_le
#check UnitaryCapacity.Operational.equality_of_rates
#print axioms UnitaryCapacity.Operational.equality_of_rates
#check UnitaryCapacity.Operational.unit_feasible
#print axioms UnitaryCapacity.Operational.unit_feasible
#check UnitaryCapacity.Operational.zero_achievable
#print axioms UnitaryCapacity.Operational.zero_achievable
#check UnitaryCapacity.Operational.feasible_aligned
#print axioms UnitaryCapacity.Operational.feasible_aligned
#check UnitaryCapacity.Operational.powers_aligned
#print axioms UnitaryCapacity.Operational.powers_aligned
#check UnitaryCapacity.Operational.achievable_aligned
#print axioms UnitaryCapacity.Operational.achievable_aligned

-- OperatorCriterion
#check UnitaryCapacity.OperatorCriterion.environment
#print axioms UnitaryCapacity.OperatorCriterion.environment
#check UnitaryCapacity.OperatorCriterion.comparison
#print axioms UnitaryCapacity.OperatorCriterion.comparison

-- Operators
#check UnitaryCapacity.Operators.trace_real
#print axioms UnitaryCapacity.Operators.trace_real
#check UnitaryCapacity.Operators.trace_mul_nonneg
#print axioms UnitaryCapacity.Operators.trace_mul_nonneg
#check UnitaryCapacity.Operators.square_trace_mono
#print axioms UnitaryCapacity.Operators.square_trace_mono
#check UnitaryCapacity.Operators.hsSq
#print axioms UnitaryCapacity.Operators.hsSq
#check UnitaryCapacity.Operators.hsSq_nonneg
#print axioms UnitaryCapacity.Operators.hsSq_nonneg
#check UnitaryCapacity.Operators.hsSq_entries
#print axioms UnitaryCapacity.Operators.hsSq_entries
#check UnitaryCapacity.Operators.hsGram
#print axioms UnitaryCapacity.Operators.hsGram
#check UnitaryCapacity.Operators.hsGram_hermitian
#print axioms UnitaryCapacity.Operators.hsGram_hermitian
#check UnitaryCapacity.Operators.hsGram_form
#print axioms UnitaryCapacity.Operators.hsGram_form
#check UnitaryCapacity.Operators.hsGram_psd
#print axioms UnitaryCapacity.Operators.hsGram_psd
#check UnitaryCapacity.Operators.tensor
#print axioms UnitaryCapacity.Operators.tensor
#check UnitaryCapacity.Operators.tensor_conj
#print axioms UnitaryCapacity.Operators.tensor_conj
#check UnitaryCapacity.Operators.tensor_mul
#print axioms UnitaryCapacity.Operators.tensor_mul
#check UnitaryCapacity.Operators.tensor_trace
#print axioms UnitaryCapacity.Operators.tensor_trace
#check UnitaryCapacity.Operators.tensor_psd
#print axioms UnitaryCapacity.Operators.tensor_psd
#check UnitaryCapacity.Operators.tensor_self
#print axioms UnitaryCapacity.Operators.tensor_self
#check UnitaryCapacity.Operators.tensor_hs
#print axioms UnitaryCapacity.Operators.tensor_hs
#check UnitaryCapacity.Operators.trace_order
#print axioms UnitaryCapacity.Operators.trace_order
#check UnitaryCapacity.Operators.polarized_order
#print axioms UnitaryCapacity.Operators.polarized_order
#check UnitaryCapacity.Operators.trace_polarized_le
#print axioms UnitaryCapacity.Operators.trace_polarized_le
#check UnitaryCapacity.Operators.avg
#print axioms UnitaryCapacity.Operators.avg
#check UnitaryCapacity.Operators.avg_pos
#print axioms UnitaryCapacity.Operators.avg_pos
#check UnitaryCapacity.Operators.avg_strict
#print axioms UnitaryCapacity.Operators.avg_strict
#check UnitaryCapacity.Operators.variance
#print axioms UnitaryCapacity.Operators.variance
#check UnitaryCapacity.Operators.kadison
#print axioms UnitaryCapacity.Operators.kadison
#check UnitaryCapacity.Operators.inverse_jensen
#print axioms UnitaryCapacity.Operators.inverse_jensen
#check UnitaryCapacity.Operators.receiver_cost
#print axioms UnitaryCapacity.Operators.receiver_cost
#check UnitaryCapacity.Operators.hs_symm
#print axioms UnitaryCapacity.Operators.hs_symm
#check UnitaryCapacity.Operators.quadratic_bound
#print axioms UnitaryCapacity.Operators.quadratic_bound
#check UnitaryCapacity.Operators.hs_cauchy
#print axioms UnitaryCapacity.Operators.hs_cauchy
#check UnitaryCapacity.Operators.hs_gram_sum
#print axioms UnitaryCapacity.Operators.hs_gram_sum
#check UnitaryCapacity.Operators.tensor_smul
#print axioms UnitaryCapacity.Operators.tensor_smul
#check UnitaryCapacity.Operators.tensor_sum
#print axioms UnitaryCapacity.Operators.tensor_sum
#check UnitaryCapacity.Operators.tensor_one
#print axioms UnitaryCapacity.Operators.tensor_one
#check UnitaryCapacity.Operators.tensor_diag
#print axioms UnitaryCapacity.Operators.tensor_diag

-- Optimization
#check UnitaryCapacity.Optimization.states
#print axioms UnitaryCapacity.Optimization.states
#check UnitaryCapacity.Optimization.uniform
#print axioms UnitaryCapacity.Optimization.uniform
#check UnitaryCapacity.Optimization.uniform_mem
#print axioms UnitaryCapacity.Optimization.uniform_mem
#check UnitaryCapacity.Optimization.compact_states
#print axioms UnitaryCapacity.Optimization.compact_states
#check UnitaryCapacity.Optimization.entropy_cfc
#print axioms UnitaryCapacity.Optimization.entropy_cfc
#check UnitaryCapacity.Optimization.entropy_continuous
#print axioms UnitaryCapacity.Optimization.entropy_continuous
#check UnitaryCapacity.Optimization.coherent_continuous
#print axioms UnitaryCapacity.Optimization.coherent_continuous
#check UnitaryCapacity.Optimization.exists_maximum
#print axioms UnitaryCapacity.Optimization.exists_maximum

-- OutputUnitary
#check UnitaryCapacity.OutputUnitary.compose
#print axioms UnitaryCapacity.OutputUnitary.compose
#check UnitaryCapacity.OutputUnitary.supply
#print axioms UnitaryCapacity.OutputUnitary.supply

-- Packing
#check UnitaryCapacity.Packing.price
#print axioms UnitaryCapacity.Packing.price
#check UnitaryCapacity.Packing.feat
#print axioms UnitaryCapacity.Packing.feat
#check UnitaryCapacity.Packing.local_identity
#print axioms UnitaryCapacity.Packing.local_identity
#check UnitaryCapacity.Packing.price_pos
#print axioms UnitaryCapacity.Packing.price_pos
#check UnitaryCapacity.Packing.wt
#print axioms UnitaryCapacity.Packing.wt
#check UnitaryCapacity.Packing.feature
#print axioms UnitaryCapacity.Packing.feature
#check UnitaryCapacity.Packing.expand
#print axioms UnitaryCapacity.Packing.expand
#check UnitaryCapacity.Packing.eliminate
#print axioms UnitaryCapacity.Packing.eliminate
#check UnitaryCapacity.Packing.singleton_lower
#print axioms UnitaryCapacity.Packing.singleton_lower
#check UnitaryCapacity.Packing.mark₀
#print axioms UnitaryCapacity.Packing.mark₀
#check UnitaryCapacity.Packing.mark₁
#print axioms UnitaryCapacity.Packing.mark₁
#check UnitaryCapacity.Packing.Picks
#print axioms UnitaryCapacity.Packing.Picks
#check UnitaryCapacity.Packing.pick
#print axioms UnitaryCapacity.Packing.pick
#check UnitaryCapacity.Packing.mark₀_inj
#print axioms UnitaryCapacity.Packing.mark₀_inj
#check UnitaryCapacity.Packing.pick_inj
#print axioms UnitaryCapacity.Packing.pick_inj
#check UnitaryCapacity.Packing.wt₀
#print axioms UnitaryCapacity.Packing.wt₀
#check UnitaryCapacity.Packing.wt₁
#print axioms UnitaryCapacity.Packing.wt₁
#check UnitaryCapacity.Packing.picked_cost
#print axioms UnitaryCapacity.Packing.picked_cost
#check UnitaryCapacity.Packing.budget
#print axioms UnitaryCapacity.Packing.budget
#check UnitaryCapacity.Packing.mass
#print axioms UnitaryCapacity.Packing.mass
#check UnitaryCapacity.Packing.budget_lower
#print axioms UnitaryCapacity.Packing.budget_lower
#check UnitaryCapacity.Packing.recover
#print axioms UnitaryCapacity.Packing.recover
#check UnitaryCapacity.Packing.first
#print axioms UnitaryCapacity.Packing.first
#check UnitaryCapacity.Packing.first_recover
#print axioms UnitaryCapacity.Packing.first_recover
set_option pp.proofs true in
#check UnitaryCapacity.Packing.sum_other
#print axioms UnitaryCapacity.Packing.sum_other
#check UnitaryCapacity.Packing.pack
#print axioms UnitaryCapacity.Packing.pack
#check UnitaryCapacity.Packing.ch
#print axioms UnitaryCapacity.Packing.ch
#check UnitaryCapacity.Packing.localMoment
#print axioms UnitaryCapacity.Packing.localMoment
#check UnitaryCapacity.Packing.moment
#print axioms UnitaryCapacity.Packing.moment
#check UnitaryCapacity.Packing.local_table
#print axioms UnitaryCapacity.Packing.local_table
#check UnitaryCapacity.Packing.ch_prod
#print axioms UnitaryCapacity.Packing.ch_prod
#check UnitaryCapacity.Packing.moment_avg
#print axioms UnitaryCapacity.Packing.moment_avg
#check UnitaryCapacity.Packing.moment₀
#print axioms UnitaryCapacity.Packing.moment₀
#check UnitaryCapacity.Packing.moment₀_empty
#print axioms UnitaryCapacity.Packing.moment₀_empty
#check UnitaryCapacity.Packing.moment₀_single
#print axioms UnitaryCapacity.Packing.moment₀_single
#check UnitaryCapacity.Packing.moment₁
#print axioms UnitaryCapacity.Packing.moment₁
#check UnitaryCapacity.Packing.recover_moment
#print axioms UnitaryCapacity.Packing.recover_moment
#check UnitaryCapacity.Packing.form
#print axioms UnitaryCapacity.Packing.form
#check UnitaryCapacity.Packing.form_eq
#print axioms UnitaryCapacity.Packing.form_eq
#check UnitaryCapacity.Packing.le_of_form
#print axioms UnitaryCapacity.Packing.le_of_form
#check UnitaryCapacity.Packing.form_le
#print axioms UnitaryCapacity.Packing.form_le
#check UnitaryCapacity.Packing.gram
#print axioms UnitaryCapacity.Packing.gram
#check UnitaryCapacity.Packing.gram_psd
#print axioms UnitaryCapacity.Packing.gram_psd
#check UnitaryCapacity.Packing.gram_form
#print axioms UnitaryCapacity.Packing.gram_form
#check UnitaryCapacity.Packing.gram_entries
#print axioms UnitaryCapacity.Packing.gram_entries
#check UnitaryCapacity.Packing.gram_diag
#print axioms UnitaryCapacity.Packing.gram_diag
#check UnitaryCapacity.Packing.gram_cost
#print axioms UnitaryCapacity.Packing.gram_cost
#check UnitaryCapacity.Packing.rows
#print axioms UnitaryCapacity.Packing.rows
#check UnitaryCapacity.Packing.push
#print axioms UnitaryCapacity.Packing.push
#check UnitaryCapacity.Packing.moments
#print axioms UnitaryCapacity.Packing.moments
#check UnitaryCapacity.Packing.recover_sum
#print axioms UnitaryCapacity.Packing.recover_sum
#check UnitaryCapacity.Packing.recover_push
#print axioms UnitaryCapacity.Packing.recover_push
#check UnitaryCapacity.Packing.classicalGram
#print axioms UnitaryCapacity.Packing.classicalGram
#check UnitaryCapacity.Packing.classical_psd
#print axioms UnitaryCapacity.Packing.classical_psd
#check UnitaryCapacity.Packing.compare
#print axioms UnitaryCapacity.Packing.compare
#check UnitaryCapacity.Packing.localLaw
#print axioms UnitaryCapacity.Packing.localLaw
#check UnitaryCapacity.Packing.classical_entries
#print axioms UnitaryCapacity.Packing.classical_entries
#check UnitaryCapacity.Packing.had_mono
#print axioms UnitaryCapacity.Packing.had_mono
#check UnitaryCapacity.Packing.prod_mono
#print axioms UnitaryCapacity.Packing.prod_mono
#check UnitaryCapacity.Packing.pull_mono
#print axioms UnitaryCapacity.Packing.pull_mono
#check UnitaryCapacity.Packing.sum_pairs
#print axioms UnitaryCapacity.Packing.sum_pairs
#check UnitaryCapacity.Packing.mix
#print axioms UnitaryCapacity.Packing.mix
#check UnitaryCapacity.Packing.mix_entry
#print axioms UnitaryCapacity.Packing.mix_entry
#check UnitaryCapacity.Packing.mix_vec
#print axioms UnitaryCapacity.Packing.mix_vec
#check UnitaryCapacity.Packing.Cube
#print axioms UnitaryCapacity.Packing.Cube
#check UnitaryCapacity.Packing.Rows
#print axioms UnitaryCapacity.Packing.Rows
#check UnitaryCapacity.Packing.Basis
#print axioms UnitaryCapacity.Packing.Basis
#check UnitaryCapacity.Packing.Pair
#print axioms UnitaryCapacity.Packing.Pair
#check UnitaryCapacity.Packing.flatten
#print axioms UnitaryCapacity.Packing.flatten
#check UnitaryCapacity.Packing.signLaw
#print axioms UnitaryCapacity.Packing.signLaw
#check UnitaryCapacity.Packing.factor
#print axioms UnitaryCapacity.Packing.factor
#check UnitaryCapacity.Packing.block
#print axioms UnitaryCapacity.Packing.block
#check UnitaryCapacity.Packing.block_classical
#print axioms UnitaryCapacity.Packing.block_classical
#check UnitaryCapacity.Packing.block_mono
#print axioms UnitaryCapacity.Packing.block_mono
#check UnitaryCapacity.Packing.sign_comparison
#print axioms UnitaryCapacity.Packing.sign_comparison
#check UnitaryCapacity.Packing.transfer
#print axioms UnitaryCapacity.Packing.transfer

-- Pairing
#check UnitaryCapacity.Pairing.regroup
#print axioms UnitaryCapacity.Pairing.regroup
#check UnitaryCapacity.Pairing.expand
#print axioms UnitaryCapacity.Pairing.expand
#check UnitaryCapacity.Pairing.trace_eval
#print axioms UnitaryCapacity.Pairing.trace_eval
#check UnitaryCapacity.Pairing.positive
#print axioms UnitaryCapacity.Pairing.positive
#check UnitaryCapacity.Pairing.at_site
#print axioms UnitaryCapacity.Pairing.at_site

-- ParallelMap
#check UnitaryCapacity.ParallelMap.parallel
#print axioms UnitaryCapacity.ParallelMap.parallel
#check UnitaryCapacity.ParallelMap.of_family
#print axioms UnitaryCapacity.ParallelMap.of_family
#check UnitaryCapacity.ParallelMap.channel
#print axioms UnitaryCapacity.ParallelMap.channel
#check UnitaryCapacity.ParallelMap.repeated
#print axioms UnitaryCapacity.ParallelMap.repeated
#check UnitaryCapacity.ParallelMap.copies
#print axioms UnitaryCapacity.ParallelMap.copies

-- Parity
#check UnitaryCapacity.Parity.Reg
#print axioms UnitaryCapacity.Parity.Reg
#check UnitaryCapacity.Parity.word
#print axioms UnitaryCapacity.Parity.word
#check UnitaryCapacity.Parity.properties
#print axioms UnitaryCapacity.Parity.properties
#check UnitaryCapacity.Parity.reference
#print axioms UnitaryCapacity.Parity.reference
#check UnitaryCapacity.Parity.identity
#print axioms UnitaryCapacity.Parity.identity
#check UnitaryCapacity.Parity.axis_image
#print axioms UnitaryCapacity.Parity.axis_image
#check UnitaryCapacity.Parity.image
#print axioms UnitaryCapacity.Parity.image
#check UnitaryCapacity.Parity.comparison
#print axioms UnitaryCapacity.Parity.comparison
#check UnitaryCapacity.Parity.competitor
#print axioms UnitaryCapacity.Parity.competitor

-- Path
#check UnitaryCapacity.Path.Family
#print axioms UnitaryCapacity.Path.Family
#check UnitaryCapacity.Path.Square
#print axioms UnitaryCapacity.Path.Square
#check UnitaryCapacity.Path.atNode
#print axioms UnitaryCapacity.Path.atNode
#check UnitaryCapacity.Path.edge
#print axioms UnitaryCapacity.Path.edge
#check UnitaryCapacity.Path.k
#print axioms UnitaryCapacity.Path.k
#check UnitaryCapacity.Path.c
#print axioms UnitaryCapacity.Path.c
#check UnitaryCapacity.Path.u
#print axioms UnitaryCapacity.Path.u
#check UnitaryCapacity.Path.speed
#print axioms UnitaryCapacity.Path.speed
#check UnitaryCapacity.Path.lower
#print axioms UnitaryCapacity.Path.lower
#check UnitaryCapacity.Path.raised
#print axioms UnitaryCapacity.Path.raised
#check UnitaryCapacity.Path.blend
#print axioms UnitaryCapacity.Path.blend
#check UnitaryCapacity.Path.coord
#print axioms UnitaryCapacity.Path.coord
#check UnitaryCapacity.Path.realPsd
#print axioms UnitaryCapacity.Path.realPsd
#check UnitaryCapacity.Path.node_nonneg
#print axioms UnitaryCapacity.Path.node_nonneg
#check UnitaryCapacity.Path.blend_psd
#print axioms UnitaryCapacity.Path.blend_psd
#check UnitaryCapacity.Path.interp
#print axioms UnitaryCapacity.Path.interp
#check UnitaryCapacity.Path.coord_range
#print axioms UnitaryCapacity.Path.coord_range
#check UnitaryCapacity.Path.initial_eq
#print axioms UnitaryCapacity.Path.initial_eq
#check UnitaryCapacity.Path.terminal_eq
#print axioms UnitaryCapacity.Path.terminal_eq
#check UnitaryCapacity.Path.H_psd
#print axioms UnitaryCapacity.Path.H_psd
#check UnitaryCapacity.Path.lower_node
#print axioms UnitaryCapacity.Path.lower_node
#check UnitaryCapacity.Path.raised_node
#print axioms UnitaryCapacity.Path.raised_node
#check UnitaryCapacity.Path.raised_endpoint
#print axioms UnitaryCapacity.Path.raised_endpoint
#check UnitaryCapacity.Path.lower_blend
#print axioms UnitaryCapacity.Path.lower_blend
#check UnitaryCapacity.Path.raised_blend
#print axioms UnitaryCapacity.Path.raised_blend
#check UnitaryCapacity.Path.raised_psd
#print axioms UnitaryCapacity.Path.raised_psd
#check UnitaryCapacity.Path.scale_block
#print axioms UnitaryCapacity.Path.scale_block
#check UnitaryCapacity.Path.G_psd
#print axioms UnitaryCapacity.Path.G_psd
#check UnitaryCapacity.Path.H_deriv
#print axioms UnitaryCapacity.Path.H_deriv
#check UnitaryCapacity.Path.margins
#print axioms UnitaryCapacity.Path.margins
#check UnitaryCapacity.Path.bias_bound
#print axioms UnitaryCapacity.Path.bias_bound

-- PathDerivative
#check UnitaryCapacity.PathDerivative.inverse
#print axioms UnitaryCapacity.PathDerivative.inverse
#check UnitaryCapacity.PathDerivative.split_error
#print axioms UnitaryCapacity.PathDerivative.split_error
#check UnitaryCapacity.PathDerivative.sqrt_deriv
#print axioms UnitaryCapacity.PathDerivative.sqrt_deriv
#check UnitaryCapacity.PathDerivative.fourier_deriv
#print axioms UnitaryCapacity.PathDerivative.fourier_deriv
#check UnitaryCapacity.PathDerivative.scale_deriv
#print axioms UnitaryCapacity.PathDerivative.scale_deriv
#check UnitaryCapacity.PathDerivative.entry_deriv
#print axioms UnitaryCapacity.PathDerivative.entry_deriv
#check UnitaryCapacity.PathDerivative.energy_deriv
#print axioms UnitaryCapacity.PathDerivative.energy_deriv
#check UnitaryCapacity.PathDerivative.monotone
#print axioms UnitaryCapacity.PathDerivative.monotone

-- Pauli
#check UnitaryCapacity.Pauli.theta_psd
#print axioms UnitaryCapacity.Pauli.theta_psd

-- PauliChannel
#check UnitaryCapacity.PauliChannel.Support
#print axioms UnitaryCapacity.PauliChannel.Support
#check UnitaryCapacity.PauliChannel.K
#print axioms UnitaryCapacity.PauliChannel.K
#check UnitaryCapacity.PauliChannel.L
#print axioms UnitaryCapacity.PauliChannel.L
#check UnitaryCapacity.PauliChannel.r
#print axioms UnitaryCapacity.PauliChannel.r
#check UnitaryCapacity.PauliChannel.R
#print axioms UnitaryCapacity.PauliChannel.R
#check UnitaryCapacity.PauliChannel.V
#print axioms UnitaryCapacity.PauliChannel.V
#check UnitaryCapacity.PauliChannel.r_pos
#print axioms UnitaryCapacity.PauliChannel.r_pos
#check UnitaryCapacity.PauliChannel.r_sq
#print axioms UnitaryCapacity.PauliChannel.r_sq
#check UnitaryCapacity.PauliChannel.r_four
#print axioms UnitaryCapacity.PauliChannel.r_four
#check UnitaryCapacity.PauliChannel.fixed
#print axioms UnitaryCapacity.PauliChannel.fixed
#check UnitaryCapacity.PauliChannel.orthogonal
#print axioms UnitaryCapacity.PauliChannel.orthogonal
#check UnitaryCapacity.PauliChannel.operate
#print axioms UnitaryCapacity.PauliChannel.operate
#check UnitaryCapacity.PauliChannel.formula
#print axioms UnitaryCapacity.PauliChannel.formula
#check UnitaryCapacity.PauliChannel.preserves
#print axioms UnitaryCapacity.PauliChannel.preserves
#check UnitaryCapacity.PauliChannel.same_output
#print axioms UnitaryCapacity.PauliChannel.same_output
#check UnitaryCapacity.PauliChannel.reduced_tp
#print axioms UnitaryCapacity.PauliChannel.reduced_tp
#check UnitaryCapacity.PauliChannel.theta
#print axioms UnitaryCapacity.PauliChannel.theta
#check UnitaryCapacity.PauliChannel.faithful
#print axioms UnitaryCapacity.PauliChannel.faithful
#check UnitaryCapacity.PauliChannel.tr_ref
#print axioms UnitaryCapacity.PauliChannel.tr_ref
#check UnitaryCapacity.PauliChannel.fixed_ref
#print axioms UnitaryCapacity.PauliChannel.fixed_ref
#check UnitaryCapacity.PauliChannel.env_ref
#print axioms UnitaryCapacity.PauliChannel.env_ref
#check UnitaryCapacity.PauliChannel.env_small
#print axioms UnitaryCapacity.PauliChannel.env_small
#check UnitaryCapacity.PauliChannel.spectrum
#print axioms UnitaryCapacity.PauliChannel.spectrum

-- PauliCore
#check UnitaryCapacity.Pauli.Qubit
#print axioms UnitaryCapacity.Pauli.Qubit
#check UnitaryCapacity.Pauli.Pair
#print axioms UnitaryCapacity.Pauli.Pair
#check UnitaryCapacity.Pauli.Two
#print axioms UnitaryCapacity.Pauli.Two
#check UnitaryCapacity.Pauli.One
#print axioms UnitaryCapacity.Pauli.One
#check UnitaryCapacity.Pauli.sig
#print axioms UnitaryCapacity.Pauli.sig
#check UnitaryCapacity.Pauli.P
#print axioms UnitaryCapacity.Pauli.P
#check UnitaryCapacity.Pauli.cross
#print axioms UnitaryCapacity.Pauli.cross
#check UnitaryCapacity.Pauli.encode
#print axioms UnitaryCapacity.Pauli.encode
#check UnitaryCapacity.Pauli.crossT
#print axioms UnitaryCapacity.Pauli.crossT
#check UnitaryCapacity.Pauli.cross_eval
#print axioms UnitaryCapacity.Pauli.cross_eval
#check UnitaryCapacity.Pauli.productT
#print axioms UnitaryCapacity.Pauli.productT
#check UnitaryCapacity.Pauli.adjT
#print axioms UnitaryCapacity.Pauli.adjT
#check UnitaryCapacity.Pauli.trT
#print axioms UnitaryCapacity.Pauli.trT
#check UnitaryCapacity.Pauli.product_eval
#print axioms UnitaryCapacity.Pauli.product_eval
#check UnitaryCapacity.Pauli.adj_eval
#print axioms UnitaryCapacity.Pauli.adj_eval
#check UnitaryCapacity.Pauli.tr_eval
#print axioms UnitaryCapacity.Pauli.tr_eval
#check UnitaryCapacity.Pauli.hermitian
#print axioms UnitaryCapacity.Pauli.hermitian
#check UnitaryCapacity.Pauli.switch
#print axioms UnitaryCapacity.Pauli.switch
#check UnitaryCapacity.Pauli.twistT
#print axioms UnitaryCapacity.Pauli.twistT
#check UnitaryCapacity.Pauli.twistTest
#print axioms UnitaryCapacity.Pauli.twistTest
#check UnitaryCapacity.Pauli.twist_checks
#print axioms UnitaryCapacity.Pauli.twist_checks
#check UnitaryCapacity.Pauli.flipM
#print axioms UnitaryCapacity.Pauli.flipM
#check UnitaryCapacity.Pauli.swap_eval
#print axioms UnitaryCapacity.Pauli.swap_eval
#check UnitaryCapacity.Pauli.U
#print axioms UnitaryCapacity.Pauli.U
#check UnitaryCapacity.Pauli.swap_pair
#print axioms UnitaryCapacity.Pauli.swap_pair
#check UnitaryCapacity.Pauli.parity_xor
#print axioms UnitaryCapacity.Pauli.parity_xor
#check UnitaryCapacity.Pauli.parity_sym
#print axioms UnitaryCapacity.Pauli.parity_sym
#check UnitaryCapacity.Pauli.parity_zero
#print axioms UnitaryCapacity.Pauli.parity_zero
#check UnitaryCapacity.Pauli.parity_sq
#print axioms UnitaryCapacity.Pauli.parity_sq
#check UnitaryCapacity.Pauli.sign
#print axioms UnitaryCapacity.Pauli.sign
#check UnitaryCapacity.Pauli.sign_covariant
#print axioms UnitaryCapacity.Pauli.sign_covariant
#check UnitaryCapacity.Pauli.theta
#print axioms UnitaryCapacity.Pauli.theta
#check UnitaryCapacity.Pauli.theta_sym
#print axioms UnitaryCapacity.Pauli.theta_sym
#check UnitaryCapacity.Pauli.all_pairs
#print axioms UnitaryCapacity.Pauli.all_pairs
#check UnitaryCapacity.Pauli.low
#print axioms UnitaryCapacity.Pauli.low
#check UnitaryCapacity.Pauli.slope
#print axioms UnitaryCapacity.Pauli.slope
#check UnitaryCapacity.Pauli.H
#print axioms UnitaryCapacity.Pauli.H
#check UnitaryCapacity.Pauli.G
#print axioms UnitaryCapacity.Pauli.G
#check UnitaryCapacity.Pauli.power
#print axioms UnitaryCapacity.Pauli.power
#check UnitaryCapacity.Pauli.upperPower
#print axioms UnitaryCapacity.Pauli.upperPower
#check UnitaryCapacity.Pauli.coeff
#print axioms UnitaryCapacity.Pauli.coeff
#check UnitaryCapacity.Pauli.sumZ
#print axioms UnitaryCapacity.Pauli.sumZ
#check UnitaryCapacity.Pauli.sumZ_eval
#print axioms UnitaryCapacity.Pauli.sumZ_eval
#check UnitaryCapacity.Pauli.kernel
#print axioms UnitaryCapacity.Pauli.kernel
#check UnitaryCapacity.Pauli.poly
#print axioms UnitaryCapacity.Pauli.poly
#check UnitaryCapacity.Pauli.increasing
#print axioms UnitaryCapacity.Pauli.increasing
#check UnitaryCapacity.Pauli.power_eval
#print axioms UnitaryCapacity.Pauli.power_eval
#check UnitaryCapacity.Pauli.common
#print axioms UnitaryCapacity.Pauli.common
#check UnitaryCapacity.Pauli.scaled_eval
#print axioms UnitaryCapacity.Pauli.scaled_eval
#check UnitaryCapacity.Pauli.eval_kernel
#print axioms UnitaryCapacity.Pauli.eval_kernel
#check UnitaryCapacity.Pauli.reindex_sum
#print axioms UnitaryCapacity.Pauli.reindex_sum
#check UnitaryCapacity.Pauli.eval_poly
#print axioms UnitaryCapacity.Pauli.eval_poly
#check UnitaryCapacity.Pauli.cover_theta
#print axioms UnitaryCapacity.Pauli.cover_theta

-- PauliCorrection
#check UnitaryCapacity.PauliCorrection.shift
#print axioms UnitaryCapacity.PauliCorrection.shift
#check UnitaryCapacity.PauliCorrection.zero
#print axioms UnitaryCapacity.PauliCorrection.zero
#check UnitaryCapacity.PauliCorrection.twice
#print axioms UnitaryCapacity.PauliCorrection.twice
#check UnitaryCapacity.PauliCorrection.character
#print axioms UnitaryCapacity.PauliCorrection.character
#check UnitaryCapacity.PauliCorrection.corrected
#print axioms UnitaryCapacity.PauliCorrection.corrected
#check UnitaryCapacity.PauliCorrection.data
#print axioms UnitaryCapacity.PauliCorrection.data
#check UnitaryCapacity.PauliCorrection.eigenvalue
#print axioms UnitaryCapacity.PauliCorrection.eigenvalue
#check UnitaryCapacity.PauliCorrection.aligned
#print axioms UnitaryCapacity.PauliCorrection.aligned

-- PauliData
#check UnitaryCapacity.PauliData.Mask
#print axioms UnitaryCapacity.PauliData.Mask
#check UnitaryCapacity.PauliData.Label
#print axioms UnitaryCapacity.PauliData.Label
#check UnitaryCapacity.PauliData.Interval
#print axioms UnitaryCapacity.PauliData.Interval
#check UnitaryCapacity.PauliData.Node
#print axioms UnitaryCapacity.PauliData.Node
#check UnitaryCapacity.PauliData.Block
#print axioms UnitaryCapacity.PauliData.Block
#check UnitaryCapacity.PauliData.axis
#print axioms UnitaryCapacity.PauliData.axis
#check UnitaryCapacity.PauliData.bits
#print axioms UnitaryCapacity.PauliData.bits
#check UnitaryCapacity.PauliData.toggle
#print axioms UnitaryCapacity.PauliData.toggle
#check UnitaryCapacity.PauliData.meet
#print axioms UnitaryCapacity.PauliData.meet
#check UnitaryCapacity.PauliData.parity
#print axioms UnitaryCapacity.PauliData.parity
#check UnitaryCapacity.PauliData.bit
#print axioms UnitaryCapacity.PauliData.bit
#check UnitaryCapacity.PauliData.orientation
#print axioms UnitaryCapacity.PauliData.orientation
#check UnitaryCapacity.PauliData.key
#print axioms UnitaryCapacity.PauliData.key
#check UnitaryCapacity.PauliData.keys
#print axioms UnitaryCapacity.PauliData.keys
#check UnitaryCapacity.PauliData.orbit
#print axioms UnitaryCapacity.PauliData.orbit
#check UnitaryCapacity.PauliData.orbit_correct
#print axioms UnitaryCapacity.PauliData.orbit_correct
#check UnitaryCapacity.PauliData.beta
#print axioms UnitaryCapacity.PauliData.beta
#check UnitaryCapacity.PauliData.kNum
#print axioms UnitaryCapacity.PauliData.kNum
#check UnitaryCapacity.PauliData.data
#print axioms UnitaryCapacity.PauliData.data
#check UnitaryCapacity.PauliData.amp
#print axioms UnitaryCapacity.PauliData.amp
#check UnitaryCapacity.PauliData.node
#print axioms UnitaryCapacity.PauliData.node
#check UnitaryCapacity.PauliData.initial
#print axioms UnitaryCapacity.PauliData.initial
#check UnitaryCapacity.PauliData.terminal
#print axioms UnitaryCapacity.PauliData.terminal
#check UnitaryCapacity.PauliData.gap
#print axioms UnitaryCapacity.PauliData.gap
#check UnitaryCapacity.PauliData.cNum
#print axioms UnitaryCapacity.PauliData.cNum
#check UnitaryCapacity.PauliData.degree
#print axioms UnitaryCapacity.PauliData.degree
#check UnitaryCapacity.PauliData.realTable
#print axioms UnitaryCapacity.PauliData.realTable
#check UnitaryCapacity.PauliData.blockR
#print axioms UnitaryCapacity.PauliData.blockR
#check UnitaryCapacity.PauliData.table_real
#print axioms UnitaryCapacity.PauliData.table_real
#check UnitaryCapacity.PauliData.degree_le
#print axioms UnitaryCapacity.PauliData.degree_le
#check UnitaryCapacity.PauliData.lowerSigns
#print axioms UnitaryCapacity.PauliData.lowerSigns
#check UnitaryCapacity.PauliData.derivative
#print axioms UnitaryCapacity.PauliData.derivative
#check UnitaryCapacity.PauliData.scalarTest
#print axioms UnitaryCapacity.PauliData.scalarTest
#check UnitaryCapacity.PauliData.scalar_tests
#print axioms UnitaryCapacity.PauliData.scalar_tests
#check UnitaryCapacity.PauliData.siteCheck
#print axioms UnitaryCapacity.PauliData.siteCheck
#check UnitaryCapacity.PauliData.first_nodes
#print axioms UnitaryCapacity.PauliData.first_nodes
#check UnitaryCapacity.PauliData.tNum
#print axioms UnitaryCapacity.PauliData.tNum
#check UnitaryCapacity.PauliData.point
#print axioms UnitaryCapacity.PauliData.point
#check UnitaryCapacity.PauliData.outer
#print axioms UnitaryCapacity.PauliData.outer
#check UnitaryCapacity.PauliData.mean
#print axioms UnitaryCapacity.PauliData.mean
#check UnitaryCapacity.PauliData.excluded
#print axioms UnitaryCapacity.PauliData.excluded
#check UnitaryCapacity.PauliData.scalarPart
#print axioms UnitaryCapacity.PauliData.scalarPart
#check UnitaryCapacity.PauliData.singleton
#print axioms UnitaryCapacity.PauliData.singleton
#check UnitaryCapacity.PauliData.pair
#print axioms UnitaryCapacity.PauliData.pair
#check UnitaryCapacity.PauliData.physical
#print axioms UnitaryCapacity.PauliData.physical
#check UnitaryCapacity.PauliData.cornerGap
#print axioms UnitaryCapacity.PauliData.cornerGap
#check UnitaryCapacity.PauliData.cornerCheck
#print axioms UnitaryCapacity.PauliData.cornerCheck
#check UnitaryCapacity.PauliData.corner0
#print axioms UnitaryCapacity.PauliData.corner0
#check UnitaryCapacity.PauliData.second_nodes
#print axioms UnitaryCapacity.PauliData.second_nodes
#check UnitaryCapacity.PauliData.third_nodes
#print axioms UnitaryCapacity.PauliData.third_nodes
#check UnitaryCapacity.PauliData.fourth_nodes
#print axioms UnitaryCapacity.PauliData.fourth_nodes
#check UnitaryCapacity.PauliData.site_tests
#print axioms UnitaryCapacity.PauliData.site_tests
#check UnitaryCapacity.PauliData.node_psd
#print axioms UnitaryCapacity.PauliData.node_psd
#check UnitaryCapacity.PauliData.corner1
#print axioms UnitaryCapacity.PauliData.corner1
#check UnitaryCapacity.PauliData.corner2
#print axioms UnitaryCapacity.PauliData.corner2
#check UnitaryCapacity.PauliData.corner3
#print axioms UnitaryCapacity.PauliData.corner3
#check UnitaryCapacity.PauliData.corner4
#print axioms UnitaryCapacity.PauliData.corner4
#check UnitaryCapacity.PauliData.corner5
#print axioms UnitaryCapacity.PauliData.corner5
#check UnitaryCapacity.PauliData.corner6
#print axioms UnitaryCapacity.PauliData.corner6
#check UnitaryCapacity.PauliData.corner7
#print axioms UnitaryCapacity.PauliData.corner7
#check UnitaryCapacity.PauliData.all_corners
#print axioms UnitaryCapacity.PauliData.all_corners

-- PauliDistance
#check UnitaryCapacity.PauliDistance.unit
#print axioms UnitaryCapacity.PauliDistance.unit
#check UnitaryCapacity.PauliDistance.value
#print axioms UnitaryCapacity.PauliDistance.value
#check UnitaryCapacity.PauliDistance.exact_test
#print axioms UnitaryCapacity.PauliDistance.exact_test

-- PauliFamily
#check UnitaryCapacity.PauliFamily.parallel
#print axioms UnitaryCapacity.PauliFamily.parallel
#check UnitaryCapacity.PauliFamily.optimized
#print axioms UnitaryCapacity.PauliFamily.optimized

-- PauliGram
#check UnitaryCapacity.PauliGram.column
#print axioms UnitaryCapacity.PauliGram.column
#check UnitaryCapacity.PauliGram.transform
#print axioms UnitaryCapacity.PauliGram.transform
#check UnitaryCapacity.PauliGram.test
#print axioms UnitaryCapacity.PauliGram.test
#check UnitaryCapacity.PauliGram.entry
#print axioms UnitaryCapacity.PauliGram.entry
#check UnitaryCapacity.PauliGram.mode_tag
#print axioms UnitaryCapacity.PauliGram.mode_tag
#check UnitaryCapacity.PauliGram.combination
#print axioms UnitaryCapacity.PauliGram.combination
#check UnitaryCapacity.PauliGram.restrict_sum
#print axioms UnitaryCapacity.PauliGram.restrict_sum
#check UnitaryCapacity.PauliGram.square_bound
#print axioms UnitaryCapacity.PauliGram.square_bound
#check UnitaryCapacity.PauliGram.five
#print axioms UnitaryCapacity.PauliGram.five
#check UnitaryCapacity.PauliGram.pack_form
#print axioms UnitaryCapacity.PauliGram.pack_form
#check UnitaryCapacity.PauliGram.majorant
#print axioms UnitaryCapacity.PauliGram.majorant

-- PauliLower
#check UnitaryCapacity.PauliLower.floor
#print axioms UnitaryCapacity.PauliLower.floor

-- PauliNearest
#check UnitaryCapacity.PauliNearest.parseval
#print axioms UnitaryCapacity.PauliNearest.parseval
#check UnitaryCapacity.PauliNearest.lower
#print axioms UnitaryCapacity.PauliNearest.lower
#check UnitaryCapacity.PauliNearest.nearest
#print axioms UnitaryCapacity.PauliNearest.nearest

-- PauliOperational
#check UnitaryCapacity.PauliOperational.bits
#print axioms UnitaryCapacity.PauliOperational.bits
#check UnitaryCapacity.PauliOperational.in_bits
#print axioms UnitaryCapacity.PauliOperational.in_bits
#check UnitaryCapacity.PauliOperational.witness
#print axioms UnitaryCapacity.PauliOperational.witness
#check UnitaryCapacity.PauliOperational.exact_capacity
#print axioms UnitaryCapacity.PauliOperational.exact_capacity
#check UnitaryCapacity.PauliOperational.exponential
#print axioms UnitaryCapacity.PauliOperational.exponential
#check UnitaryCapacity.PauliOperational.at_uniform
#print axioms UnitaryCapacity.PauliOperational.at_uniform
#check UnitaryCapacity.PauliOperational.optimizer
#print axioms UnitaryCapacity.PauliOperational.optimizer

-- PauliPadding
#check UnitaryCapacity.PauliPadding.supply
#print axioms UnitaryCapacity.PauliPadding.supply
#check UnitaryCapacity.PauliPadding.transport
#print axioms UnitaryCapacity.PauliPadding.transport
#check UnitaryCapacity.PauliPadding.witness
#print axioms UnitaryCapacity.PauliPadding.witness

-- PauliPrivate
#check UnitaryCapacity.PauliPrivate.support_size
#print axioms UnitaryCapacity.PauliPrivate.support_size
#check UnitaryCapacity.PauliPrivate.axis
#print axioms UnitaryCapacity.PauliPrivate.axis
#check UnitaryCapacity.PauliPrivate.output
#print axioms UnitaryCapacity.PauliPrivate.output
#check UnitaryCapacity.PauliPrivate.negative
#print axioms UnitaryCapacity.PauliPrivate.negative
#check UnitaryCapacity.PauliPrivate.advantage
#print axioms UnitaryCapacity.PauliPrivate.advantage

-- PauliReference
#check UnitaryCapacity.PauliReference.Weights
#print axioms UnitaryCapacity.PauliReference.Weights
#check UnitaryCapacity.PauliReference.hashing
#print axioms UnitaryCapacity.PauliReference.hashing
#check UnitaryCapacity.PauliReference.log_ref
#print axioms UnitaryCapacity.PauliReference.log_ref
#check UnitaryCapacity.PauliReference.reduce_sum
#print axioms UnitaryCapacity.PauliReference.reduce_sum
#check UnitaryCapacity.PauliReference.env_diag
#print axioms UnitaryCapacity.PauliReference.env_diag
#check UnitaryCapacity.PauliReference.tangent_value
#print axioms UnitaryCapacity.PauliReference.tangent_value
#check UnitaryCapacity.PauliReference.value
#print axioms UnitaryCapacity.PauliReference.value
#check UnitaryCapacity.PauliReference.stationary
#print axioms UnitaryCapacity.PauliReference.stationary
#check UnitaryCapacity.PauliReference.effect
#print axioms UnitaryCapacity.PauliReference.effect
#check UnitaryCapacity.PauliReference.total
#print axioms UnitaryCapacity.PauliReference.total
#check UnitaryCapacity.PauliReference.uniform
#print axioms UnitaryCapacity.PauliReference.uniform
#check UnitaryCapacity.PauliReference.dual_pauli
#print axioms UnitaryCapacity.PauliReference.dual_pauli

-- PauliSite
#check UnitaryCapacity.PauliSite.total
#print axioms UnitaryCapacity.PauliSite.total
#check UnitaryCapacity.PauliSite.recover
#print axioms UnitaryCapacity.PauliSite.recover
#check UnitaryCapacity.PauliSite.supply
#print axioms UnitaryCapacity.PauliSite.supply

-- PauliStep
#check UnitaryCapacity.PauliStep.step
#print axioms UnitaryCapacity.PauliStep.step
#check UnitaryCapacity.PauliStep.scale
#print axioms UnitaryCapacity.PauliStep.scale
#check UnitaryCapacity.PauliStep.first
#print axioms UnitaryCapacity.PauliStep.first
#check UnitaryCapacity.PauliStep.start
#print axioms UnitaryCapacity.PauliStep.start
#check UnitaryCapacity.PauliStep.finish
#print axioms UnitaryCapacity.PauliStep.finish
#check UnitaryCapacity.PauliStep.initial_G
#print axioms UnitaryCapacity.PauliStep.initial_G
#check UnitaryCapacity.PauliStep.terminal_G
#print axioms UnitaryCapacity.PauliStep.terminal_G
#check UnitaryCapacity.PauliStep.last_scale
#print axioms UnitaryCapacity.PauliStep.last_scale
#check UnitaryCapacity.PauliStep.comparison
#print axioms UnitaryCapacity.PauliStep.comparison
#check UnitaryCapacity.PauliStep.first_psd
#print axioms UnitaryCapacity.PauliStep.first_psd
#check UnitaryCapacity.PauliStep.first_pair
#print axioms UnitaryCapacity.PauliStep.first_pair
#check UnitaryCapacity.PauliStep.start_pd
#print axioms UnitaryCapacity.PauliStep.start_pd
#check UnitaryCapacity.PauliStep.finish_pd
#print axioms UnitaryCapacity.PauliStep.finish_pd

-- PauliSymmetry
#check UnitaryCapacity.PauliSymmetry.witness
#print axioms UnitaryCapacity.PauliSymmetry.witness
#check UnitaryCapacity.PauliSymmetry.capacity_formula
#print axioms UnitaryCapacity.PauliSymmetry.capacity_formula

-- Phases
#check UnitaryCapacity.Phases.tag
#print axioms UnitaryCapacity.Phases.tag
#check UnitaryCapacity.Phases.phase
#print axioms UnitaryCapacity.Phases.phase
#check UnitaryCapacity.Phases.raw
#print axioms UnitaryCapacity.Phases.raw
#check UnitaryCapacity.Phases.raw_eq
#print axioms UnitaryCapacity.Phases.raw_eq
#check UnitaryCapacity.Phases.trace_eq
#print axioms UnitaryCapacity.Phases.trace_eq
#check UnitaryCapacity.Phases.tag_sym
#print axioms UnitaryCapacity.Phases.tag_sym
#check UnitaryCapacity.Phases.phase_sym
#print axioms UnitaryCapacity.Phases.phase_sym
#check UnitaryCapacity.Phases.gate
#print axioms UnitaryCapacity.Phases.gate
#check UnitaryCapacity.Phases.mix
#print axioms UnitaryCapacity.Phases.mix
#check UnitaryCapacity.Phases.mix_sym
#print axioms UnitaryCapacity.Phases.mix_sym
#check UnitaryCapacity.Phases.diagonalEntry
#print axioms UnitaryCapacity.Phases.diagonalEntry
#check UnitaryCapacity.Phases.diag_phase
#print axioms UnitaryCapacity.Phases.diag_phase
#check UnitaryCapacity.Phases.same
#print axioms UnitaryCapacity.Phases.same
#check UnitaryCapacity.Phases.cancel
#print axioms UnitaryCapacity.Phases.cancel
#check UnitaryCapacity.Phases.diag
#print axioms UnitaryCapacity.Phases.diag
#check UnitaryCapacity.Phases.normal
#print axioms UnitaryCapacity.Phases.normal
#check UnitaryCapacity.Phases.square_01
#print axioms UnitaryCapacity.Phases.square_01
#check UnitaryCapacity.Phases.square_02
#print axioms UnitaryCapacity.Phases.square_02
#check UnitaryCapacity.Phases.square_03
#print axioms UnitaryCapacity.Phases.square_03
#check UnitaryCapacity.Phases.square_12
#print axioms UnitaryCapacity.Phases.square_12
#check UnitaryCapacity.Phases.square_13
#print axioms UnitaryCapacity.Phases.square_13
#check UnitaryCapacity.Phases.square_23
#print axioms UnitaryCapacity.Phases.square_23

-- Physical
#check UnitaryCapacity.Physical.eta
#print axioms UnitaryCapacity.Physical.eta
#check UnitaryCapacity.Physical.tilt
#print axioms UnitaryCapacity.Physical.tilt
#check UnitaryCapacity.Physical.ranges
#print axioms UnitaryCapacity.Physical.ranges
#check UnitaryCapacity.Physical.eta_pos
#print axioms UnitaryCapacity.Physical.eta_pos
#check UnitaryCapacity.Physical.tilt_box
#print axioms UnitaryCapacity.Physical.tilt_box
#check UnitaryCapacity.Physical.tilt_zero
#print axioms UnitaryCapacity.Physical.tilt_zero
#check UnitaryCapacity.Physical.tight
#print axioms UnitaryCapacity.Physical.tight
#check UnitaryCapacity.Physical.mean
#print axioms UnitaryCapacity.Physical.mean
#check UnitaryCapacity.Physical.variance
#print axioms UnitaryCapacity.Physical.variance
#check UnitaryCapacity.Physical.jump
#print axioms UnitaryCapacity.Physical.jump
#check UnitaryCapacity.Physical.four
#print axioms UnitaryCapacity.Physical.four
#check UnitaryCapacity.Physical.quad
#print axioms UnitaryCapacity.Physical.quad
#check UnitaryCapacity.Physical.quad_add
#print axioms UnitaryCapacity.Physical.quad_add
#check UnitaryCapacity.Physical.quad_scale
#print axioms UnitaryCapacity.Physical.quad_scale
#check UnitaryCapacity.Physical.outer
#print axioms UnitaryCapacity.Physical.outer
#check UnitaryCapacity.Physical.basis
#print axioms UnitaryCapacity.Physical.basis
#check UnitaryCapacity.Physical.single_quad
#print axioms UnitaryCapacity.Physical.single_quad
#check UnitaryCapacity.Physical.pair_quad
#print axioms UnitaryCapacity.Physical.pair_quad
#check UnitaryCapacity.Physical.diagonal
#print axioms UnitaryCapacity.Physical.diagonal
#check UnitaryCapacity.Physical.half_bound
#print axioms UnitaryCapacity.Physical.half_bound
#check UnitaryCapacity.Physical.double_bound
#print axioms UnitaryCapacity.Physical.double_bound
#check UnitaryCapacity.Physical.piece
#print axioms UnitaryCapacity.Physical.piece
#check UnitaryCapacity.Physical.symmetric
#print axioms UnitaryCapacity.Physical.symmetric
#check UnitaryCapacity.Physical.split
#print axioms UnitaryCapacity.Physical.split
#check UnitaryCapacity.Physical.eight
#print axioms UnitaryCapacity.Physical.eight
#check UnitaryCapacity.Physical.decompose
#print axioms UnitaryCapacity.Physical.decompose
#check UnitaryCapacity.Physical.blocks
#print axioms UnitaryCapacity.Physical.blocks
#check UnitaryCapacity.Physical.bound
#print axioms UnitaryCapacity.Physical.bound

-- Point
#check UnitaryCapacity.Point.state
#print axioms UnitaryCapacity.Point.state
#check UnitaryCapacity.Point.zero
#print axioms UnitaryCapacity.Point.zero
#check UnitaryCapacity.Point.unitary
#print axioms UnitaryCapacity.Point.unitary

-- Polar
#check UnitaryCapacity.Polar.flip
#print axioms UnitaryCapacity.Polar.flip
#check UnitaryCapacity.Polar.diag_factors
#print axioms UnitaryCapacity.Polar.diag_factors
#check UnitaryCapacity.Polar.spectral_sqrt
#print axioms UnitaryCapacity.Polar.spectral_sqrt
#check UnitaryCapacity.Polar.inverse_root
#print axioms UnitaryCapacity.Polar.inverse_root
#check UnitaryCapacity.Polar.polar
#print axioms UnitaryCapacity.Polar.polar
#check UnitaryCapacity.Polar.root_props
#print axioms UnitaryCapacity.Polar.root_props
#check UnitaryCapacity.Polar.sqrt_diff
#print axioms UnitaryCapacity.Polar.sqrt_diff
#check UnitaryCapacity.Polar.stability
#print axioms UnitaryCapacity.Polar.stability

-- Polarized
#check UnitaryCapacity.Polarized.error
#print axioms UnitaryCapacity.Polarized.error
#check UnitaryCapacity.Polarized.total
#print axioms UnitaryCapacity.Polarized.total
#check UnitaryCapacity.Polarized.square_bound
#print axioms UnitaryCapacity.Polarized.square_bound
#check UnitaryCapacity.Polarized.pointwise
#print axioms UnitaryCapacity.Polarized.pointwise
#check UnitaryCapacity.Polarized.total_bound
#print axioms UnitaryCapacity.Polarized.total_bound
#check UnitaryCapacity.Polarized.divide
#print axioms UnitaryCapacity.Polarized.divide
#check UnitaryCapacity.Polarized.lowered
#print axioms UnitaryCapacity.Polarized.lowered
#check UnitaryCapacity.Polarized.lower_eq
#print axioms UnitaryCapacity.Polarized.lower_eq
#check UnitaryCapacity.Polarized.moved
#print axioms UnitaryCapacity.Polarized.moved
#check UnitaryCapacity.Polarized.shift_divide
#print axioms UnitaryCapacity.Polarized.shift_divide
#check UnitaryCapacity.Polarized.shift_energy
#print axioms UnitaryCapacity.Polarized.shift_energy
#check UnitaryCapacity.Polarized.raise_energy
#print axioms UnitaryCapacity.Polarized.raise_energy
#check UnitaryCapacity.Polarized.path_lower
#print axioms UnitaryCapacity.Polarized.path_lower

-- Postselect
#check UnitaryCapacity.Postselect.subset
#print axioms UnitaryCapacity.Postselect.subset
#check UnitaryCapacity.Postselect.contract_selected
#print axioms UnitaryCapacity.Postselect.contract_selected
#check UnitaryCapacity.Postselect.output_id
#print axioms UnitaryCapacity.Postselect.output_id
#check UnitaryCapacity.Postselect.output_le
#print axioms UnitaryCapacity.Postselect.output_le
#check UnitaryCapacity.Postselect.marginal
#print axioms UnitaryCapacity.Postselect.marginal
#check UnitaryCapacity.Postselect.loss
#print axioms UnitaryCapacity.Postselect.loss
#check UnitaryCapacity.Postselect.decoder_project
#print axioms UnitaryCapacity.Postselect.decoder_project

-- Primal
#check UnitaryCapacity.Primal.norm_invariant
#print axioms UnitaryCapacity.Primal.norm_invariant
#check UnitaryCapacity.Primal.trivial_register
#print axioms UnitaryCapacity.Primal.trivial_register
#check UnitaryCapacity.Primal.distance
#print axioms UnitaryCapacity.Primal.distance
#check UnitaryCapacity.Primal.map_overlap
#print axioms UnitaryCapacity.Primal.map_overlap
#check UnitaryCapacity.Primal.feasible_iff
#print axioms UnitaryCapacity.Primal.feasible_iff
#check UnitaryCapacity.Primal.independent
#print axioms UnitaryCapacity.Primal.independent
#check UnitaryCapacity.Primal.unitary
#print axioms UnitaryCapacity.Primal.unitary

-- PrivateBall
#check UnitaryCapacity.PrivateBall.unitary
#print axioms UnitaryCapacity.PrivateBall.unitary

-- PrivateComparison
#check UnitaryCapacity.PrivateComparison.gap
#print axioms UnitaryCapacity.PrivateComparison.gap
#check UnitaryCapacity.PrivateComparison.equivalence
#print axioms UnitaryCapacity.PrivateComparison.equivalence

-- PrivateSites
#check UnitaryCapacity.PrivateSites.single
#print axioms UnitaryCapacity.PrivateSites.single
#check UnitaryCapacity.PrivateSites.repeated
#print axioms UnitaryCapacity.PrivateSites.repeated
#check UnitaryCapacity.PrivateSites.power_value
#print axioms UnitaryCapacity.PrivateSites.power_value
#check UnitaryCapacity.PrivateSites.product
#print axioms UnitaryCapacity.PrivateSites.product

-- Products
#check UnitaryCapacity.Products.marked_sum
#print axioms UnitaryCapacity.Products.marked_sum
#check UnitaryCapacity.Products.diag_trace
#print axioms UnitaryCapacity.Products.diag_trace
#check UnitaryCapacity.Products.diagonal_log
#print axioms UnitaryCapacity.Products.diagonal_log
#check UnitaryCapacity.Products.log_trace
#print axioms UnitaryCapacity.Products.log_trace
#check UnitaryCapacity.Products.tensor_single
#print axioms UnitaryCapacity.Products.tensor_single
#check UnitaryCapacity.Products.product_tangent
#print axioms UnitaryCapacity.Products.product_tangent
#check UnitaryCapacity.Products.maximize
#print axioms UnitaryCapacity.Products.maximize

-- ProjectionEntropy
#check UnitaryCapacity.ProjectionEntropy.log_action
#print axioms UnitaryCapacity.ProjectionEntropy.log_action
#check UnitaryCapacity.ProjectionEntropy.entropy_two
#print axioms UnitaryCapacity.ProjectionEntropy.entropy_two
#check UnitaryCapacity.ProjectionEntropy.uniform_entropy
#print axioms UnitaryCapacity.ProjectionEntropy.uniform_entropy

-- PurifiedInfo
#check UnitaryCapacity.PurifiedInfo.information
#print axioms UnitaryCapacity.PurifiedInfo.information
#check UnitaryCapacity.PurifiedInfo.optimum
#print axioms UnitaryCapacity.PurifiedInfo.optimum
#check UnitaryCapacity.PurifiedInfo.purifies
#print axioms UnitaryCapacity.PurifiedInfo.purifies
#check UnitaryCapacity.PurifiedInfo.evaluate
#print axioms UnitaryCapacity.PurifiedInfo.evaluate
#check UnitaryCapacity.PurifiedInfo.identify
#print axioms UnitaryCapacity.PurifiedInfo.identify
#check UnitaryCapacity.PurifiedInfo.attained
#print axioms UnitaryCapacity.PurifiedInfo.attained

-- Quadratic
#check UnitaryCapacity.Quadratic.lower_scalar
#print axioms UnitaryCapacity.Quadratic.lower_scalar
#check UnitaryCapacity.Quadratic.upper_scalar
#print axioms UnitaryCapacity.Quadratic.upper_scalar
#check UnitaryCapacity.Quadratic.invariant
#print axioms UnitaryCapacity.Quadratic.invariant
#check UnitaryCapacity.Quadratic.square_sum
#print axioms UnitaryCapacity.Quadratic.square_sum
#check UnitaryCapacity.Quadratic.linear_sum
#print axioms UnitaryCapacity.Quadratic.linear_sum
set_option pp.proofs true in
#check UnitaryCapacity.Quadratic.eigen_small
#print axioms UnitaryCapacity.Quadratic.eigen_small
#check UnitaryCapacity.Quadratic.bound
#print axioms UnitaryCapacity.Quadratic.bound
#check UnitaryCapacity.Quadratic.bound_pos
#print axioms UnitaryCapacity.Quadratic.bound_pos
#check UnitaryCapacity.Quadratic.sandwich
#print axioms UnitaryCapacity.Quadratic.sandwich
#check UnitaryCapacity.Quadratic.rel_nonneg
#print axioms UnitaryCapacity.Quadratic.rel_nonneg
#check UnitaryCapacity.Quadratic.rel_zero
#print axioms UnitaryCapacity.Quadratic.rel_zero

-- QuditDistance
#check UnitaryCapacity.QuditDistance.available
#print axioms UnitaryCapacity.QuditDistance.available
#check UnitaryCapacity.QuditDistance.bound
#print axioms UnitaryCapacity.QuditDistance.bound
#check UnitaryCapacity.QuditDistance.exact_test
#print axioms UnitaryCapacity.QuditDistance.exact_test

-- QuditEndpoint
#check UnitaryCapacity.QuditEndpoint.slack
#print axioms UnitaryCapacity.QuditEndpoint.slack
#check UnitaryCapacity.QuditEndpoint.endpoint
#print axioms UnitaryCapacity.QuditEndpoint.endpoint

-- QuditLower
#check UnitaryCapacity.QuditLower.lower
#print axioms UnitaryCapacity.QuditLower.lower

-- QuditOperational
#check UnitaryCapacity.QuditOperational.capacity_formula
#print axioms UnitaryCapacity.QuditOperational.capacity_formula

-- QuditValue
#check UnitaryCapacity.QuditValue.split
#print axioms UnitaryCapacity.QuditValue.split
#check UnitaryCapacity.QuditValue.at_uniform
#print axioms UnitaryCapacity.QuditValue.at_uniform
#check UnitaryCapacity.QuditValue.evaluated
#print axioms UnitaryCapacity.QuditValue.evaluated

-- RankTest
#check UnitaryCapacity.RankTest.detector
#print axioms UnitaryCapacity.RankTest.detector
#check UnitaryCapacity.RankTest.vectorImage
#print axioms UnitaryCapacity.RankTest.vectorImage
#check UnitaryCapacity.RankTest.outputs
#print axioms UnitaryCapacity.RankTest.outputs
#check UnitaryCapacity.RankTest.pure
#print axioms UnitaryCapacity.RankTest.pure
#check UnitaryCapacity.RankTest.missing
#print axioms UnitaryCapacity.RankTest.missing
#check UnitaryCapacity.RankTest.test
#print axioms UnitaryCapacity.RankTest.test

-- ReceiverLower
#check UnitaryCapacity.ReceiverLower.bound
#print axioms UnitaryCapacity.ReceiverLower.bound
#check UnitaryCapacity.ReceiverLower.matching
#print axioms UnitaryCapacity.ReceiverLower.matching
#check UnitaryCapacity.ReceiverLower.floor
#print axioms UnitaryCapacity.ReceiverLower.floor

-- ReferenceBounds
#check UnitaryCapacity.ReferenceBounds.rotated
#print axioms UnitaryCapacity.ReferenceBounds.rotated
#check UnitaryCapacity.ReferenceBounds.back
#print axioms UnitaryCapacity.ReferenceBounds.back
#check UnitaryCapacity.ReferenceBounds.spectrum
#print axioms UnitaryCapacity.ReferenceBounds.spectrum
#check UnitaryCapacity.ReferenceBounds.rank
#print axioms UnitaryCapacity.ReferenceBounds.rank
#check UnitaryCapacity.ReferenceBounds.aligned
#print axioms UnitaryCapacity.ReferenceBounds.aligned
#check UnitaryCapacity.ReferenceBounds.nonnegative
#print axioms UnitaryCapacity.ReferenceBounds.nonnegative
#check UnitaryCapacity.ReferenceBounds.binary
#print axioms UnitaryCapacity.ReferenceBounds.binary

-- Refresh
#check UnitaryCapacity.Refresh.choose
#print axioms UnitaryCapacity.Refresh.choose
#check UnitaryCapacity.Refresh.profile
#print axioms UnitaryCapacity.Refresh.profile
#check UnitaryCapacity.Refresh.independent
#print axioms UnitaryCapacity.Refresh.independent
#check UnitaryCapacity.Refresh.averaged
#print axioms UnitaryCapacity.Refresh.averaged
#check UnitaryCapacity.Refresh.mean
#print axioms UnitaryCapacity.Refresh.mean
#check UnitaryCapacity.Refresh.positive
#print axioms UnitaryCapacity.Refresh.positive

-- Regroup
#check UnitaryCapacity.Regroup.tr
#print axioms UnitaryCapacity.Regroup.tr
#check UnitaryCapacity.Regroup.hs
#print axioms UnitaryCapacity.Regroup.hs
#check UnitaryCapacity.Regroup.self
#print axioms UnitaryCapacity.Regroup.self
#check UnitaryCapacity.Regroup.inv
#print axioms UnitaryCapacity.Regroup.inv
#check UnitaryCapacity.Regroup.weight
#print axioms UnitaryCapacity.Regroup.weight
#check UnitaryCapacity.Regroup.transfer
#print axioms UnitaryCapacity.Regroup.transfer
#check UnitaryCapacity.Regroup.flatten
#print axioms UnitaryCapacity.Regroup.flatten
#check UnitaryCapacity.Regroup.repeat_tensor
#print axioms UnitaryCapacity.Regroup.repeat_tensor
#check UnitaryCapacity.Regroup.repeat_K
#print axioms UnitaryCapacity.Regroup.repeat_K
#check UnitaryCapacity.Regroup.repeat_r
#print axioms UnitaryCapacity.Regroup.repeat_r
#check UnitaryCapacity.Regroup.positive
#print axioms UnitaryCapacity.Regroup.positive

-- Regularized
#check UnitaryCapacity.Regularized.coherentValues
#print axioms UnitaryCapacity.Regularized.coherentValues
#check UnitaryCapacity.Regularized.privateValues
#print axioms UnitaryCapacity.Regularized.privateValues
#check UnitaryCapacity.Regularized.coherentRate
#print axioms UnitaryCapacity.Regularized.coherentRate
#check UnitaryCapacity.Regularized.privateRate
#print axioms UnitaryCapacity.Regularized.privateRate
#check UnitaryCapacity.Regularized.refinement
#print axioms UnitaryCapacity.Regularized.refinement
#check UnitaryCapacity.Regularized.zero
#print axioms UnitaryCapacity.Regularized.zero
#check UnitaryCapacity.Regularized.bounded
#print axioms UnitaryCapacity.Regularized.bounded
#check UnitaryCapacity.Regularized.bounded_coherent
#print axioms UnitaryCapacity.Regularized.bounded_coherent
#check UnitaryCapacity.Regularized.private_dominates
#print axioms UnitaryCapacity.Regularized.private_dominates
#check UnitaryCapacity.Regularized.zero_iff
#print axioms UnitaryCapacity.Regularized.zero_iff

-- Relabel
#check UnitaryCapacity.Relabel.ent
#print axioms UnitaryCapacity.Relabel.ent
#check UnitaryCapacity.Relabel.value
#print axioms UnitaryCapacity.Relabel.value
#check UnitaryCapacity.Relabel.optimum
#print axioms UnitaryCapacity.Relabel.optimum

-- Replacement
#check UnitaryCapacity.Replacement.energy
#print axioms UnitaryCapacity.Replacement.energy
#check UnitaryCapacity.Replacement.convex
#print axioms UnitaryCapacity.Replacement.convex
#check UnitaryCapacity.Replacement.lattice
#print axioms UnitaryCapacity.Replacement.lattice
#check UnitaryCapacity.Replacement.induction_step
#print axioms UnitaryCapacity.Replacement.induction_step

-- Resampling
#check UnitaryCapacity.Resampling.one_factor
#print axioms UnitaryCapacity.Resampling.one_factor
#check UnitaryCapacity.Resampling.one_site
#print axioms UnitaryCapacity.Resampling.one_site
#check UnitaryCapacity.Resampling.contract
#print axioms UnitaryCapacity.Resampling.contract

-- Resolution
#check UnitaryCapacity.Resolution.faithful
#print axioms UnitaryCapacity.Resolution.faithful
#check UnitaryCapacity.Resolution.dims
#print axioms UnitaryCapacity.Resolution.dims
#check UnitaryCapacity.Resolution.resolve
#print axioms UnitaryCapacity.Resolution.resolve

-- Reversible
#check UnitaryCapacity.Reversible.triangle
#print axioms UnitaryCapacity.Reversible.triangle
#check UnitaryCapacity.Reversible.conjugate
#print axioms UnitaryCapacity.Reversible.conjugate
#check UnitaryCapacity.Reversible.invariant
#print axioms UnitaryCapacity.Reversible.invariant
#check UnitaryCapacity.Reversible.amplify
#print axioms UnitaryCapacity.Reversible.amplify

-- Risk
#check UnitaryCapacity.Risk.exceptional
#print axioms UnitaryCapacity.Risk.exceptional
#check UnitaryCapacity.Risk.recv_spectrum
#print axioms UnitaryCapacity.Risk.recv_spectrum
#check UnitaryCapacity.Risk.env_spectrum
#print axioms UnitaryCapacity.Risk.env_spectrum
#check UnitaryCapacity.Risk.env_mass
#print axioms UnitaryCapacity.Risk.env_mass
#check UnitaryCapacity.Risk.spec_diag
#print axioms UnitaryCapacity.Risk.spec_diag

-- Sandwich
#check UnitaryCapacity.Sandwich.split
#print axioms UnitaryCapacity.Sandwich.split
#check UnitaryCapacity.Sandwich.pair
#print axioms UnitaryCapacity.Sandwich.pair
#check UnitaryCapacity.Sandwich.bound
#print axioms UnitaryCapacity.Sandwich.bound
#check UnitaryCapacity.Sandwich.ideal
#print axioms UnitaryCapacity.Sandwich.ideal
#check UnitaryCapacity.Sandwich.lift
#print axioms UnitaryCapacity.Sandwich.lift
#check UnitaryCapacity.Sandwich.trace_cap
#print axioms UnitaryCapacity.Sandwich.trace_cap

-- ScalarMoment
#check UnitaryCapacity.ScalarMoment.estimate
#print axioms UnitaryCapacity.ScalarMoment.estimate
#check UnitaryCapacity.ScalarMoment.physical
#print axioms UnitaryCapacity.ScalarMoment.physical

-- Selection
#check UnitaryCapacity.Selection.select
#print axioms UnitaryCapacity.Selection.select
#check UnitaryCapacity.Selection.polarization
#print axioms UnitaryCapacity.Selection.polarization
#check UnitaryCapacity.Selection.root_cost
#print axioms UnitaryCapacity.Selection.root_cost
#check UnitaryCapacity.Selection.tangent_bound
#print axioms UnitaryCapacity.Selection.tangent_bound
#check UnitaryCapacity.Selection.trace_target
#print axioms UnitaryCapacity.Selection.trace_target
#check UnitaryCapacity.Selection.encoder_exists
#print axioms UnitaryCapacity.Selection.encoder_exists

-- Separation
#check UnitaryCapacity.Separation.injective
#print axioms UnitaryCapacity.Separation.injective
#check UnitaryCapacity.Separation.lower
#print axioms UnitaryCapacity.Separation.lower

-- Sequences
#check UnitaryCapacity.Sequences.diagonal
#print axioms UnitaryCapacity.Sequences.diagonal
#check UnitaryCapacity.Sequences.codes
#print axioms UnitaryCapacity.Sequences.codes

-- SharpPacking
#check UnitaryCapacity.SharpPacking.cost
#print axioms UnitaryCapacity.SharpPacking.cost
#check UnitaryCapacity.SharpPacking.lift
#print axioms UnitaryCapacity.SharpPacking.lift
#check UnitaryCapacity.SharpPacking.minimum
#print axioms UnitaryCapacity.SharpPacking.minimum
#check UnitaryCapacity.SharpPacking.iff_domination
#print axioms UnitaryCapacity.SharpPacking.iff_domination

-- Shrinking
#check UnitaryCapacity.Shrinking.bins
#print axioms UnitaryCapacity.Shrinking.bins
#check UnitaryCapacity.Shrinking.comparison
#print axioms UnitaryCapacity.Shrinking.comparison
#check UnitaryCapacity.Shrinking.window
#print axioms UnitaryCapacity.Shrinking.window

-- SignalRates
#check UnitaryCapacity.SignalRates.rates
#print axioms UnitaryCapacity.SignalRates.rates
#check UnitaryCapacity.SignalRates.test
#print axioms UnitaryCapacity.SignalRates.test
#check UnitaryCapacity.SignalRates.value
#print axioms UnitaryCapacity.SignalRates.value
#check UnitaryCapacity.SignalRates.interval
#print axioms UnitaryCapacity.SignalRates.interval

-- Signs
#check UnitaryCapacity.Signs.flip
#print axioms UnitaryCapacity.Signs.flip
#check UnitaryCapacity.Signs.cancel
#print axioms UnitaryCapacity.Signs.cancel
#check UnitaryCapacity.Signs.term
#print axioms UnitaryCapacity.Signs.term
#check UnitaryCapacity.Signs.first
#print axioms UnitaryCapacity.Signs.first
#check UnitaryCapacity.Signs.energy
#print axioms UnitaryCapacity.Signs.energy
#check UnitaryCapacity.Signs.disjoint_left
#print axioms UnitaryCapacity.Signs.disjoint_left
#check UnitaryCapacity.Signs.orthogonal
#print axioms UnitaryCapacity.Signs.orthogonal
#check UnitaryCapacity.Signs.cross
#print axioms UnitaryCapacity.Signs.cross
#check UnitaryCapacity.Signs.four
#print axioms UnitaryCapacity.Signs.four
#check UnitaryCapacity.Signs.expand
#print axioms UnitaryCapacity.Signs.expand
#check UnitaryCapacity.Signs.second
#print axioms UnitaryCapacity.Signs.second

-- SignsLocal
#check UnitaryCapacity.SignsLocal.noise
#print axioms UnitaryCapacity.SignsLocal.noise
#check UnitaryCapacity.SignsLocal.reply
#print axioms UnitaryCapacity.SignsLocal.reply
#check UnitaryCapacity.SignsLocal.distribution
#print axioms UnitaryCapacity.SignsLocal.distribution
#check UnitaryCapacity.SignsLocal.one
#print axioms UnitaryCapacity.SignsLocal.one
#check UnitaryCapacity.SignsLocal.average
#print axioms UnitaryCapacity.SignsLocal.average
#check UnitaryCapacity.SignsLocal.smooth
#print axioms UnitaryCapacity.SignsLocal.smooth
#check UnitaryCapacity.SignsLocal.card
#print axioms UnitaryCapacity.SignsLocal.card
#check UnitaryCapacity.SignsLocal.strict
#print axioms UnitaryCapacity.SignsLocal.strict
#check UnitaryCapacity.SignsLocal.total
#print axioms UnitaryCapacity.SignsLocal.total
#check UnitaryCapacity.SignsLocal.header
#print axioms UnitaryCapacity.SignsLocal.header

-- SinglePrivate
#check UnitaryCapacity.SinglePrivate.gap
#print axioms UnitaryCapacity.SinglePrivate.gap

-- SingleSite
#check UnitaryCapacity.SingleSite.lift
#print axioms UnitaryCapacity.SingleSite.lift
#check UnitaryCapacity.SingleSite.lift_eq
#print axioms UnitaryCapacity.SingleSite.lift_eq
#check UnitaryCapacity.SingleSite.strict
#print axioms UnitaryCapacity.SingleSite.strict
#check UnitaryCapacity.SingleSite.optimized
#print axioms UnitaryCapacity.SingleSite.optimized
#check UnitaryCapacity.SingleSite.powers
#print axioms UnitaryCapacity.SingleSite.powers

-- SingleTensor
#check UnitaryCapacity.SingleTensor.scalar
#print axioms UnitaryCapacity.SingleTensor.scalar
#check UnitaryCapacity.SingleTensor.entropy_product
#print axioms UnitaryCapacity.SingleTensor.entropy_product
#check UnitaryCapacity.SingleTensor.coherent_product
#print axioms UnitaryCapacity.SingleTensor.coherent_product

-- Site
#check UnitaryCapacity.Site.Witness
#print axioms UnitaryCapacity.Site.Witness
#check UnitaryCapacity.Site.Witness.mk
#print axioms UnitaryCapacity.Site.Witness.mk
#check UnitaryCapacity.Site.Witness.U
#print axioms UnitaryCapacity.Site.Witness.U
#check UnitaryCapacity.Site.Witness.F
#print axioms UnitaryCapacity.Site.Witness.F
#check UnitaryCapacity.Site.Witness.finF
#print axioms UnitaryCapacity.Site.Witness.finF
#check UnitaryCapacity.Site.Witness.decF
#print axioms UnitaryCapacity.Site.Witness.decF
#check UnitaryCapacity.Site.Witness.L
#print axioms UnitaryCapacity.Site.Witness.L
#check UnitaryCapacity.Site.Witness.θ
#print axioms UnitaryCapacity.Site.Witness.θ
#check UnitaryCapacity.Site.Witness.r
#print axioms UnitaryCapacity.Site.Witness.r
#check UnitaryCapacity.Site.Witness.I
#print axioms UnitaryCapacity.Site.Witness.I
#check UnitaryCapacity.Site.Witness.finI
#print axioms UnitaryCapacity.Site.Witness.finI
#check UnitaryCapacity.Site.Witness.decI
#print axioms UnitaryCapacity.Site.Witness.decI
#check UnitaryCapacity.Site.Witness.Y
#print axioms UnitaryCapacity.Site.Witness.Y
#check UnitaryCapacity.Site.Witness.finY
#print axioms UnitaryCapacity.Site.Witness.finY
#check UnitaryCapacity.Site.Witness.decY
#print axioms UnitaryCapacity.Site.Witness.decY
#check UnitaryCapacity.Site.Witness.neY
#print axioms UnitaryCapacity.Site.Witness.neY
#check UnitaryCapacity.Site.Witness.D
#print axioms UnitaryCapacity.Site.Witness.D
#check UnitaryCapacity.Site.Witness.R
#print axioms UnitaryCapacity.Site.Witness.R
#check UnitaryCapacity.Site.Witness.V
#print axioms UnitaryCapacity.Site.Witness.V
#check UnitaryCapacity.Site.Witness.G
#print axioms UnitaryCapacity.Site.Witness.G
#check UnitaryCapacity.Site.Witness.a
#print axioms UnitaryCapacity.Site.Witness.a
#check UnitaryCapacity.Site.Witness.q
#print axioms UnitaryCapacity.Site.Witness.q
#check UnitaryCapacity.Site.Witness.tpK
#print axioms UnitaryCapacity.Site.Witness.tpK
#check UnitaryCapacity.Site.Witness.left
#print axioms UnitaryCapacity.Site.Witness.left
#check UnitaryCapacity.Site.Witness.right
#print axioms UnitaryCapacity.Site.Witness.right
#check UnitaryCapacity.Site.Witness.aligned
#print axioms UnitaryCapacity.Site.Witness.aligned
#check UnitaryCapacity.Site.Witness.tp
#print axioms UnitaryCapacity.Site.Witness.tp
#check UnitaryCapacity.Site.Witness.faithful
#print axioms UnitaryCapacity.Site.Witness.faithful
#check UnitaryCapacity.Site.Witness.normalized
#print axioms UnitaryCapacity.Site.Witness.normalized
#check UnitaryCapacity.Site.Witness.receiver
#print axioms UnitaryCapacity.Site.Witness.receiver
#check UnitaryCapacity.Site.Witness.weights
#print axioms UnitaryCapacity.Site.Witness.weights
#check UnitaryCapacity.Site.Witness.diagonal
#print axioms UnitaryCapacity.Site.Witness.diagonal
#check UnitaryCapacity.Site.Witness.stationarity
#print axioms UnitaryCapacity.Site.Witness.stationarity
#check UnitaryCapacity.Site.Witness.at_ref
#print axioms UnitaryCapacity.Site.Witness.at_ref
#check UnitaryCapacity.Site.Witness.surjective
#print axioms UnitaryCapacity.Site.Witness.surjective
#check UnitaryCapacity.Site.Witness.dimension
#print axioms UnitaryCapacity.Site.Witness.dimension
#check UnitaryCapacity.Site.Witness.dual
#print axioms UnitaryCapacity.Site.Witness.dual
#check UnitaryCapacity.Site.Witness.selfD
#print axioms UnitaryCapacity.Site.Witness.selfD
#check UnitaryCapacity.Site.Witness.selfR
#print axioms UnitaryCapacity.Site.Witness.selfR
#check UnitaryCapacity.Site.Witness.definite
#print axioms UnitaryCapacity.Site.Witness.definite
#check UnitaryCapacity.Site.Witness.total
#print axioms UnitaryCapacity.Site.Witness.total
#check UnitaryCapacity.Site.Witness.uniform
#print axioms UnitaryCapacity.Site.Witness.uniform
#check UnitaryCapacity.Site.Witness.majorant
#print axioms UnitaryCapacity.Site.Witness.majorant
#check UnitaryCapacity.Site.Witness.two_copy
#print axioms UnitaryCapacity.Site.Witness.two_copy
#check UnitaryCapacity.Site.Witness.start
#print axioms UnitaryCapacity.Site.Witness.start
#check UnitaryCapacity.Site.Witness.finish
#print axioms UnitaryCapacity.Site.Witness.finish
#check UnitaryCapacity.Site.Witness.start_total
#print axioms UnitaryCapacity.Site.Witness.start_total
#check UnitaryCapacity.Site.Witness.finish_total
#print axioms UnitaryCapacity.Site.Witness.finish_total
#check UnitaryCapacity.Site.Witness.transition
#print axioms UnitaryCapacity.Site.Witness.transition
#check UnitaryCapacity.Site.comparison
#print axioms UnitaryCapacity.Site.comparison

-- SiteMoments
#check UnitaryCapacity.SiteMoments.p
#print axioms UnitaryCapacity.SiteMoments.p
#check UnitaryCapacity.SiteMoments.q
#print axioms UnitaryCapacity.SiteMoments.q
#check UnitaryCapacity.SiteMoments.basis
#print axioms UnitaryCapacity.SiteMoments.basis
#check UnitaryCapacity.SiteMoments.left
#print axioms UnitaryCapacity.SiteMoments.left
#check UnitaryCapacity.SiteMoments.right
#print axioms UnitaryCapacity.SiteMoments.right
#check UnitaryCapacity.SiteMoments.recv_eq
#print axioms UnitaryCapacity.SiteMoments.recv_eq
#check UnitaryCapacity.SiteMoments.env_eq
#print axioms UnitaryCapacity.SiteMoments.env_eq
#check UnitaryCapacity.SiteMoments.p_pos
#print axioms UnitaryCapacity.SiteMoments.p_pos
#check UnitaryCapacity.SiteMoments.q_pos
#print axioms UnitaryCapacity.SiteMoments.q_pos
#check UnitaryCapacity.SiteMoments.p_sum
#print axioms UnitaryCapacity.SiteMoments.p_sum
#check UnitaryCapacity.SiteMoments.q_sum
#print axioms UnitaryCapacity.SiteMoments.q_sum
#check UnitaryCapacity.SiteMoments.p_le
#print axioms UnitaryCapacity.SiteMoments.p_le
#check UnitaryCapacity.SiteMoments.q_le
#print axioms UnitaryCapacity.SiteMoments.q_le
#check UnitaryCapacity.SiteMoments.recv_entropy
#print axioms UnitaryCapacity.SiteMoments.recv_entropy
#check UnitaryCapacity.SiteMoments.env_entropy
#print axioms UnitaryCapacity.SiteMoments.env_entropy
#check UnitaryCapacity.SiteMoments.rank
#print axioms UnitaryCapacity.SiteMoments.rank
#check UnitaryCapacity.SiteMoments.surprisal
#print axioms UnitaryCapacity.SiteMoments.surprisal
#check UnitaryCapacity.SiteMoments.tilt
#print axioms UnitaryCapacity.SiteMoments.tilt

-- Spectral
#check UnitaryCapacity.Spectral.diagR
#print axioms UnitaryCapacity.Spectral.diagR
#check UnitaryCapacity.Spectral.entropy
#print axioms UnitaryCapacity.Spectral.entropy
#check UnitaryCapacity.Spectral.rel
#print axioms UnitaryCapacity.Spectral.rel
#check UnitaryCapacity.Spectral.diagR_self
#print axioms UnitaryCapacity.Spectral.diagR_self
#check UnitaryCapacity.Spectral.diagonalize
#print axioms UnitaryCapacity.Spectral.diagonalize
#check UnitaryCapacity.Spectral.fc_diag
#print axioms UnitaryCapacity.Spectral.fc_diag
#check UnitaryCapacity.Spectral.right_unitary
#print axioms UnitaryCapacity.Spectral.right_unitary
#check UnitaryCapacity.Spectral.left_unitary
#print axioms UnitaryCapacity.Spectral.left_unitary
#check UnitaryCapacity.Spectral.diag_action
#print axioms UnitaryCapacity.Spectral.diag_action
#check UnitaryCapacity.Spectral.fc_action
#print axioms UnitaryCapacity.Spectral.fc_action
#check UnitaryCapacity.Spectral.spectral_fc
#print axioms UnitaryCapacity.Spectral.spectral_fc
#check UnitaryCapacity.Spectral.unit_trace
#print axioms UnitaryCapacity.Spectral.unit_trace
#check UnitaryCapacity.Spectral.spectrum_sum
#print axioms UnitaryCapacity.Spectral.spectrum_sum
#check UnitaryCapacity.Spectral.entropy_formula
#print axioms UnitaryCapacity.Spectral.entropy_formula
#check UnitaryCapacity.Spectral.entropy_eigen
#print axioms UnitaryCapacity.Spectral.entropy_eigen
#check UnitaryCapacity.Spectral.spectrum_norm
#print axioms UnitaryCapacity.Spectral.spectrum_norm
#check UnitaryCapacity.Spectral.eigen_bound
#print axioms UnitaryCapacity.Spectral.eigen_bound
#check UnitaryCapacity.Spectral.norm_le_trace
#print axioms UnitaryCapacity.Spectral.norm_le_trace
#check UnitaryCapacity.Spectral.op_le_hs
#print axioms UnitaryCapacity.Spectral.op_le_hs
#check UnitaryCapacity.Spectral.eigen_sq
#print axioms UnitaryCapacity.Spectral.eigen_sq
#check UnitaryCapacity.Spectral.purity_le_one
#print axioms UnitaryCapacity.Spectral.purity_le_one
#check UnitaryCapacity.Spectral.diagR_sub
#print axioms UnitaryCapacity.Spectral.diagR_sub
#check UnitaryCapacity.Spectral.scalar_form
#print axioms UnitaryCapacity.Spectral.scalar_form
#check UnitaryCapacity.Spectral.upper
#print axioms UnitaryCapacity.Spectral.upper
#check UnitaryCapacity.Spectral.lower
#print axioms UnitaryCapacity.Spectral.lower
#check UnitaryCapacity.Spectral.square_upper
#print axioms UnitaryCapacity.Spectral.square_upper
#check UnitaryCapacity.Spectral.of_floor
#print axioms UnitaryCapacity.Spectral.of_floor
#check UnitaryCapacity.Spectral.strict_perturbation
#print axioms UnitaryCapacity.Spectral.strict_perturbation
#check UnitaryCapacity.Spectral.scalar_mono
#print axioms UnitaryCapacity.Spectral.scalar_mono
#check UnitaryCapacity.Spectral.expectation_upper
#print axioms UnitaryCapacity.Spectral.expectation_upper
#check UnitaryCapacity.Spectral.expectation_abs
#print axioms UnitaryCapacity.Spectral.expectation_abs
#check UnitaryCapacity.Spectral.scalar_const
#print axioms UnitaryCapacity.Spectral.scalar_const
#check UnitaryCapacity.Spectral.entropy_diagonal
#print axioms UnitaryCapacity.Spectral.entropy_diagonal
#check UnitaryCapacity.Spectral.trace_spectral
#print axioms UnitaryCapacity.Spectral.trace_spectral
#check UnitaryCapacity.Spectral.diagonal_trace
#print axioms UnitaryCapacity.Spectral.diagonal_trace
#check UnitaryCapacity.Spectral.fc_diagonal
#print axioms UnitaryCapacity.Spectral.fc_diagonal
#check UnitaryCapacity.Spectral.rel_self
#print axioms UnitaryCapacity.Spectral.rel_self

-- SpectralTest
#check UnitaryCapacity.SpectralTest.resolution
#print axioms UnitaryCapacity.SpectralTest.resolution
#check UnitaryCapacity.SpectralTest.positive
#print axioms UnitaryCapacity.SpectralTest.positive
#check UnitaryCapacity.SpectralTest.apply_weights
#print axioms UnitaryCapacity.SpectralTest.apply_weights
#check UnitaryCapacity.SpectralTest.total
#print axioms UnitaryCapacity.SpectralTest.total
#check UnitaryCapacity.SpectralTest.apply_real
#print axioms UnitaryCapacity.SpectralTest.apply_real
#check UnitaryCapacity.SpectralTest.average_inv
#print axioms UnitaryCapacity.SpectralTest.average_inv
#check UnitaryCapacity.SpectralTest.average_log
#print axioms UnitaryCapacity.SpectralTest.average_log
#check UnitaryCapacity.SpectralTest.test_log
#print axioms UnitaryCapacity.SpectralTest.test_log
#check UnitaryCapacity.SpectralTest.receiver_square
#print axioms UnitaryCapacity.SpectralTest.receiver_square

-- Stability
#check UnitaryCapacity.Stability.optimizer
#print axioms UnitaryCapacity.Stability.optimizer
#check UnitaryCapacity.Stability.values
#print axioms UnitaryCapacity.Stability.values
#check UnitaryCapacity.Stability.unitary
#print axioms UnitaryCapacity.Stability.unitary

-- Stationary
#check UnitaryCapacity.Stationary.recvL
#print axioms UnitaryCapacity.Stationary.recvL
#check UnitaryCapacity.Stationary.recv_self
#print axioms UnitaryCapacity.Stationary.recv_self
#check UnitaryCapacity.Stationary.envL
#print axioms UnitaryCapacity.Stationary.envL
#check UnitaryCapacity.Stationary.env_self
#print axioms UnitaryCapacity.Stationary.env_self
#check UnitaryCapacity.Stationary.env_pos
#print axioms UnitaryCapacity.Stationary.env_pos
#check UnitaryCapacity.Stationary.log_self
#print axioms UnitaryCapacity.Stationary.log_self
#check UnitaryCapacity.Stationary.coherent
#print axioms UnitaryCapacity.Stationary.coherent
#check UnitaryCapacity.Stationary.tangent
#print axioms UnitaryCapacity.Stationary.tangent
#check UnitaryCapacity.Stationary.tangent_apply
#print axioms UnitaryCapacity.Stationary.tangent_apply
#check UnitaryCapacity.Stationary.tangent_real
#print axioms UnitaryCapacity.Stationary.tangent_real
#check UnitaryCapacity.Stationary.coherent_eq
#print axioms UnitaryCapacity.Stationary.coherent_eq
#check UnitaryCapacity.Stationary.tangent_at
#print axioms UnitaryCapacity.Stationary.tangent_at
#check UnitaryCapacity.Stationary.coherent_le
#print axioms UnitaryCapacity.Stationary.coherent_le
#check UnitaryCapacity.Stationary.hsSq_scale
#print axioms UnitaryCapacity.Stationary.hsSq_scale
#check UnitaryCapacity.Stationary.small_parameter
#print axioms UnitaryCapacity.Stationary.small_parameter
#check UnitaryCapacity.Stationary.positive_step
#print axioms UnitaryCapacity.Stationary.positive_step
#check UnitaryCapacity.Stationary.direction_le
#print axioms UnitaryCapacity.Stationary.direction_le
#check UnitaryCapacity.Stationary.extend_linear
#print axioms UnitaryCapacity.Stationary.extend_linear
#check UnitaryCapacity.Stationary.stationary
#print axioms UnitaryCapacity.Stationary.stationary

-- Strict
#check UnitaryCapacity.Strict.mix
#print axioms UnitaryCapacity.Strict.mix
#check UnitaryCapacity.Strict.minorize
#print axioms UnitaryCapacity.Strict.minorize
#check UnitaryCapacity.Strict.split_povm
#print axioms UnitaryCapacity.Strict.split_povm
#check UnitaryCapacity.Strict.strict_dpi
#print axioms UnitaryCapacity.Strict.strict_dpi
#check UnitaryCapacity.Strict.strict_upper
#print axioms UnitaryCapacity.Strict.strict_upper
#check UnitaryCapacity.Strict.recv_inj
#print axioms UnitaryCapacity.Strict.recv_inj
#check UnitaryCapacity.Strict.joint_injective
#print axioms UnitaryCapacity.Strict.joint_injective
#check UnitaryCapacity.Strict.unique_product
#print axioms UnitaryCapacity.Strict.unique_product

-- Strip
#check UnitaryCapacity.Strip.phase
#print axioms UnitaryCapacity.Strip.phase
#check UnitaryCapacity.Strip.wave
#print axioms UnitaryCapacity.Strip.wave
#check UnitaryCapacity.Strip.phase_norm
#print axioms UnitaryCapacity.Strip.phase_norm
#check UnitaryCapacity.Strip.wave_bdd
#print axioms UnitaryCapacity.Strip.wave_bdd
#check UnitaryCapacity.Strip.wave_bounded
#print axioms UnitaryCapacity.Strip.wave_bounded
#check UnitaryCapacity.Strip.right_slope
#print axioms UnitaryCapacity.Strip.right_slope
#check UnitaryCapacity.Strip.wave_derivative
#print axioms UnitaryCapacity.Strip.wave_derivative
#check UnitaryCapacity.Strip.trace_contraction
#print axioms UnitaryCapacity.Strip.trace_contraction
#check UnitaryCapacity.Strip.twist
#print axioms UnitaryCapacity.Strip.twist
#check UnitaryCapacity.Strip.unit_hs
#print axioms UnitaryCapacity.Strip.unit_hs
#check UnitaryCapacity.Strip.unit_norm
#print axioms UnitaryCapacity.Strip.unit_norm
#check UnitaryCapacity.Strip.left
#print axioms UnitaryCapacity.Strip.left
#check UnitaryCapacity.Strip.drop_phase
#print axioms UnitaryCapacity.Strip.drop_phase
#check UnitaryCapacity.Strip.right
#print axioms UnitaryCapacity.Strip.right
#check UnitaryCapacity.Strip.terms
#print axioms UnitaryCapacity.Strip.terms
#check UnitaryCapacity.Strip.rates
#print axioms UnitaryCapacity.Strip.rates
#check UnitaryCapacity.Strip.multilinear
#print axioms UnitaryCapacity.Strip.multilinear
#check UnitaryCapacity.Strip.phase_sum
#print axioms UnitaryCapacity.Strip.phase_sum
#check UnitaryCapacity.Strip.expand
#print axioms UnitaryCapacity.Strip.expand
#check UnitaryCapacity.Strip.eval_zero
#print axioms UnitaryCapacity.Strip.eval_zero
#check UnitaryCapacity.Strip.column_outer
#print axioms UnitaryCapacity.Strip.column_outer
#check UnitaryCapacity.Strip.first_variation
#print axioms UnitaryCapacity.Strip.first_variation
#check UnitaryCapacity.Strip.eigen_linear
#print axioms UnitaryCapacity.Strip.eigen_linear
#check UnitaryCapacity.Strip.against_trial
#print axioms UnitaryCapacity.Strip.against_trial
#check UnitaryCapacity.Strip.remove_epsilon
#print axioms UnitaryCapacity.Strip.remove_epsilon
#check UnitaryCapacity.Strip.comparison
#print axioms UnitaryCapacity.Strip.comparison
#check UnitaryCapacity.Strip.conditional_sum
#print axioms UnitaryCapacity.Strip.conditional_sum
#check UnitaryCapacity.Strip.conditional_test
#print axioms UnitaryCapacity.Strip.conditional_test
#check UnitaryCapacity.Strip.fixed_null
#print axioms UnitaryCapacity.Strip.fixed_null
#check UnitaryCapacity.Strip.tensor_definite
#print axioms UnitaryCapacity.Strip.tensor_definite
#check UnitaryCapacity.Strip.product_comparison
#print axioms UnitaryCapacity.Strip.product_comparison

-- Strong
#check UnitaryCapacity.Strong.branch
#print axioms UnitaryCapacity.Strong.branch
#check UnitaryCapacity.Strong.finite
#print axioms UnitaryCapacity.Strong.finite
#check UnitaryCapacity.Strong.absorb
#print axioms UnitaryCapacity.Strong.absorb
#check UnitaryCapacity.Strong.exponential
#print axioms UnitaryCapacity.Strong.exponential

-- Tilt
#check UnitaryCapacity.Tilt.scalar
#print axioms UnitaryCapacity.Tilt.scalar
#check UnitaryCapacity.Tilt.choose_step
#print axioms UnitaryCapacity.Tilt.choose_step
#check UnitaryCapacity.Tilt.pointwise
#print axioms UnitaryCapacity.Tilt.pointwise
#check UnitaryCapacity.Tilt.tail
#print axioms UnitaryCapacity.Tilt.tail
#check UnitaryCapacity.Tilt.independent
#print axioms UnitaryCapacity.Tilt.independent
#check UnitaryCapacity.Tilt.iid
#print axioms UnitaryCapacity.Tilt.iid

-- Traceless
#check UnitaryCapacity.Traceless.space
#print axioms UnitaryCapacity.Traceless.space
#check UnitaryCapacity.Traceless.assemble
#print axioms UnitaryCapacity.Traceless.assemble
#check UnitaryCapacity.Traceless.assemble_inj
#print axioms UnitaryCapacity.Traceless.assemble_inj
#check UnitaryCapacity.Traceless.assemble_surj
#print axioms UnitaryCapacity.Traceless.assemble_surj
#check UnitaryCapacity.Traceless.dim
#print axioms UnitaryCapacity.Traceless.dim
#check UnitaryCapacity.Traceless.basis_exists
#print axioms UnitaryCapacity.Traceless.basis_exists

-- TraceNorm
#check UnitaryCapacity.TraceNorm.traceNorm
#print axioms UnitaryCapacity.TraceNorm.traceNorm
#check UnitaryCapacity.TraceNorm.nonneg
#print axioms UnitaryCapacity.TraceNorm.nonneg
#check UnitaryCapacity.TraceNorm.norm_contract
#print axioms UnitaryCapacity.TraceNorm.norm_contract
#check UnitaryCapacity.TraceNorm.dual_test
#print axioms UnitaryCapacity.TraceNorm.dual_test
#check UnitaryCapacity.TraceNorm.factor
#print axioms UnitaryCapacity.TraceNorm.factor
#check UnitaryCapacity.TraceNorm.trace_le
#print axioms UnitaryCapacity.TraceNorm.trace_le
#check UnitaryCapacity.TraceNorm.represent
#print axioms UnitaryCapacity.TraceNorm.represent
#check UnitaryCapacity.TraceNorm.norm_test
#print axioms UnitaryCapacity.TraceNorm.norm_test
#check UnitaryCapacity.TraceNorm.pairing
#print axioms UnitaryCapacity.TraceNorm.pairing
#check UnitaryCapacity.TraceNorm.switches
#print axioms UnitaryCapacity.TraceNorm.switches
#check UnitaryCapacity.TraceNorm.diamond
#print axioms UnitaryCapacity.TraceNorm.diamond

-- TraceProduct
#check UnitaryCapacity.TraceProduct.first
#print axioms UnitaryCapacity.TraceProduct.first
#check UnitaryCapacity.TraceProduct.last
#print axioms UnitaryCapacity.TraceProduct.last
#check UnitaryCapacity.TraceProduct.lower
#print axioms UnitaryCapacity.TraceProduct.lower

-- TraceReduction
#check UnitaryCapacity.TraceReduction.strip
#print axioms UnitaryCapacity.TraceReduction.strip
#check UnitaryCapacity.TraceReduction.columns
#print axioms UnitaryCapacity.TraceReduction.columns
#check UnitaryCapacity.TraceReduction.weight
#print axioms UnitaryCapacity.TraceReduction.weight
#check UnitaryCapacity.TraceReduction.all_sums
#print axioms UnitaryCapacity.TraceReduction.all_sums
#check UnitaryCapacity.TraceReduction.trace_sum_bound
#print axioms UnitaryCapacity.TraceReduction.trace_sum_bound
#check UnitaryCapacity.TraceReduction.reduction
#print axioms UnitaryCapacity.TraceReduction.reduction
#check UnitaryCapacity.TraceReduction.stabilized
#print axioms UnitaryCapacity.TraceReduction.stabilized
#check UnitaryCapacity.TraceReduction.from_choi
#print axioms UnitaryCapacity.TraceReduction.from_choi

-- Transport
#check UnitaryCapacity.Transport.Q₁
#print axioms UnitaryCapacity.Transport.Q₁
#check UnitaryCapacity.Transport.value
#print axioms UnitaryCapacity.Transport.value
#check UnitaryCapacity.Transport.maximizing
#print axioms UnitaryCapacity.Transport.maximizing
#check UnitaryCapacity.Transport.coherent_eq_recv
#print axioms UnitaryCapacity.Transport.coherent_eq_recv
#check UnitaryCapacity.Transport.coherent_rotate
#print axioms UnitaryCapacity.Transport.coherent_rotate
#check UnitaryCapacity.Transport.aligned
#print axioms UnitaryCapacity.Transport.aligned
#check UnitaryCapacity.Transport.optimized_eq
#print axioms UnitaryCapacity.Transport.optimized_eq
#check UnitaryCapacity.Transport.prod_recv_eq
#print axioms UnitaryCapacity.Transport.prod_recv_eq
#check UnitaryCapacity.Transport.prod_rotate
#print axioms UnitaryCapacity.Transport.prod_rotate
#check UnitaryCapacity.Transport.unitary_tensor
#print axioms UnitaryCapacity.Transport.unitary_tensor
#check UnitaryCapacity.Transport.prod_aligned
#print axioms UnitaryCapacity.Transport.prod_aligned

-- Typical
#check UnitaryCapacity.Typical.iid_sum
#print axioms UnitaryCapacity.Typical.iid_sum
#check UnitaryCapacity.Typical.centered
#print axioms UnitaryCapacity.Typical.centered
#check UnitaryCapacity.Typical.unroll
#print axioms UnitaryCapacity.Typical.unroll
#check UnitaryCapacity.Typical.receiver
#print axioms UnitaryCapacity.Typical.receiver
#check UnitaryCapacity.Typical.environment
#print axioms UnitaryCapacity.Typical.environment
#check UnitaryCapacity.Typical.cardinality
#print axioms UnitaryCapacity.Typical.cardinality

-- UniformBound
#check UnitaryCapacity.UniformBound.estimate
#print axioms UnitaryCapacity.UniformBound.estimate
#check UnitaryCapacity.UniformBound.branch
#print axioms UnitaryCapacity.UniformBound.branch

-- UniformCode
#check UnitaryCapacity.UniformCode.estimate
#print axioms UnitaryCapacity.UniformCode.estimate
#check UnitaryCapacity.UniformCode.budget
#print axioms UnitaryCapacity.UniformCode.budget
#check UnitaryCapacity.UniformCode.finite
#print axioms UnitaryCapacity.UniformCode.finite

-- UniformGap
#check UnitaryCapacity.UniformGap.upper
#print axioms UnitaryCapacity.UniformGap.upper
#check UnitaryCapacity.UniformGap.energy
#print axioms UnitaryCapacity.UniformGap.energy
#check UnitaryCapacity.UniformGap.bound
#print axioms UnitaryCapacity.UniformGap.bound
#check UnitaryCapacity.UniformGap.parity
#print axioms UnitaryCapacity.UniformGap.parity

-- UniformLaw
#check UnitaryCapacity.UniformLaw.cost_le
#print axioms UnitaryCapacity.UniformLaw.cost_le
#check UnitaryCapacity.UniformLaw.tilted
#print axioms UnitaryCapacity.UniformLaw.tilted
#check UnitaryCapacity.UniformLaw.total
#print axioms UnitaryCapacity.UniformLaw.total
#check UnitaryCapacity.UniformLaw.tail
#print axioms UnitaryCapacity.UniformLaw.tail

-- UniformMoment
#check UnitaryCapacity.UniformMoment.at_reference
#print axioms UnitaryCapacity.UniformMoment.at_reference
#check UnitaryCapacity.UniformMoment.dominated
#print axioms UnitaryCapacity.UniformMoment.dominated

-- UniformRisk
#check UnitaryCapacity.UniformRisk.exceptional
#print axioms UnitaryCapacity.UniformRisk.exceptional
#check UnitaryCapacity.UniformRisk.receiver
#print axioms UnitaryCapacity.UniformRisk.receiver

-- UniformSites
#check UnitaryCapacity.UniformSites.align
#print axioms UnitaryCapacity.UniformSites.align
#check UnitaryCapacity.UniformSites.high
#print axioms UnitaryCapacity.UniformSites.high
#check UnitaryCapacity.UniformSites.low
#print axioms UnitaryCapacity.UniformSites.low

-- UniformTail
#check UnitaryCapacity.UniformTail.cost
#print axioms UnitaryCapacity.UniformTail.cost
#check UnitaryCapacity.UniformTail.step
#print axioms UnitaryCapacity.UniformTail.step
#check UnitaryCapacity.UniformTail.loss
#print axioms UnitaryCapacity.UniformTail.loss
#check UnitaryCapacity.UniformTail.step_pos
#print axioms UnitaryCapacity.UniformTail.step_pos
#check UnitaryCapacity.UniformTail.step_half
#print axioms UnitaryCapacity.UniformTail.step_half
#check UnitaryCapacity.UniformTail.spend
#print axioms UnitaryCapacity.UniformTail.spend
#check UnitaryCapacity.UniformTail.nonnegative
#print axioms UnitaryCapacity.UniformTail.nonnegative
#check UnitaryCapacity.UniformTail.upper
#print axioms UnitaryCapacity.UniformTail.upper
#check UnitaryCapacity.UniformTail.weight
#print axioms UnitaryCapacity.UniformTail.weight
#check UnitaryCapacity.UniformTail.pair
#print axioms UnitaryCapacity.UniformTail.pair
#check UnitaryCapacity.UniformTail.factored
#print axioms UnitaryCapacity.UniformTail.factored
#check UnitaryCapacity.UniformTail.rare
#print axioms UnitaryCapacity.UniformTail.rare

-- UnitaryNoise
#check UnitaryCapacity.UnitaryNoise.kraus
#print axioms UnitaryCapacity.UnitaryNoise.kraus
#check UnitaryCapacity.UnitaryNoise.single
#print axioms UnitaryCapacity.UnitaryNoise.single
#check UnitaryCapacity.UnitaryNoise.bound
#print axioms UnitaryCapacity.UnitaryNoise.bound

-- Variation
#check UnitaryCapacity.Variation.maximum
#print axioms UnitaryCapacity.Variation.maximum
#check UnitaryCapacity.Variation.expansion
#print axioms UnitaryCapacity.Variation.expansion
#check UnitaryCapacity.Variation.receiver
#print axioms UnitaryCapacity.Variation.receiver
#check UnitaryCapacity.Variation.amplified
#print axioms UnitaryCapacity.Variation.amplified
#check UnitaryCapacity.Variation.root
#print axioms UnitaryCapacity.Variation.root
#check UnitaryCapacity.Variation.pair
#print axioms UnitaryCapacity.Variation.pair
#check UnitaryCapacity.Variation.environment
#print axioms UnitaryCapacity.Variation.environment
#check UnitaryCapacity.Variation.value
#print axioms UnitaryCapacity.Variation.value
#check UnitaryCapacity.Variation.joint
#print axioms UnitaryCapacity.Variation.joint
#check UnitaryCapacity.Variation.optimizer
#print axioms UnitaryCapacity.Variation.optimizer

-- Walsh
#check UnitaryCapacity.Walsh.Slot
#print axioms UnitaryCapacity.Walsh.Slot
#check UnitaryCapacity.Walsh.oneBit
#print axioms UnitaryCapacity.Walsh.oneBit
#check UnitaryCapacity.Walsh.hit
#print axioms UnitaryCapacity.Walsh.hit
#check UnitaryCapacity.Walsh.χ
#print axioms UnitaryCapacity.Walsh.χ
#check UnitaryCapacity.Walsh.turn
#print axioms UnitaryCapacity.Walsh.turn
#check UnitaryCapacity.Walsh.projection
#print axioms UnitaryCapacity.Walsh.projection
#check UnitaryCapacity.Walsh.delete
#print axioms UnitaryCapacity.Walsh.delete
#check UnitaryCapacity.Walsh.fourier
#print axioms UnitaryCapacity.Walsh.fourier
#check UnitaryCapacity.Walsh.toggle_twice
#print axioms UnitaryCapacity.Walsh.toggle_twice
#check UnitaryCapacity.Walsh.interchange
#print axioms UnitaryCapacity.Walsh.interchange
#check UnitaryCapacity.Walsh.swap
#print axioms UnitaryCapacity.Walsh.swap
#check UnitaryCapacity.Walsh.turn_sum
#print axioms UnitaryCapacity.Walsh.turn_sum
#check UnitaryCapacity.Walsh.turn_twice
#print axioms UnitaryCapacity.Walsh.turn_twice
#check UnitaryCapacity.Walsh.xor
#print axioms UnitaryCapacity.Walsh.xor
#check UnitaryCapacity.Walsh.sym
#print axioms UnitaryCapacity.Walsh.sym
#check UnitaryCapacity.Walsh.zero
#print axioms UnitaryCapacity.Walsh.zero
#check UnitaryCapacity.Walsh.square
#print axioms UnitaryCapacity.Walsh.square
#check UnitaryCapacity.Walsh.flip
#print axioms UnitaryCapacity.Walsh.flip
#check UnitaryCapacity.Walsh.hit_axis
#print axioms UnitaryCapacity.Walsh.hit_axis
#check UnitaryCapacity.Walsh.hit_toggle
#print axioms UnitaryCapacity.Walsh.hit_toggle
#check UnitaryCapacity.Walsh.hit_both
#print axioms UnitaryCapacity.Walsh.hit_both
#check UnitaryCapacity.Walsh.loss
#print axioms UnitaryCapacity.Walsh.loss
#check UnitaryCapacity.Walsh.count
#print axioms UnitaryCapacity.Walsh.count
#check UnitaryCapacity.Walsh.orthogonal
#print axioms UnitaryCapacity.Walsh.orthogonal
#check UnitaryCapacity.Walsh.half_sum
#print axioms UnitaryCapacity.Walsh.half_sum
#check UnitaryCapacity.Walsh.shift
#print axioms UnitaryCapacity.Walsh.shift
#check UnitaryCapacity.Walsh.removed
#print axioms UnitaryCapacity.Walsh.removed
#check UnitaryCapacity.Walsh.degree_sum
#print axioms UnitaryCapacity.Walsh.degree_sum

-- WalshRows
#check UnitaryCapacity.WalshRows.walsh
#print axioms UnitaryCapacity.WalshRows.walsh
#check UnitaryCapacity.WalshRows.orthogonal
#print axioms UnitaryCapacity.WalshRows.orthogonal
#check UnitaryCapacity.WalshRows.inverse
#print axioms UnitaryCapacity.WalshRows.inverse
#check UnitaryCapacity.WalshRows.tile
#print axioms UnitaryCapacity.WalshRows.tile
#check UnitaryCapacity.WalshRows.diagonal
#print axioms UnitaryCapacity.WalshRows.diagonal
#check UnitaryCapacity.WalshRows.drop
#print axioms UnitaryCapacity.WalshRows.drop
#check UnitaryCapacity.WalshRows.outside
#print axioms UnitaryCapacity.WalshRows.outside
#check UnitaryCapacity.WalshRows.onto
#print axioms UnitaryCapacity.WalshRows.onto

-- WhiteNoise
#check UnitaryCapacity.WhiteNoise.gram
#print axioms UnitaryCapacity.WhiteNoise.gram
#check UnitaryCapacity.WhiteNoise.erase
#print axioms UnitaryCapacity.WhiteNoise.erase
#check UnitaryCapacity.WhiteNoise.faithful
#print axioms UnitaryCapacity.WhiteNoise.faithful
#check UnitaryCapacity.WhiteNoise.covaries
#print axioms UnitaryCapacity.WhiteNoise.covaries

-- ZeroOutcome
#check UnitaryCapacity.ZeroOutcome.segment
#print axioms UnitaryCapacity.ZeroOutcome.segment
#check UnitaryCapacity.ZeroOutcome.normalized
#print axioms UnitaryCapacity.ZeroOutcome.normalized
#check UnitaryCapacity.ZeroOutcome.positive
#print axioms UnitaryCapacity.ZeroOutcome.positive
#check UnitaryCapacity.ZeroOutcome.definite
#print axioms UnitaryCapacity.ZeroOutcome.definite
#check UnitaryCapacity.ZeroOutcome.trace_value
#print axioms UnitaryCapacity.ZeroOutcome.trace_value
#check UnitaryCapacity.ZeroOutcome.lower_entropy
#print axioms UnitaryCapacity.ZeroOutcome.lower_entropy
#check UnitaryCapacity.ZeroOutcome.upper_entropy
#print axioms UnitaryCapacity.ZeroOutcome.upper_entropy
#check UnitaryCapacity.ZeroOutcome.signal
#print axioms UnitaryCapacity.ZeroOutcome.signal
#check UnitaryCapacity.ZeroOutcome.parameter
#print axioms UnitaryCapacity.ZeroOutcome.parameter
#check UnitaryCapacity.ZeroOutcome.image
#print axioms UnitaryCapacity.ZeroOutcome.image
#check UnitaryCapacity.ZeroOutcome.negative
#print axioms UnitaryCapacity.ZeroOutcome.negative
