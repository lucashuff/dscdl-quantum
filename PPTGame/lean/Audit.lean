import PPTGame

/- Audit driver, outside the proof modules. -/
set_option pp.fullNames true
set_option pp.maxSteps 300000

/- Inspect the definitions. -/
#print BoundGame.V
#print BoundGame.M
#print BoundGame.ket
#print BoundGame.diag
#print BoundGame.basis
#print BoundGame.Cone
#print BoundGame.Signed
#print BoundGame.Frame
#print BoundGame.Frame.gives
#print BoundGame.ten
#print BoundGame.tenM
#print BoundGame.Positive
#print BoundGame.Split
#print BoundGame.Split.dummy
#print BoundGame.hits
#print BoundGame.term
#print BoundGame.State
#print BoundGame.Alive
#print BoundGame.PT
#print BoundGame.amp
#print BoundGame.blocked
#print BoundGame.blocks
#print BoundGame.Paradox
#print BoundGame.assigned
#print BoundGame.Spans
#print BoundGame.Switch
#print BoundGame.Pair
#print BoundGame.cross
#print BoundGame.plane
#print BoundGame.vary
#print BoundGame.Good
#print BoundGame.Cell
#print BoundGame.Tiles.D
#print BoundGame.Tiles.J
#print BoundGame.Tiles.T
#print BoundGame.Tiles.u
#print BoundGame.Tiles.v
#print BoundGame.Tiles.S
#print BoundGame.Tiles.det
#print BoundGame.tilesPower
#print BoundGame.State.mass
#print BoundGame.prob
#print BoundGame.win
#print BoundGame.Perfect
#print PPTGame.amplitudes
#print PPTGame.effect
#print PPTGame.density
#print PPTGame.ptB
#print PPTGame.ptA
#print PPTGame.born
#print PPTGame.score
#print PPTGame.productStates
#print PPTGame.bell
#print PPTGame.pad
#print PPTGame.tileProjector
#print PPTGame.GameOn
#print PPTGame.HasPerfectGame
#print PPTGame.Bit
#print PPTGame.singlet
#print PPTGame.filtered
#print PPTGame.Quantitative.realM
#print PPTGame.Quantitative.peel
#print PPTGame.Quantitative.Twins
#print PPTGame.Quantitative.gram
#print PPTGame.Quantitative.col
#print PPTGame.Quantitative.Twins.F
#print PPTGame.Quantitative.Twins.G
#print PPTGame.Quantitative.Dual
#print PPTGame.Quantitative.Bounded
#print PPTGame.Quantitative.alpha
#print PPTGame.Quantitative.cap
#print PPTGame.Quantitative.polarized
#print PPTGame.Quantitative.pairVec
#print PPTGame.Quantitative.branch
#print PPTGame.Quantitative.checked
#print PPTGame.Quantitative.triple
#print PPTGame.Quantitative.slack
#print PPTGame.Quantitative.family
#print PPTGame.Quantitative.glue
#print PPTGame.Quantitative.Picks
#print PPTGame.Quantitative.EitherSide
#print PPTGame.Quantitative.tag
#print PPTGame.Quantitative.cost
#print PPTGame.Quantitative.Quad
#print PPTGame.Quantitative.grid
#print PPTGame.Quantitative.relabel
#print PPTGame.Quantitative.unpack
#print PPTGame.Quantitative.coords
#print PPTGame.Quantitative.faces
#print PPTGame.Quantitative.Questions
#print PPTGame.SelectionGame.Pick
#print PPTGame.SelectionGame.enumPick
#print PPTGame.SelectionGame.Node
#print PPTGame.SelectionGame.first
#print PPTGame.SelectionGame.step
#print PPTGame.SelectionGame.Tree
#print PPTGame.SelectionGame.Question
#print PPTGame.SelectionGame.Answer
#print PPTGame.SelectionGame.Board
#print PPTGame.SelectionGame.word
#print PPTGame.SelectionGame.position
#print PPTGame.SelectionGame.payoff
#print PPTGame.SelectionGame.Monochromatic
#print PPTGame.SelectionGame.Block
#print PPTGame.SelectionGame.Local
#print PPTGame.SelectionGame.selected
#print PPTGame.SelectionGame.group
#print PPTGame.SelectionGame.Scored
#print PPTGame.SelectionGame.Realizes
#print PPTGame.Direct.slotAt
#print PPTGame.Direct.front
#print PPTGame.Direct.report
#print PPTGame.Direct.nodeData
#print PPTGame.Direct.bit
#print PPTGame.Direct.treeData
#print PPTGame.Direct.treeCost
#print PPTGame.Direct.dataAt
#print PPTGame.Direct.leaf
#print PPTGame.Direct.plus
#print PPTGame.Direct.minus
#print PPTGame.Direct.residual
#print PPTGame.Direct.remaining
#print PPTGame.Direct.entries
#print PPTGame.Direct.toComplex
#print PPTGame.Direct.povm

/- Include implicit binders in theorem types. -/
#check @BoundGame.Cone.mono
#check @BoundGame.Cone.sum
#check @BoundGame.sum_at
#check @BoundGame.diag_sum
#check @BoundGame.Cone.all
#check @BoundGame.Signed.gen
#check @BoundGame.Signed.add
#check @BoundGame.Signed.neg
#check @BoundGame.Signed.zero
#check @BoundGame.Signed.smul
#check @BoundGame.Signed.sum
#check @BoundGame.Cone.frame
#check @BoundGame.Frame.cone
#check @BoundGame.ten_basis
#check @BoundGame.ten_diag
#check @BoundGame.Cone.tensor
#check @BoundGame.rank_bound
#check @BoundGame.zero_scale
#check @BoundGame.Cone.bound
#check @BoundGame.Signed.split
#check @BoundGame.Split.gain
#check @BoundGame.hitAt
#check @BoundGame.expand
#check @BoundGame.fiber
#check @BoundGame.one_term
#check @BoundGame.allocate
#check @BoundGame.cover
#check @BoundGame.blocked.linear
#check @BoundGame.Alive.blocks
#check @BoundGame.PT.blocks
#check @BoundGame.amp_blocks
#check @BoundGame.blocked.blocks
#check @BoundGame.uniform
#check @BoundGame.menu
#check @BoundGame.activate
#check @BoundGame.polar
#check @BoundGame.ten_vary
#check @BoundGame.cross_sum
#check @BoundGame.leaf
#check @BoundGame.grow
#check @BoundGame.tree
#check @BoundGame.root
#check @BoundGame.corners
#check @BoundGame.square
#check @BoundGame.Tiles.alive
#check @BoundGame.Tiles.pt
#check @BoundGame.Tiles.zeros
#check @BoundGame.Tiles.cramer
#check @BoundGame.Tiles.general_position
#check @BoundGame.Tiles.five
#check @BoundGame.Tiles.switch
#check @BoundGame.tiles_bound_game
#check @BoundGame.exists_ppt_paradox
#check @BoundGame.Alive.pos
#check @BoundGame.parseval
#check @BoundGame.condBorn
#check @BoundGame.born_sum
#check @BoundGame.born_nn
#check @BoundGame.no_chance
#check @BoundGame.perfect_score
#check @BoundGame.classical_bound
#check @BoundGame.Paradox.perfect
#check @BoundGame.tiles_perfect
#check @BoundGame.exists_ppt_perfect
#check @PPTGame.effect_entry
#check @PPTGame.effect_psd
#check @PPTGame.effect_sum
#check @PPTGame.labels_nonempty
#check @PPTGame.density_entry
#check @PPTGame.density_psd
#check @PPTGame.density_trace
#check @PPTGame.ptB_density
#check @PPTGame.ptA_density
#check @PPTGame.born_identity
#check @PPTGame.trace_mul_nonneg
#check @PPTGame.trace_mul_real
#check @PPTGame.local_sum
#check @PPTGame.born_product
#check @PPTGame.born_sum_right
#check @PPTGame.born_sum_left
#check @PPTGame.score_one
#check @PPTGame.gap_pos
#check @PPTGame.pick_max
#check @PPTGame.product_bound
#check @PPTGame.shared_bound
#check @PPTGame.separable_bound
#check @PPTGame.pad_gives
#check @PPTGame.pad_pick
#check @PPTGame.pad_bound
#check @PPTGame.mass_blocks
#check @PPTGame.density_blocks
#check @PPTGame.tiles_mass
#check @PPTGame.tiles_entries
#check @PPTGame.tiles_density
#check @PPTGame.tiles_power_entries
#check @PPTGame.HasPerfectGame.entangled
#check @PPTGame.prob_real
#check @PPTGame.accept_iff
#check @PPTGame.of_frames
#check @PPTGame.of_perfect
#check @PPTGame.singleton_product
#check @PPTGame.tiles_power_pos
#check @PPTGame.tiles_strategy
#check @PPTGame.exists_ppt_strategy
#check @PPTGame.ptB_filter
#check @PPTGame.ptB_separable_map
#check @PPTGame.ppt_singlet_bound
#check @PPTGame.filtered_bound
#check @PPTGame.success_fidelity
#check @PPTGame.singlet_checks
#check @PPTGame.no_singlet
#check @PPTGame.perfect_bound_entanglement
#check @PPTGame.Quantitative.realM_injective
#check @PPTGame.Quantitative.realM_diag
#check @PPTGame.Quantitative.realM_add
#check @PPTGame.Quantitative.realM_sub
#check @PPTGame.Quantitative.realM_smul
#check @PPTGame.Quantitative.realM_zero
#check @PPTGame.Quantitative.cone_psd
#check @PPTGame.Quantitative.peel_add
#check @PPTGame.Quantitative.peel_psd
#check @PPTGame.Quantitative.psd_cone
#check @PPTGame.Quantitative.gram_matrix
#check @PPTGame.Quantitative.gram_cone
#check @PPTGame.Quantitative.Dual.FG
#check @PPTGame.Quantitative.Dual.psd
#check @PPTGame.Quantitative.root30_sq
#check @PPTGame.Quantitative.alpha_pos
#check @PPTGame.Quantitative.cap_pos
#check @PPTGame.Quantitative.cap_eq
#check @PPTGame.Quantitative.unscale_psd
#check @PPTGame.Quantitative.local_bound
#check @PPTGame.Quantitative.reciprocal_bound
#check @PPTGame.Quantitative.polarized_cone
#check @PPTGame.Quantitative.polarized_eq
#check @PPTGame.Quantitative.split_at_121
#check @PPTGame.Quantitative.branch_dual
#check @PPTGame.Quantitative.branch_gram
#check @PPTGame.Quantitative.branch_bounded
#check @PPTGame.Quantitative.checked_pos
#check @PPTGame.Quantitative.tables
#check @PPTGame.Quantitative.triple_bound
#check @PPTGame.Quantitative.picks_glue
#check @PPTGame.Quantitative.either_glue
#check @PPTGame.Quantitative.swap_bounded
#check @PPTGame.Quantitative.cost_pos
#check @PPTGame.Quantitative.pick_triple
#check @PPTGame.Quantitative.slot
#check @PPTGame.Quantitative.four_slots
#check @PPTGame.Quantitative.relabel_le
#check @PPTGame.Quantitative.relabel_bounded
#check @PPTGame.Quantitative.ten_four
#check @PPTGame.Quantitative.grid_plane
#check @PPTGame.Quantitative.picks_to_split
#check @PPTGame.Quantitative.one_block
#check @PPTGame.Quantitative.threshold_cover
#check @PPTGame.Quantitative.two_sides
#check @PPTGame.Quantitative.fixed_game
#check @PPTGame.Quantitative.question_count
#check @PPTGame.Quantitative.tiles_964
#check @PPTGame.Quantitative.question_pairs
#check @PPTGame.Quantitative.local_dimension
#check @PPTGame.Quantitative.uniform_gap
#check @PPTGame.Quantitative.explicit_bound_entanglement
#check @PPTGame.alive_iff
#check @PPTGame.prob_zero_iff
#check @PPTGame.pt_iff
#check @PPTGame.tiles_orthogonal
#check @PPTGame.tiles_kernel_gram
#check @PPTGame.filter_success
#check @PPTGame.SelectionGame.binary
#check @PPTGame.SelectionGame.step_injective
#check @PPTGame.SelectionGame.position_injective
#check @PPTGame.SelectionGame.pick_card
#check @PPTGame.SelectionGame.node_card
#check @PPTGame.SelectionGame.question_count
#check @PPTGame.SelectionGame.answer_count
#check @PPTGame.SelectionGame.board_count
#check @PPTGame.SelectionGame.pick_color
#check @PPTGame.SelectionGame.step_color
#check @PPTGame.SelectionGame.monochromatic
#check @PPTGame.SelectionGame.has_question
#check @PPTGame.SelectionGame.collision
#check @PPTGame.SelectionGame.deterministic
#check @PPTGame.SelectionGame.randomized
#check @PPTGame.SelectionGame.strict_gap
#check @PPTGame.SelectionGame.first_picks
#check @PPTGame.SelectionGame.step_picks
#check @PPTGame.SelectionGame.tree_picks
#check @PPTGame.SelectionGame.frame_for
#check @PPTGame.SelectionGame.group_sum
#check @PPTGame.SelectionGame.group_psd
#check @PPTGame.SelectionGame.group_entry
#check @PPTGame.SelectionGame.group_identity
#check @PPTGame.SelectionGame.group_zero
#check @PPTGame.SelectionGame.Realizes.entangled
#check @PPTGame.SelectionGame.of_assignment
#check @PPTGame.SelectionGame.measurements
#check @PPTGame.SelectionGame.selection_bound_entanglement
#check @PPTGame.SelectionGame.paired_pick
#check @PPTGame.SelectionGame.pick_rank
#check @PPTGame.SelectionGame.first_exception
#check @PPTGame.SelectionGame.branch_rank
#check @PPTGame.SelectionGame.step_exception
#check @PPTGame.SelectionGame.unique_loss
#check @PPTGame.SelectionGame.sum_except
#check @PPTGame.SelectionGame.exact_classical
#check @PPTGame.SelectionGame.deletion
#check @PPTGame.Direct.slot_self
#check @PPTGame.Direct.switch_at
#check @PPTGame.Direct.telescope
#check @PPTGame.Direct.tensor_gap
#check @PPTGame.Direct.report_cone
#check @PPTGame.Direct.report_sum
#check @PPTGame.Direct.node_bound
#check @PPTGame.Direct.join_bound
#check @PPTGame.Direct.tree_bound
#check @PPTGame.Direct.data_bound
#check @PPTGame.Direct.data_plane
#check @PPTGame.Direct.leaf_cone
#check @PPTGame.Direct.leaf_sum
#check @PPTGame.Direct.residual_pos
#check @PPTGame.Direct.local_sum
#check @PPTGame.Direct.complement_pos
#check @PPTGame.Direct.remaining_in
#check @PPTGame.Direct.remaining_out
#check @PPTGame.Direct.remaining_pos
#check @PPTGame.Direct.entries_sum
#check @PPTGame.Direct.entries_cone
#check @PPTGame.Direct.toComplex_sum
#check @PPTGame.Direct.cone_frame
#check @PPTGame.Direct.toComplex_pos
#check @PPTGame.Direct.toComplex_trace
#check @PPTGame.Direct.povm_pos
#check @PPTGame.Direct.povm_sum
#check @PPTGame.Direct.povm_trace
#check @PPTGame.Direct.consequences
#check @PPTGame.Direct.formula_perfect
#check @PPTGame.Direct.formula_realizes
#check @PPTGame.Direct.direct_separation
#check @PPTGame.Direct.unit_interval
#check @PPTGame.Direct.formula_probability

/- Check transitive axiom dependencies. -/
#print axioms BoundGame.V
#print axioms BoundGame.M
#print axioms BoundGame.ket
#print axioms BoundGame.diag
#print axioms BoundGame.basis
#print axioms BoundGame.Cone
#print axioms BoundGame.Signed
#print axioms BoundGame.Frame
#print axioms BoundGame.Frame.gives
#print axioms BoundGame.ten
#print axioms BoundGame.tenM
#print axioms BoundGame.Positive
#print axioms BoundGame.Split
#print axioms BoundGame.Split.dummy
#print axioms BoundGame.hits
#print axioms BoundGame.term
#print axioms BoundGame.State
#print axioms BoundGame.Alive
#print axioms BoundGame.PT
#print axioms BoundGame.amp
#print axioms BoundGame.blocked
#print axioms BoundGame.blocks
#print axioms BoundGame.Paradox
#print axioms BoundGame.assigned
#print axioms BoundGame.Spans
#print axioms BoundGame.Switch
#print axioms BoundGame.Pair
#print axioms BoundGame.cross
#print axioms BoundGame.plane
#print axioms BoundGame.vary
#print axioms BoundGame.Good
#print axioms BoundGame.Cell
#print axioms BoundGame.Tiles.D
#print axioms BoundGame.Tiles.J
#print axioms BoundGame.Tiles.T
#print axioms BoundGame.Tiles.u
#print axioms BoundGame.Tiles.v
#print axioms BoundGame.Tiles.S
#print axioms BoundGame.Tiles.det
#print axioms BoundGame.tilesPower
#print axioms BoundGame.State.mass
#print axioms BoundGame.prob
#print axioms BoundGame.win
#print axioms BoundGame.Perfect
#print axioms PPTGame.amplitudes
#print axioms PPTGame.effect
#print axioms PPTGame.density
#print axioms PPTGame.ptB
#print axioms PPTGame.ptA
#print axioms PPTGame.born
#print axioms PPTGame.score
#print axioms PPTGame.productStates
#print axioms PPTGame.bell
#print axioms PPTGame.pad
#print axioms PPTGame.tileProjector
#print axioms PPTGame.GameOn
#print axioms PPTGame.HasPerfectGame
#print axioms PPTGame.Bit
#print axioms PPTGame.singlet
#print axioms PPTGame.filtered
#print axioms PPTGame.Quantitative.realM
#print axioms PPTGame.Quantitative.peel
#print axioms PPTGame.Quantitative.Twins
#print axioms PPTGame.Quantitative.gram
#print axioms PPTGame.Quantitative.col
#print axioms PPTGame.Quantitative.Twins.F
#print axioms PPTGame.Quantitative.Twins.G
#print axioms PPTGame.Quantitative.Dual
#print axioms PPTGame.Quantitative.Bounded
#print axioms PPTGame.Quantitative.alpha
#print axioms PPTGame.Quantitative.cap
#print axioms PPTGame.Quantitative.polarized
#print axioms PPTGame.Quantitative.pairVec
#print axioms PPTGame.Quantitative.branch
#print axioms PPTGame.Quantitative.checked
#print axioms PPTGame.Quantitative.triple
#print axioms PPTGame.Quantitative.slack
#print axioms PPTGame.Quantitative.family
#print axioms PPTGame.Quantitative.glue
#print axioms PPTGame.Quantitative.Picks
#print axioms PPTGame.Quantitative.EitherSide
#print axioms PPTGame.Quantitative.tag
#print axioms PPTGame.Quantitative.cost
#print axioms PPTGame.Quantitative.Quad
#print axioms PPTGame.Quantitative.grid
#print axioms PPTGame.Quantitative.relabel
#print axioms PPTGame.Quantitative.unpack
#print axioms PPTGame.Quantitative.coords
#print axioms PPTGame.Quantitative.faces
#print axioms PPTGame.Quantitative.Questions
#print axioms PPTGame.SelectionGame.Pick
#print axioms PPTGame.SelectionGame.enumPick
#print axioms PPTGame.SelectionGame.Node
#print axioms PPTGame.SelectionGame.first
#print axioms PPTGame.SelectionGame.step
#print axioms PPTGame.SelectionGame.Tree
#print axioms PPTGame.SelectionGame.Question
#print axioms PPTGame.SelectionGame.Answer
#print axioms PPTGame.SelectionGame.Board
#print axioms PPTGame.SelectionGame.word
#print axioms PPTGame.SelectionGame.position
#print axioms PPTGame.SelectionGame.payoff
#print axioms PPTGame.SelectionGame.Monochromatic
#print axioms PPTGame.SelectionGame.Block
#print axioms PPTGame.SelectionGame.Local
#print axioms PPTGame.SelectionGame.selected
#print axioms PPTGame.SelectionGame.group
#print axioms PPTGame.SelectionGame.Scored
#print axioms PPTGame.SelectionGame.Realizes
#print axioms PPTGame.Direct.slotAt
#print axioms PPTGame.Direct.front
#print axioms PPTGame.Direct.report
#print axioms PPTGame.Direct.nodeData
#print axioms PPTGame.Direct.bit
#print axioms PPTGame.Direct.treeData
#print axioms PPTGame.Direct.treeCost
#print axioms PPTGame.Direct.dataAt
#print axioms PPTGame.Direct.leaf
#print axioms PPTGame.Direct.plus
#print axioms PPTGame.Direct.minus
#print axioms PPTGame.Direct.residual
#print axioms PPTGame.Direct.remaining
#print axioms PPTGame.Direct.entries
#print axioms PPTGame.Direct.toComplex
#print axioms PPTGame.Direct.povm
#print axioms BoundGame.Cone.mono
#print axioms BoundGame.Cone.sum
#print axioms BoundGame.sum_at
#print axioms BoundGame.diag_sum
#print axioms BoundGame.Cone.all
#print axioms BoundGame.Signed.gen
#print axioms BoundGame.Signed.add
#print axioms BoundGame.Signed.neg
#print axioms BoundGame.Signed.zero
#print axioms BoundGame.Signed.smul
#print axioms BoundGame.Signed.sum
#print axioms BoundGame.Cone.frame
#print axioms BoundGame.Frame.cone
#print axioms BoundGame.ten_basis
#print axioms BoundGame.ten_diag
#print axioms BoundGame.Cone.tensor
#print axioms BoundGame.rank_bound
#print axioms BoundGame.zero_scale
#print axioms BoundGame.Cone.bound
#print axioms BoundGame.Signed.split
#print axioms BoundGame.Split.gain
#print axioms BoundGame.hitAt
#print axioms BoundGame.expand
#print axioms BoundGame.fiber
#print axioms BoundGame.one_term
#print axioms BoundGame.allocate
#print axioms BoundGame.cover
#print axioms BoundGame.blocked.linear
#print axioms BoundGame.Alive.blocks
#print axioms BoundGame.PT.blocks
#print axioms BoundGame.amp_blocks
#print axioms BoundGame.blocked.blocks
#print axioms BoundGame.uniform
#print axioms BoundGame.menu
#print axioms BoundGame.activate
#print axioms BoundGame.polar
#print axioms BoundGame.ten_vary
#print axioms BoundGame.cross_sum
#print axioms BoundGame.leaf
#print axioms BoundGame.grow
#print axioms BoundGame.tree
#print axioms BoundGame.root
#print axioms BoundGame.corners
#print axioms BoundGame.square
#print axioms BoundGame.Tiles.alive
#print axioms BoundGame.Tiles.pt
#print axioms BoundGame.Tiles.zeros
#print axioms BoundGame.Tiles.cramer
#print axioms BoundGame.Tiles.general_position
#print axioms BoundGame.Tiles.five
#print axioms BoundGame.Tiles.switch
#print axioms BoundGame.tiles_bound_game
#print axioms BoundGame.exists_ppt_paradox
#print axioms BoundGame.Alive.pos
#print axioms BoundGame.parseval
#print axioms BoundGame.condBorn
#print axioms BoundGame.born_sum
#print axioms BoundGame.born_nn
#print axioms BoundGame.no_chance
#print axioms BoundGame.perfect_score
#print axioms BoundGame.classical_bound
#print axioms BoundGame.Paradox.perfect
#print axioms BoundGame.tiles_perfect
#print axioms BoundGame.exists_ppt_perfect
#print axioms PPTGame.effect_entry
#print axioms PPTGame.effect_psd
#print axioms PPTGame.effect_sum
#print axioms PPTGame.labels_nonempty
#print axioms PPTGame.density_entry
#print axioms PPTGame.density_psd
#print axioms PPTGame.density_trace
#print axioms PPTGame.ptB_density
#print axioms PPTGame.ptA_density
#print axioms PPTGame.born_identity
#print axioms PPTGame.trace_mul_nonneg
#print axioms PPTGame.trace_mul_real
#print axioms PPTGame.local_sum
#print axioms PPTGame.born_product
#print axioms PPTGame.born_sum_right
#print axioms PPTGame.born_sum_left
#print axioms PPTGame.score_one
#print axioms PPTGame.gap_pos
#print axioms PPTGame.pick_max
#print axioms PPTGame.product_bound
#print axioms PPTGame.shared_bound
#print axioms PPTGame.separable_bound
#print axioms PPTGame.pad_gives
#print axioms PPTGame.pad_pick
#print axioms PPTGame.pad_bound
#print axioms PPTGame.mass_blocks
#print axioms PPTGame.density_blocks
#print axioms PPTGame.tiles_mass
#print axioms PPTGame.tiles_entries
#print axioms PPTGame.tiles_density
#print axioms PPTGame.tiles_power_entries
#print axioms PPTGame.HasPerfectGame.entangled
#print axioms PPTGame.prob_real
#print axioms PPTGame.accept_iff
#print axioms PPTGame.of_frames
#print axioms PPTGame.of_perfect
#print axioms PPTGame.singleton_product
#print axioms PPTGame.tiles_power_pos
#print axioms PPTGame.tiles_strategy
#print axioms PPTGame.exists_ppt_strategy
#print axioms PPTGame.ptB_filter
#print axioms PPTGame.ptB_separable_map
#print axioms PPTGame.ppt_singlet_bound
#print axioms PPTGame.filtered_bound
#print axioms PPTGame.success_fidelity
#print axioms PPTGame.singlet_checks
#print axioms PPTGame.no_singlet
#print axioms PPTGame.perfect_bound_entanglement
#print axioms PPTGame.Quantitative.realM_injective
#print axioms PPTGame.Quantitative.realM_diag
#print axioms PPTGame.Quantitative.realM_add
#print axioms PPTGame.Quantitative.realM_sub
#print axioms PPTGame.Quantitative.realM_smul
#print axioms PPTGame.Quantitative.realM_zero
#print axioms PPTGame.Quantitative.cone_psd
#print axioms PPTGame.Quantitative.peel_add
#print axioms PPTGame.Quantitative.peel_psd
#print axioms PPTGame.Quantitative.psd_cone
#print axioms PPTGame.Quantitative.gram_matrix
#print axioms PPTGame.Quantitative.gram_cone
#print axioms PPTGame.Quantitative.Dual.FG
#print axioms PPTGame.Quantitative.Dual.psd
#print axioms PPTGame.Quantitative.root30_sq
#print axioms PPTGame.Quantitative.alpha_pos
#print axioms PPTGame.Quantitative.cap_pos
#print axioms PPTGame.Quantitative.cap_eq
#print axioms PPTGame.Quantitative.unscale_psd
#print axioms PPTGame.Quantitative.local_bound
#print axioms PPTGame.Quantitative.reciprocal_bound
#print axioms PPTGame.Quantitative.polarized_cone
#print axioms PPTGame.Quantitative.polarized_eq
#print axioms PPTGame.Quantitative.split_at_121
#print axioms PPTGame.Quantitative.branch_dual
#print axioms PPTGame.Quantitative.branch_gram
#print axioms PPTGame.Quantitative.branch_bounded
#print axioms PPTGame.Quantitative.checked_pos
#print axioms PPTGame.Quantitative.tables
#print axioms PPTGame.Quantitative.triple_bound
#print axioms PPTGame.Quantitative.picks_glue
#print axioms PPTGame.Quantitative.either_glue
#print axioms PPTGame.Quantitative.swap_bounded
#print axioms PPTGame.Quantitative.cost_pos
#print axioms PPTGame.Quantitative.pick_triple
#print axioms PPTGame.Quantitative.slot
#print axioms PPTGame.Quantitative.four_slots
#print axioms PPTGame.Quantitative.relabel_le
#print axioms PPTGame.Quantitative.relabel_bounded
#print axioms PPTGame.Quantitative.ten_four
#print axioms PPTGame.Quantitative.grid_plane
#print axioms PPTGame.Quantitative.picks_to_split
#print axioms PPTGame.Quantitative.one_block
#print axioms PPTGame.Quantitative.threshold_cover
#print axioms PPTGame.Quantitative.two_sides
#print axioms PPTGame.Quantitative.fixed_game
#print axioms PPTGame.Quantitative.question_count
#print axioms PPTGame.Quantitative.tiles_964
#print axioms PPTGame.Quantitative.question_pairs
#print axioms PPTGame.Quantitative.local_dimension
#print axioms PPTGame.Quantitative.uniform_gap
#print axioms PPTGame.Quantitative.explicit_bound_entanglement
#print axioms PPTGame.alive_iff
#print axioms PPTGame.prob_zero_iff
#print axioms PPTGame.pt_iff
#print axioms PPTGame.tiles_orthogonal
#print axioms PPTGame.tiles_kernel_gram
#print axioms PPTGame.filter_success
#print axioms PPTGame.SelectionGame.binary
#print axioms PPTGame.SelectionGame.step_injective
#print axioms PPTGame.SelectionGame.position_injective
#print axioms PPTGame.SelectionGame.pick_card
#print axioms PPTGame.SelectionGame.node_card
#print axioms PPTGame.SelectionGame.question_count
#print axioms PPTGame.SelectionGame.answer_count
#print axioms PPTGame.SelectionGame.board_count
#print axioms PPTGame.SelectionGame.pick_color
#print axioms PPTGame.SelectionGame.step_color
#print axioms PPTGame.SelectionGame.monochromatic
#print axioms PPTGame.SelectionGame.has_question
#print axioms PPTGame.SelectionGame.collision
#print axioms PPTGame.SelectionGame.deterministic
#print axioms PPTGame.SelectionGame.randomized
#print axioms PPTGame.SelectionGame.strict_gap
#print axioms PPTGame.SelectionGame.first_picks
#print axioms PPTGame.SelectionGame.step_picks
#print axioms PPTGame.SelectionGame.tree_picks
#print axioms PPTGame.SelectionGame.frame_for
#print axioms PPTGame.SelectionGame.group_sum
#print axioms PPTGame.SelectionGame.group_psd
#print axioms PPTGame.SelectionGame.group_entry
#print axioms PPTGame.SelectionGame.group_identity
#print axioms PPTGame.SelectionGame.group_zero
#print axioms PPTGame.SelectionGame.Realizes.entangled
#print axioms PPTGame.SelectionGame.of_assignment
#print axioms PPTGame.SelectionGame.measurements
#print axioms PPTGame.SelectionGame.selection_bound_entanglement
#print axioms PPTGame.SelectionGame.paired_pick
#print axioms PPTGame.SelectionGame.pick_rank
#print axioms PPTGame.SelectionGame.first_exception
#print axioms PPTGame.SelectionGame.branch_rank
#print axioms PPTGame.SelectionGame.step_exception
#print axioms PPTGame.SelectionGame.unique_loss
#print axioms PPTGame.SelectionGame.sum_except
#print axioms PPTGame.SelectionGame.exact_classical
#print axioms PPTGame.SelectionGame.deletion
#print axioms PPTGame.Direct.slot_self
#print axioms PPTGame.Direct.switch_at
#print axioms PPTGame.Direct.telescope
#print axioms PPTGame.Direct.tensor_gap
#print axioms PPTGame.Direct.report_cone
#print axioms PPTGame.Direct.report_sum
#print axioms PPTGame.Direct.node_bound
#print axioms PPTGame.Direct.join_bound
#print axioms PPTGame.Direct.tree_bound
#print axioms PPTGame.Direct.data_bound
#print axioms PPTGame.Direct.data_plane
#print axioms PPTGame.Direct.leaf_cone
#print axioms PPTGame.Direct.leaf_sum
#print axioms PPTGame.Direct.residual_pos
#print axioms PPTGame.Direct.local_sum
#print axioms PPTGame.Direct.complement_pos
#print axioms PPTGame.Direct.remaining_in
#print axioms PPTGame.Direct.remaining_out
#print axioms PPTGame.Direct.remaining_pos
#print axioms PPTGame.Direct.entries_sum
#print axioms PPTGame.Direct.entries_cone
#print axioms PPTGame.Direct.toComplex_sum
#print axioms PPTGame.Direct.cone_frame
#print axioms PPTGame.Direct.toComplex_pos
#print axioms PPTGame.Direct.toComplex_trace
#print axioms PPTGame.Direct.povm_pos
#print axioms PPTGame.Direct.povm_sum
#print axioms PPTGame.Direct.povm_trace
#print axioms PPTGame.Direct.consequences
#print axioms PPTGame.Direct.formula_perfect
#print axioms PPTGame.Direct.formula_realizes
#print axioms PPTGame.Direct.direct_separation
#print axioms PPTGame.Direct.unit_interval
#print axioms PPTGame.Direct.formula_probability
