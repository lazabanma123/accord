import Tests
open SHITalgebra
#print axioms check_iff_runs
#print axioms Revocation.stays_absent
#print axioms Revocation.revoked
#print axioms Revocation.reject
#print axioms Revocation.heap_reject
#print axioms Revocation.rebind
#print axioms Revocation.same_future
#print axioms Scalar.loan_blocks
#print axioms Scalar.simulation
#print axioms Scalar.observed
#print axioms Scalar.from_empty
#print axioms Scalar.prefix_sound
#print axioms Scalar.removed
#print axioms Scalar.compiled
#print axioms LocalLoan.resolved
#print axioms LocalLoan.checked
#print axioms LocalLoan.cell_eq
#print axioms LocalLoan.writeback
#print axioms LocalLoan.shared
#print axioms LocalLoan.no_escape
#print axioms LocalLoan.block_sound
#print axioms LocalLoan.prepared
#print axioms LocalLoan.simulation
#print axioms LocalLoan.compiled
#print axioms LocalLoan.input_distinct
#print axioms LocalLoan.bad_input
#print axioms LocalLoan.stable_input
#print axioms LocalLoan.input_preserved
#print axioms LocalLoan.check_acts
#print axioms LocalLoan.acts_eq
#print axioms NamedLoan.lookup_iff
#print axioms NamedLoan.same_holder
#print axioms NamedLoan.authorized
#print axioms NamedLoan.operand
#print axioms NamedLoan.suspended
#print axioms NamedLoan.routed
#print axioms NamedLoan.simulation
#print axioms fragment_append_iff
#print axioms closed_append
#print axioms closed_sound
#print axioms repeat_fragment
#print axioms Owner.swap_twice
#print axioms Owner.move_spec
#print axioms Owner.move_unchanged
#print axioms Owner.old_name_rejected
#print axioms Owner.check_sound
#print axioms Owner.Borrow.exclusive_unique
#print axioms Owner.Borrow.enter_iff
#print axioms Owner.Borrow.access_granted
#print axioms Owner.Borrow.shared_readers
#print axioms Owner.Borrow.exclusive_suspends
#print axioms Owner.Borrow.protected_ops
#print axioms Owner.Borrow.replay
#print axioms Owner.Borrow.borrow_prefix
#print axioms Owner.Borrow.no_escape
#print axioms Owner.Borrow.restored
#print axioms Owner.Borrow.check_sound
#print axioms Owner.Split.single_exclusive
#print axioms Owner.Split.install_spec
#print axioms Owner.Split.enter_spec
#print axioms Owner.Split.enter_exclusive
#print axioms Owner.Split.nested
#print axioms Owner.Split.child_inside
#print axioms Owner.Split.middle_iff
#print axioms Owner.Split.middle_route
#print axioms Owner.Split.suspended_rejected
#print axioms Owner.Split.confined
#print axioms Owner.Split.backed
#print axioms Owner.Split.anonymous_untouched
#print axioms Owner.Split.resume
#print axioms Owner.Split.hidden_value
#print axioms Owner.SharedView.start_ok
#print axioms Owner.SharedView.share_iff
#print axioms Owner.SharedView.view_inside
#print axioms Owner.SharedView.share_paths
#print axioms Owner.SharedView.two_views
#print axioms Owner.SharedView.share_ok
#print axioms Owner.SharedView.split_ok
#print axioms Owner.SharedView.confined
#print axioms Owner.SharedView.backed
#print axioms Owner.SharedView.frozen_read_only
#print axioms Owner.SharedView.stable_prefix
#print axioms Owner.SharedView.resume
#print axioms Owner.Borrow.stable
#print axioms Owner.Split.occupied
#print axioms Owner.ViewLifetime.projects
#print axioms Owner.ViewLifetime.reserved
#print axioms Owner.ViewLifetime.prepared
#print axioms Owner.ViewLifetime.no_transfer
#print axioms Owner.ViewLifetime.prefix_alive
#print axioms Owner.ViewLifetime.access_backed
#print axioms Owner.ViewLifetime.play_eq
#print axioms Owner.ViewLifetime.play_prefix
#print axioms Owner.ViewLifetime.released
#print axioms Owner.ViewLifetimeTests.owns
#print axioms Owner.ViewLifetimeTests.valid
#print axioms Storage.Pinned.cons_iff
#print axioms Storage.Pinned.replay
#print axioms Storage.Pinned.pinned_prefix
#print axioms Storage.Pinned.revoke_safe
#print axioms Storage.Pinned.checked
#print axioms Storage.Pinned.access_backed
#print axioms Storage.Pinned.from_view
#print axioms Storage.Pinned.arena_reset
#print axioms Storage.Pinned.arena_alloc
#print axioms Storage.Protection.erase_batch
#print axioms Storage.Protection.replay
#print axioms Storage.Protection.check_iff
#print axioms Storage.Protection.scope_iff
#print axioms Storage.Protection.same_set
#print axioms Storage.Protection.free_iff
#print axioms Storage.Protection.all_prefix
#print axioms Storage.Protection.access_backed
#print axioms Storage.Partition.create_separate
#print axioms Storage.Protection.act_iff
#print axioms Storage.Protection.storage_append
#print axioms Storage.Independent.separated_iff
#print axioms Storage.Independent.arena_separated
#print axioms Storage.Independent.step_separate
#print axioms Storage.Independent.separate_prefix
#print axioms Storage.Independent.checked
#print axioms Storage.Independent.exit_ready
#print axioms Storage.Independent.distinct_accesses
#print axioms Owner.Deferred.unpack_visible
#print axioms Owner.Deferred.only_current
#print axioms Owner.Deferred.body_epoch
#print axioms Owner.Deferred.cleanup_once
#print axioms Owner.Deferred.stage_fresh
#print axioms Owner.Replacement.blocked
#print axioms Owner.Replacement.lowered
#print axioms Owner.Replacement.sound
#print axioms Owner.Replacement.rounds_sound
#print axioms Owner.Replacement.possible
#print axioms Owner.Replacement.two_slots
#print axioms Owner.ReplaceTree.blocked
#print axioms Owner.ReplaceTree.sound
#print axioms Owner.ReplaceTree.no_escape
#print axioms Owner.ReplaceTree.cleanup_prefix
#print axioms Owner.ReplaceTree.rounds_sound
#print axioms Owner.ReplaceTree.repeatable
#print axioms Owner.ReplaceTreeTests.alternating
#print axioms Owner.ReplaceTreeTests.alternating_heap
#print axioms Owner.ExportDeps.climb_iff
#print axioms Owner.ExportDeps.selected_iff
#print axioms Owner.ExportDeps.necessary
#print axioms Owner.ExportDeps.checked
#print axioms Owner.ExportDeps.sound
#print axioms Owner.ExportDeps.edges
#print axioms Owner.ExportDeps.erase
#print axioms Owner.ExportDeps.explicit_exact
#print axioms Owner.cleanup_spec
#print axioms Owner.eval_append
#print axioms Owner.scope_sound
#print axioms Owner.Exit.empty
#print axioms Owner.initialized_at
#print axioms Owner.binding_origin
#print axioms Owner.block_sound
#print axioms Owner.block_closed
#print axioms Owner.yield_sound
#print axioms Owner.join_sound
#print axioms Owner.frame_effect
#print axioms Owner.mem_delta
#print axioms Owner.Frame.same_frame
#print axioms Owner.Frame.join_iff
#print axioms Owner.Frame.accepts_iff
#print axioms Owner.Frame.join_then_sound
#print axioms Owner.Frame.loop_iff
#print axioms Owner.Frame.checkWhile_iff
#print axioms Owner.Frame.unroll_iff
#print axioms Owner.Frame.while_then_sound
#print axioms Owner.Frame.while_prefix_sound
#print axioms Owner.Jump.skip_after
#print axioms Owner.Jump.break_skips_test
#print axioms Owner.Jump.break_stops
#print axioms Owner.Frame.checkJumps_iff
#print axioms Owner.Frame.trace_checked
#print axioms Owner.Frame.all_traces_iff
#print axioms Owner.Frame.jumps_prefix_sound
#print axioms Owner.Frame.jumps_then_sound
#print axioms Owner.Return.two_scopes
#print axioms Owner.Return.collapse
#print axioms Owner.Return.stage_sound
#print axioms Owner.ReturnBalance.Advances.trans
#print axioms Owner.ReturnBalance.step
#print axioms Owner.ReturnBalance.execution
#print axioms Owner.ReturnBalance.segment
#print axioms Owner.ReturnBalance.split
#print axioms Owner.ReturnBalance.live_iff
#print axioms Owner.ReturnBalance.other_iff
#print axioms Owner.ReturnBalance.balance
#print axioms Owner.ReturnBalance.via_balance
#print axioms Owner.ReturnBalance.relay
#print axioms Owner.ReturnBalance.checked
#print axioms Owner.ReturnExit.check_iff
#print axioms Owner.ReturnExit.linked
#print axioms Owner.ReturnExit.sound
#print axioms Owner.ReturnExit.Exact.release
#print axioms Owner.ReturnExit.Exact.temporary
#print axioms Owner.ReturnExit.Exact.consumed
#print axioms Owner.ReturnExit.Exact.kept
#print axioms Owner.Target.handoff
#print axioms Owner.Target.kept_result
#print axioms Owner.Target.skips_after
#print axioms Owner.Target.reaches_after
#print axioms Owner.Target.check_iff
#print axioms Owner.Target.trace_checked
#print axioms Owner.Target.path_checked
#print axioms Owner.Target.caller_sound
#print axioms Owner.Target.prefix_sound
#print axioms Owner.Target.only_result
#print axioms Owner.Target.finish_only
#print axioms Owner.Target.agrees_iff
#print axioms Owner.Target.cat
#print axioms Owner.Target.cleanup_names
#print axioms Owner.Target.lower_of_advance
#print axioms Owner.Nested.rounds_sound
#print axioms Owner.Nested.loop_sound
#print axioms Owner.Nested.build_sound
#print axioms Owner.Nested.path_checked
#print axioms Owner.Nested.skips_rest
#print axioms Owner.Nested.resumes_parent
#print axioms Owner.Nested.caller_sound
#print axioms Owner.Nested.prefix_sound
#print axioms Owner.Nested.only_result
#print axioms Owner.Nested.closed
#print axioms Owner.Structured.checked
#print axioms Owner.Structured.sound
#print axioms Owner.Structured.early_iff
#print axioms Owner.Structured.closed_iff
#print axioms Owner.Structured.closed
#print axioms Owner.Scoped.fall_sound
#print axioms Owner.Scoped.give_sound
#print axioms Owner.Scoped.local_if
#print axioms Owner.Lexical.collected
#print axioms Owner.Lexical.origin
#print axioms Owner.Lexical.excluded
#print axioms Owner.Lexical.sound
#print axioms Owner.Lexical.Result.live_iff
#print axioms Owner.Lexical.Result.released
#print axioms Owner.ScopeStack.active
#print axioms Owner.ScopeStack.pushed
#print axioms Owner.ScopeStack.popped
#print axioms Owner.ScopeStack.pop_exit
#print axioms Owner.ScopeStack.checked
#print axioms Owner.ScopeStack.no_next
#print axioms Owner.ScopeStack.sound
#print axioms Owner.ScopeStack.Partition.enter
#print axioms Owner.ScopeStack.Partition.leave
#print axioms Owner.ScopeStack.checked_with
#print axioms Owner.ScopeStack.Only.no_next
#print axioms Owner.StackCall.inspected
#print axioms Owner.StackCall.linked
#print axioms Owner.StackCall.no_next
#print axioms Owner.StackCall.prefix_sound
#print axioms Owner.StackCall.returned
#print axioms Owner.StackCall.resume
#print axioms Owner.StackCall.shared_live
#print axioms Owner.StackCall.disjoint
#print axioms Owner.StackCall.permitted
#print axioms Owner.StackCall.shared_intact
#print axioms Owner.StackCall.borrowed_live
#print axioms Owner.StackCall.exclusive_slots
#print axioms Owner.StackCall.exclusive_pinned
#print axioms Owner.StackCall.readback
#print axioms Owner.StackLoan.resolved
#print axioms Owner.StackLoan.named_reader
#print axioms Owner.StackLoan.no_transfer
#print axioms Owner.StackLoan.frozen
#print axioms Owner.StackLoan.no_write
#print axioms Owner.StackLoan.shared_prefix
#print axioms Owner.StackLoan.resume
#print axioms Owner.StackChain.last_step
#print axioms Owner.StackChain.split_chain
#print axioms Owner.StackChain.readers
#print axioms Owner.StackChain.prefix_sound
#print axioms Owner.StackChain.still_frozen
#print axioms Owner.StackChain.unwind
#print axioms Owner.StackChain.rebase
#print axioms Owner.StackChain.handoff
#print axioms Owner.StackChain.expired
#print axioms Owner.StackChain.compose
#print axioms Owner.StackChain.same_root
#print axioms Owner.StackSeries.checked
#print axioms Owner.StackSeries.handoff
#print axioms Owner.StackSeries.descend_append
#print axioms Owner.StackSeries.extend
#print axioms Owner.StackSeries.expired
#print axioms Owner.StackSeries.read_current
#print axioms Owner.StackSeries.check_append
#print axioms Owner.StackSeries.sound
#print axioms Owner.StackSeries.exit_ready
#print axioms Owner.StackSeries.resume
#print axioms Owner.StackSeries.checkedWith
#print axioms Owner.StackSeries.check_append_with
#print axioms Owner.StackSeries.soundWith
#print axioms Owner.StackSeries.exit_readyWith
#print axioms Owner.StackExclusive.top
#print axioms Owner.StackExclusive.suspended
#print axioms Owner.StackExclusive.holder_only
#print axioms Owner.StackExclusive.aliases
#print axioms Owner.StackExclusive.authority
#print axioms Owner.StackExclusive.descend_append
#print axioms Owner.StackExclusive.handoff
#print axioms Owner.StackExclusive.extend
#print axioms Owner.StackExclusive.expired
#print axioms Owner.StackExclusive.exit_ready
#print axioms Owner.StackExclusive.sound
#print axioms Owner.StackExclusive.resume
#print axioms Owner.StackExclusive.rebind
#print axioms Owner.StackSeries.Trace.split
#print axioms Owner.StackMixed.walk_tags
#print axioms Owner.StackMixed.normal_form
#print axioms Owner.StackMixed.authority
#print axioms Owner.StackMixed.preserved
#print axioms Owner.StackMixed.rejoin
#print axioms Owner.StackMixed.compose
#print axioms Owner.StackMixed.sound
#print axioms Owner.StackMixed.lender
#print axioms Owner.StackMixed.linked
#print axioms Owner.StackRounds.handoff
#print axioms Owner.StackRounds.exit_ready
#print axioms Owner.StackRounds.check_append
#print axioms Owner.StackRounds.sound
#print axioms Owner.StackRounds.read_next
#print axioms Owner.StackRounds.unbound
#print axioms Owner.StackRounds.repeatable
#print axioms Owner.StackRounds.repeat_sound
#print axioms Owner.StackRoundsTests.closed
#print axioms Owner.StackBackedge.outside
#print axioms Owner.StackBackedge.changed_iff
#print axioms Owner.StackBackedge.agrees_iff
#print axioms Owner.StackBackedge.loop_iff
#print axioms Owner.StackBackedge.rejected_iff
#print axioms Owner.StackBackedge.repeatable
#print axioms Owner.StackBackedge.sound
#print axioms Owner.StackWhile.check_iff
#print axioms Owner.StackWhile.unroll
#print axioms Owner.StackWhile.zero_one_iff
#print axioms Owner.StackWhile.unroll_iff
#print axioms Owner.StackWhile.exit_ready
#print axioms Owner.StackWhile.sound
#print axioms Owner.StackWhile.then_sound
#print axioms Owner.StackJump.continue_edge
#print axioms Owner.StackJump.break_edge
#print axioms Owner.StackJump.break_stops
#print axioms Owner.StackJump.check_iff
#print axioms Owner.StackJump.trace_checked
#print axioms Owner.StackJump.unroll
#print axioms Owner.StackJump.all_traces_iff
#print axioms Owner.StackJump.exit_ready
#print axioms Owner.StackJump.sound
#print axioms Owner.StackJump.then_sound
#print axioms Owner.StackReturn.Typed.append
#print axioms Owner.StackReturn.rounds
#print axioms Owner.StackReturn.skips_after
#print axioms Owner.StackReturn.reaches_after
#print axioms Owner.StackReturn.continue_edge
#print axioms Owner.StackReturn.fallthrough_edge
#print axioms Owner.StackReturn.Piece.append
#print axioms Owner.StackReturn.finished
#print axioms Owner.StackReturn.arm_checked
#print axioms Owner.StackReturn.checked
#print axioms Owner.StackReturn.unroll
#print axioms Owner.StackReturn.handoff
#print axioms Owner.StackReturn.handoff_sound
#print axioms Owner.StackReturn.prefix_sound
#print axioms Owner.StackReturn.exit_checked
#print axioms Owner.StackReturn.sound
#print axioms Owner.StackReturn.resume
#print axioms E.same_iff
#print axioms E.unchanged
#print axioms E.Typed.seq
#print axioms E.Typed.loop
#print axioms E.verified
#print axioms E.seq_iff
#print axioms E.branch_iff
#print axioms E.loop_iff
#print axioms E.Program.check_iff
#print axioms E.Program.closed_iff
#print axioms E.sound
#print axioms E.prefix_sound
#print axioms E.Program.closed
#print axioms E.Program.closed_seq
#print axioms E.Program.closed_branch
#print axioms E.Program.closed_loop
#print axioms E.Dep.scan_append
#print axioms E.Dep.scanned
#print axioms E.Dep.pass_block
#print axioms E.Dep.pass_seq
#print axioms E.Dep.pass_choice
#print axioms E.Dep.pass_loop
#print axioms E.Dep.Reaches.next
#print axioms E.Dep.Reaches.pause
#print axioms E.Dep.cut
#print axioms E.Dep.code_sound
#print axioms E.Dep.series_sound
#print axioms E.Dep.SeriesOK.append
#print axioms E.Dep.mixed_sound
#print axioms E.Dep.walk_sound
#print axioms E.Dep.no_links
#print axioms E.Dep.build_iff
#print axioms E.Dep.check_iff
#print axioms E.Dep.sound
#print axioms E.Dep.prefix_sound
#print axioms E.Dep.merged
#print axioms E.Dep.ancestors
#print axioms E.Dep.closed
#print axioms E.Dep.BranchCall.records
#print axioms E.Dep.BranchCall.inferred
#print axioms E.Dep.BranchCall.checked
#print axioms E.Dep.BranchCall.prefix_sound
#print axioms E.Dep.BranchCall.inferred_each
#print axioms E.Dep.BranchCall.Records.mono
#print axioms E.Dep.Join.retained
#print axioms E.Dep.Join.subset
#print axioms E.Dep.Join.restore
#print axioms E.Dep.Join.weaken
#print axioms E.Dep.Join.checked
#print axioms E.Dep.Join.select_path
#print axioms E.Dep.Join.path_scan
#print axioms E.Dep.Join.path_prefix
#print axioms E.Dep.Join.prefix_sound
#print axioms E.Dep.Join.verified
#print axioms E.Dep.Join.closed
#print axioms E.Dep.Join.Checked.common
#print axioms E.Dep.BranchCall.scoped_checked
#print axioms E.Dep.BranchCall.scoped_prefix
#print axioms E.Dep.Renew.merge_ok
#print axioms E.Dep.Renew.provider_iff
#print axioms E.Dep.Renew.stepped
#print axioms E.Dep.Renew.carried
#print axioms E.Dep.Renew.fresh
#print axioms E.Dep.Renew.allocated
#print axioms E.Dep.Renew.root
#print axioms E.Dep.Renew.run_append
#print axioms E.Dep.Renew.advanced
#print axioms E.Dep.Renew.sound
#print axioms E.Dep.Renew.released
#print axioms E.Dep.Renew.continuous
#print axioms E.Dep.Renew.prefix_sound
#print axioms E.Dep.Renew.verified
#print axioms E.Dep.Renew.before_join
#print axioms E.Dep.Renew.reached
#print axioms E.Dep.Renew.after_join
#print axioms E.Dep.Renew.new_source
#print axioms E.Dep.Renew.closed
#print axioms E.Dep.Renew.collected
#print axioms E.Dep.Renew.prepared
#print axioms E.Dep.Flow.links_iff
#print axioms E.Dep.Flow.providers_iff
#print axioms E.Dep.Flow.join_ok
#print axioms E.Dep.Flow.seq_iff
#print axioms E.Dep.Flow.verified
#print axioms E.Dep.Flow.branch_iff
#print axioms E.Dep.Flow.Result.append
#print axioms E.Dep.Flow.Result.widen
#print axioms E.Dep.Flow.linear
#print axioms E.Dep.Flow.Safe.widen
#print axioms E.Dep.Flow.sound
#print axioms E.Dep.Flow.cut
#print axioms E.Dep.Flow.prefix_sound
#print axioms E.Dep.Flow.empty_ok
#print axioms E.Dep.Flow.checked
#print axioms E.Dep.Flow.closed
#print axioms E.Dep.Flow.linked
#print axioms E.Dep.Flow.handoff
#print axioms E.Dep.Flow.link_closed
#print axioms E.Dep.Flow.sameSet_iff
#print axioms E.Dep.Flow.stable_iff
#print axioms E.Dep.Flow.loop_iff
#print axioms E.Dep.Flow.Safe.loop
#print axioms E.Dep.Flow.Jumps.erased_edge
#print axioms E.Dep.Flow.Jumps.picked
#print axioms E.Dep.Flow.Jumps.exit_iff
#print axioms E.Dep.Flow.Jumps.trace_observed
#print axioms E.Dep.Flow.Jumps.trace_iff
#print axioms E.Dep.Flow.Jumps.compiled
#print axioms E.Dep.Flow.Jumps.accepted
#print axioms E.Dep.Flow.Jumps.verified
#print axioms E.Dep.Flow.Jumps.execution_iff
#print axioms E.Dep.Flow.Jumps.execution
#print axioms E.Dep.Flow.Jumps.prefix_sound
#print axioms E.Dep.Flow.Jumps.checked
#print axioms E.Dep.Flow.Jumps.closed
#print axioms E.Dep.Flow.Birth.move
#print axioms E.Dep.Flow.Birth.reuse
#print axioms E.Dep.Flow.Birth.observed
#print axioms E.Dep.Flow.Birth.advanced
#print axioms E.Dep.Flow.Birth.current
#print axioms E.Dep.Flow.Birth.ordered
#print axioms E.Dep.Flow.Birth.from_start
#print axioms E.Dep.Flow.Birth.scope_spec
#print axioms E.Dep.Flow.Birth.skip_after
#print axioms E.Dep.Flow.Birth.break_skips_test
#print axioms E.Dep.Flow.Birth.compiled
#print axioms E.Dep.Flow.Birth.verified
#print axioms E.Dep.Flow.Birth.path
#print axioms E.Dep.Flow.Birth.finished
#print axioms E.Dep.Flow.Birth.checked
#print axioms E.Dep.Flow.Birth.closed
#print axioms E.Dep.Flow.Birth.execution
#print axioms Owner.Bundle.after_frees
#print axioms E.Dep.Flow.Partial.ready_iff
#print axioms E.Dep.Flow.Partial.Legal.sub
#print axioms E.Dep.Flow.Partial.scheduled
#print axioms E.Dep.Flow.Partial.schedule_iff
#print axioms E.Dep.Flow.Partial.legal_join
#print axioms E.Dep.Flow.Partial.common_iff
#print axioms E.Dep.Flow.Partial.collected
#print axioms E.Dep.Flow.Partial.prepare_iff
#print axioms E.Dep.Flow.Partial.prepared
#print axioms E.Dep.Flow.Partial.reentry
#print axioms E.Dep.Flow.Partial.finished
#print axioms E.Dep.Flow.Partial.emitted
#print axioms E.Dep.Flow.Partial.branch_cleanup
#print axioms E.Dep.Flow.Partial.assembled
#print axioms E.Dep.Flow.Partial.checked
#print axioms E.Dep.Flow.Partial.execution
#print axioms E.Dep.Flow.Partial.closed
#print axioms E.Dep.Flow.Partial.linked
#print axioms E.Dep.Flow.Partial.link_closed
#print axioms E.Dep.Flow.Partial.empty_exit
#print axioms E.Dep.Flow.Partial.compose
#print axioms E.Dep.Flow.Partial.local_loop
#print axioms E.Dep.Flow.Partial.local_branch
#print axioms E.Dep.Flow.Parallel.allow_iff
#print axioms E.Dep.Flow.Parallel.disjoint
#print axioms E.Dep.Flow.Parallel.unchanged
#print axioms E.Dep.Flow.Parallel.project_run
#print axioms E.Dep.Flow.Parallel.serial_data
#print axioms E.Dep.Flow.Parallel.safe_prefix
#print axioms E.Dep.Flow.Parallel.insert
#print axioms E.Dep.Flow.Parallel.checked
#print axioms E.Dep.Flow.Parallel.accepted
#print axioms E.Dep.Flow.Parallel.closed
#print axioms E.Dep.Flow.Parallel.instantiated
#print axioms E.Capability.within_iff
#print axioms E.Capability.checked
#print axioms E.Capability.Trace.observe
#print axioms E.Capability.Trace.bound
#print axioms E.Capability.fits
#print axioms E.Capability.lift
#print axioms E.Capability.coverage
#print axioms E.Capability.authorized
#print axioms E.Capability.declared
#print axioms E.Capability.safe_prefix
#print axioms E.Capability.closed
#print axioms E.Capability.accepts
#print axioms E.Capability.closed_front
#print axioms E.Capability.parallel
#print axioms ChannelScope.post_spec
#print axioms E.Dep.Flow.Channel.emitted
#print axioms E.Dep.Flow.Channel.Replay.append
#print axioms E.Dep.Flow.Channel.posted
#print axioms E.Dep.Flow.Channel.taken
#print axioms E.Dep.Flow.Channel.left
#print axioms E.Dep.Flow.Channel.finished
#print axioms E.Dep.Flow.Channel.cancelled
#print axioms E.Dep.Flow.Channel.retained
#print axioms E.Dep.Flow.Channel.stepped
#print axioms E.Dep.Flow.Channel.replay
#print axioms E.Dep.Flow.Channel.joined
#print axioms E.Dep.Flow.Channel.launched
#print axioms E.Dep.Flow.Channel.run_append
#print axioms E.Dep.Flow.Channel.started
#print axioms E.Dep.Flow.Channel.projected
#print axioms E.Dep.Flow.Channel.checked
#print axioms E.Dep.Flow.Channel.safe_prefix
#print axioms E.Dep.Flow.Channel.closed
#print axioms E.Dep.Flow.Channel.continuation
#print axioms E.Dep.Flow.Channel.settled
#print axioms E.Dep.Flow.Channel.rounds
#print axioms E.Dep.Flow.Channel.Schedule.apart_iff
#print axioms E.Dep.Flow.Channel.Schedule.outside
#print axioms E.Dep.Flow.Channel.Schedule.batch
#print axioms E.Dep.Flow.Channel.Schedule.reflect
#print axioms E.Dep.Flow.Channel.Schedule.releases
#print axioms E.Dep.Flow.Channel.Schedule.local_ops
#print axioms E.Dep.Flow.Channel.Schedule.preserve
#print axioms E.Dep.Flow.Channel.Schedule.any_schedule
#print axioms E.Dep.Flow.Channel.Schedule.prepared
#print axioms E.Dep.Flow.Channel.Schedule.prefix_safe
#print axioms E.Dep.Flow.Channel.Schedule.refusal
#print axioms E.Dep.Flow.Channel.Schedule.attempted
#print axioms E.Dep.Flow.Channel.Schedule.residual
#print axioms E.Dep.Flow.Channel.Schedule.same_exit
#print axioms E.Dep.Flow.Channel.Schedule.dry_exit
#print axioms E.Dep.Flow.Channel.Schedule.returned
#print axioms E.Dep.Flow.Channel.Schedule.certified
#print axioms E.Dep.Flow.Channel.Schedule.common_cleanup
#print axioms E.Dep.Flow.Channel.Schedule.closed
#print axioms E.Dep.Flow.Channel.Schedule.covers_iff
#print axioms E.Dep.Flow.Channel.Schedule.instantiated
#print axioms E.Dep.Flow.Partial.catalog
#print axioms E.Dep.Flow.Views.covered
#print axioms E.Dep.Flow.Views.entered
#print axioms E.Dep.Flow.Views.fixed
#print axioms E.Dep.Flow.Views.resumed
#print axioms E.Dep.Flow.Views.pinned
#print axioms E.Dep.Flow.Views.shared
#print axioms E.Dep.Flow.Views.walk_append
#print axioms E.Dep.Flow.Views.checked
#print axioms E.Dep.Flow.Views.handoff
#print axioms E.Dep.Flow.Views.selected
#print axioms E.Dep.Flow.Views.access
#print axioms E.prepared
#print axioms E.view_iff
#print axioms E.composed
#print axioms E.retained
#print axioms E.checked
#print axioms E.accepts
#print axioms E.coverage
#print axioms E.safe_prefix
#print axioms E.closed
#print axioms Owner.Call.checked
#print axioms Owner.Call.reserved_iff
#print axioms Owner.Call.ancestors
#print axioms Owner.Call.inspect_sound
#print axioms Owner.Call.hidden
#print axioms Owner.Call.protected_tree
#print axioms Owner.Call.stable
#print axioms Owner.Call.stable_protected
#print axioms Owner.Call.stable_with
#print axioms Owner.Call.prefix_sound
#print axioms Owner.Call.returned
#print axioms Owner.Call.caller_read
#print axioms Owner.Summary.Layout.fits_sound
#print axioms Owner.Summary.Layout.lift_path
#print axioms Owner.Summary.compiled
#print axioms Owner.Summary.linked
#print axioms Owner.Summary.path_checked
#print axioms Owner.Summary.hidden
#print axioms Owner.Summary.prefix_sound
#print axioms Owner.Summary.returned
#print axioms Owner.Summary.verified_plan
#print axioms Owner.Summary.exit_ok
#print axioms Owner.Summary.apply_iff
#print axioms Owner.Summary.caller_sound
#print axioms Owner.Recursion.entry
#print axioms Owner.Recursion.return_clean
#print axioms Owner.Recursion.step_safe
#print axioms Owner.Recursion.prefix_safe
#print axioms Owner.Recursion.group_sound
#print axioms Owner.RecursiveArg.handoff
#print axioms Owner.RecursiveArg.live
#print axioms Owner.RecursiveArg.read
#print axioms Owner.RecursiveArg.write
#print axioms Owner.RecursiveArg.started
#print axioms Owner.RecursiveArg.step_safe
#print axioms Owner.RecursiveArg.prefix_safe
#print axioms Owner.RecursiveArg.suspended
#print axioms Owner.RecursiveArg.group_sound
#print axioms Owner.RecursiveArg.returned
#print axioms Owner.RecursiveArgTests.initial
#print axioms Owner.RecursiveCall.prepared
#print axioms Owner.RecursiveCall.isolated
#print axioms Owner.RecursiveCall.suspended
#print axioms Owner.RecursiveCall.restored
#print axioms Owner.RecursiveCall.prefix_sound
#print axioms Owner.RecursiveCall.paused
#print axioms Owner.RecursiveCall.returned
#print axioms Owner.RecursiveCall.kept_tree
#print axioms Owner.RecursiveCall.continuation
#print axioms Owner.RecursiveCall.from_setup
#print axioms Owner.Rename.Numbering.injective
#print axioms Owner.Rename.Numbering.solved
#print axioms Owner.Rename.Numbering.no_collapse
#print axioms Owner.Rename.Numbering.solve_iff
#print axioms Owner.Rename.Map.leaves_map
#print axioms Owner.Rename.Map.names_map
#print axioms Owner.Rename.Map.binding
#print axioms Owner.Rename.Map.roundtrip
#print axioms Owner.Rename.Map.path
#print axioms Owner.Rename.aligned
#print axioms Owner.Rename.linked
#print axioms Owner.Rename.path_checked
#print axioms Owner.Rename.hidden
#print axioms Owner.Rename.prefix_sound
#print axioms Owner.Rename.returned
#print axioms Owner.Rename.caller_sound
#print axioms Owner.Rename.twice_sound
#print axioms Owner.SharedCall.arity
#print axioms Owner.SharedCall.authorized
#print axioms Owner.SharedCall.readable
#print axioms Owner.SharedCall.reads_only
#print axioms Owner.SharedCall.prefix_sound
#print axioms Owner.SharedCall.result_safe
#print axioms Owner.SharedCall.repeated
#print axioms Owner.SharedCall.returned
#print axioms Owner.SharedCall.sum_same
#print axioms Owner.SharedCall.caller_sound
#print axioms Owner.SharedCall.one_owner
#print axioms Owner.SharedCall.release_once
#print axioms Owner.MixedCall.linked
#print axioms Owner.MixedCall.overlap
#print axioms Owner.MixedCall.apart
#print axioms Owner.MixedCall.failed
#print axioms Owner.MixedCall.written
#print axioms Owner.MixedCall.Site.checked
#print axioms Owner.MixedCall.Site.emits
#print axioms Owner.MixedCall.Site.replaced
#print axioms Owner.MixedCall.fresh_apart
#print axioms Owner.MixedCall.rejects_overlap
#print axioms Owner.MixedCall.prepared
#print axioms Owner.MixedCall.unchanged_on_error
#print axioms Owner.MixedCall.sound
#print axioms Owner.Construct.selected
#print axioms Owner.Construct.checked
#print axioms Owner.Construct.rollback
#print axioms Owner.Construct.created
#print axioms Owner.Construct.failure_sound
#print axioms Owner.Construct.success_sound
#print axioms Owner.Construct.first_error
#print axioms Owner.Construct.all_done
#print axioms Owner.Construct.run_sound
#print axioms Owner.Construct.failure_history
#print axioms Owner.Construct.restore_owners
#print axioms Owner.Construct.restore_history
#print axioms Owner.Unwind.flattened
#print axioms Owner.Unwind.distinct_slots
#print axioms Owner.Unwind.rollback_stack
#print axioms Owner.Unwind.sound
#print axioms Owner.Unwind.completed_items
#print axioms Owner.Unwind.prepared
#print axioms Owner.Unwind.failed
#print axioms Owner.Unwind.succeeded
#print axioms Owner.Unwind.agrees
#print axioms Owner.Unwind.fresh
#print axioms Owner.Unwind.creation_code
#print axioms Owner.Adopt.received_names
#print axioms Owner.Adopt.moved_history
#print axioms Owner.Adopt.error_sound
#print axioms Owner.Adopt.prepared
#print axioms Owner.Adopt.failed
#print axioms Owner.Adopt.keeps_owner
#print axioms Owner.Adopt.commit_sound
#print axioms Owner.Adopt.succeeded
#print axioms Owner.Retry.caught
#print axioms Owner.Retry.prepared
#print axioms Owner.Retry.skips_after
#print axioms Owner.Retry.retry_step
#print axioms Owner.Retry.early_return
#print axioms Owner.Retry.continued
#print axioms Owner.Retry.sound
#print axioms Owner.Retry.live_step
#print axioms Owner.Retry.live_reachable
#print axioms Owner.ResultExit.prepared
#print axioms Owner.ResultExit.emit_sound
#print axioms Owner.ResultExit.exports_ancestor
#print axioms Owner.ResultExit.error_exit
#print axioms Owner.ResultExit.ok_path
#print axioms Owner.ResultExit.ok_exit
#print axioms Owner.ResultExit.sound
#print axioms Owner.Fallback.prepared
#print axioms Owner.Fallback.cleanup_only
#print axioms Owner.Fallback.no_more_creates
#print axioms Owner.Fallback.pending
#print axioms Owner.Fallback.main_success
#print axioms Owner.Fallback.out_of_memory
#print axioms Owner.Fallback.sound
#print axioms Owner.Bundle.moveAll_sound
#print axioms Owner.Bundle.whole_bundle
#print axioms Owner.Bundle.handoff_prefix
#print axioms Owner.Bundle.handoff_sound
#print axioms Owner.Bundle.must_export
#print axioms Owner.Bundle.reverse_creation_iff
#print axioms Owner.Bundle.generate_sound
#print axioms Owner.Creation.History.OK.older
#print axioms Owner.Creation.History.OK.acyclic
#print axioms Owner.Creation.alloc_origin
#print axioms Owner.Creation.scan_keeps_edge
#print axioms Owner.Creation.scan_sound
#print axioms Owner.Creation.finish_edges
#print axioms Owner.Creation.finish_sound
#print axioms Owner.Creation.compile_sound
#print axioms Owner.Creation.closed_empty
#print axioms Owner.Aggregate.checked
#print axioms Owner.Aggregate.change_pattern
#print axioms Owner.Aggregate.ignore_all
#print axioms Owner.Aggregate.erase
#print axioms Owner.Aggregate.prefix_sound
#print axioms Owner.Aggregate.close_sound
#print axioms Owner.Aggregate.no_escape
#print axioms Owner.Aggregate.hidden
#print axioms Owner.Aggregate.compile_sound
#print axioms Owner.Aggregate.closed_empty
#print axioms Owner.Aggregate.unused
#print axioms Owner.Aggregate.anonymous_dependency
#print axioms Owner.Aggregate.cf_closed
#print axioms Owner.Dispatch.both_checked
#print axioms Owner.Dispatch.missing
#print axioms Owner.Dispatch.selected
#print axioms Owner.Dispatch.dispatch_sound
#print axioms Owner.Dispatch.ignored
#print axioms Owner.Dispatch.erase_sound
#print axioms Owner.NestedResult.checked
#print axioms Owner.NestedResult.missing
#print axioms Owner.NestedResult.selected_code
#print axioms Owner.NestedResult.sound
#print axioms Owner.NestedResult.explicit_deps
#print axioms Owner.NestedResult.erased
#print axioms Owner.NestedResult.ignored
#print axioms Owner.CommonExit.mergeFrees_iff
#print axioms Owner.SameTag.path_checked
#print axioms Owner.SameTag.exit_eq
#print axioms Owner.SameTag.sound
#print axioms Owner.SameTag.erased
#print axioms Owner.SameTag.kept
#print axioms Owner.SameTag.provider_conflict
#print axioms Owner.SameTag.candidates_valid
#print axioms Owner.SameTag.candidates_release
#print axioms Owner.Provider.start
#print axioms Owner.Provider.allocated
#print axioms Owner.Provider.handoff
#print axioms Owner.Provider.checked_iff
#print axioms Owner.Provider.erase_check
#print axioms Owner.Provider.wrong_instance
#print axioms Owner.Provider.released
#print axioms Owner.Provider.location
#print axioms Owner.Provider.stale_after_reuse
#print axioms Owner.Provider.same_route
#print axioms Owner.Dynamic.new
#print axioms Owner.Dynamic.disjoint
#print axioms Owner.Dynamic.pushed
#print axioms Owner.Dynamic.twice
#print axioms Owner.Dynamic.empty_pop
#print axioms Owner.Dynamic.popped
#print axioms Owner.Dynamic.roundtrip
#print axioms Owner.Dynamic.roundtrip_release
#print axioms Owner.Dynamic.grown
#print axioms Owner.Dynamic.growth
#print axioms Owner.Dynamic.survives
#print axioms Owner.Dynamic.blocked
#print axioms Owner.Dynamic.cleared
#print axioms Owner.Dynamic.push_summary
#print axioms Owner.Dynamic.summary
#print axioms Owner.Dynamic.pop_summary
#print axioms Owner.Handles.initial
#print axioms Owner.Handles.member
#print axioms Owner.Handles.grown
#print axioms Owner.Handles.retained
#print axioms Owner.Handles.trimmed
#print axioms Owner.Handles.taken
#print axioms Owner.Handles.pushed
#print axioms Owner.Handles.single
#print axioms Owner.Handles.sound
#print axioms Owner.Handles.final_cleanup
#print axioms Owner.Handles.stale_forever
#print axioms Owner.Handles.preserve
#print axioms Owner.Resize.exchanged
#print axioms Owner.Resize.progress
#print axioms Owner.Resize.linear
#print axioms Owner.Resize.moved
#print axioms Owner.Resize.failed
#print axioms Owner.Resize.success
#print axioms Owner.Resize.sound
#print axioms Owner.Resize.rounds_sound
#print axioms Owner.ResizeView.projects
#print axioms Owner.ResizeView.frozen
#print axioms Owner.ResizeView.shared_denied
#print axioms Owner.ResizeView.split_denied
#print axioms Owner.ResizeView.scope_safe
#print axioms Owner.ResizeView.resume
#print axioms Owner.ResizeView.no_escape
#print axioms Owner.ResizeView.sound
#print axioms Owner.ResizeView.stale
#print axioms Owner.Sibling.unchanged
#print axioms Owner.Sibling.compose
#print axioms Owner.Sibling.committed
#print axioms Owner.Sibling.across
#print axioms Owner.Sibling.same_denied
#print axioms Owner.Sibling.entered
#print axioms Owner.Sibling.kept
#print axioms Owner.Sibling.original_read
#print axioms Owner.Sibling.backed
#print axioms Owner.Sibling.separate
#print axioms Owner.Sibling.permitted
#print axioms Owner.Sibling.sound
#print axioms Contract.compose
#print axioms Contract.Chain.sound
#print axioms Contract.Chain.cut
#print axioms Contract.Chain.at_prefix
#print axioms Contract.checked_chain
#print axioms Contract.invariant_chain
#print axioms Contract.alloc_preserves
#print axioms Contract.reset_breaks
#print axioms Contract.reset_reuse
#print axioms Contract.grow_preserves
#print axioms Contract.stopped
#print axioms Contract.rounds_eq
#print axioms Contract.grow_chain
#print axioms Contract.read_prefix
#print axioms Storage.Impact.allows_iff
#print axioms Storage.Impact.check_iff
#print axioms Storage.Impact.accepts
#print axioms Storage.Impact.conflict_iff
#print axioms Storage.Impact.every_prefix
#print axioms Storage.Impact.preserves
#print axioms Storage.Alternatives.accept_iff
#print axioms Storage.Alternatives.conflict_iff
#print axioms Storage.Alternatives.every_prefix
#print axioms Storage.Alternatives.preserves
#print axioms Storage.Alternatives.capacity_covers
#print axioms Storage.Alternatives.capacity_witness
#print axioms Storage.Alternatives.capacity_iff
#print axioms Storage.ReadJoin.extent_iff
#print axioms Storage.ReadJoin.limit_iff
#print axioms Storage.ReadJoin.accepted
#print axioms Storage.ReadJoin.missing_ref
#print axioms Storage.ReadJoin.backed
#print axioms Storage.ReadJoin.read_sound
#print axioms Storage.ReadJoin.owner_read
#print axioms Storage.WriteJoin.allow_iff
#print axioms Storage.WriteJoin.scope_exit
#print axioms Storage.WriteJoin.outer_blocked
#print axioms Storage.WriteJoin.shared_blocked
#print axioms Storage.WriteJoin.resume
#print axioms Storage.WriteJoin.isolated
#print axioms Storage.WriteJoin.owner_write
#print axioms Storage.WriteJoin.write_sound
#print axioms Storage.LoanJoin.continuation
#print axioms Storage.LoanJoin.frozen
#print axioms Storage.LoanJoin.resume
#print axioms Storage.LoanJoin.still_blocked
#print axioms Storage.LoanJoin.compile_nest
#print axioms Storage.LoanJoin.nested_frozen
#print axioms Storage.LoanJoin.prepare_iff
#print axioms Storage.LoanJoin.exclusive
#print axioms Storage.LoanJoin.after_shared
#print axioms Storage.LoanJoin.after_exclusive
#print axioms Storage.LoanJoin.pinned
#print axioms Storage.LoanJoin.resolve_write
#print axioms Storage.LoanJoin.write_sound
#print axioms Storage.LoanPins.closed_iff
#print axioms Storage.LoanPins.entered
#print axioms Storage.LoanPins.complete
#print axioms Storage.LoanPins.stable
#print axioms Storage.LoanPins.resume
#print axioms Storage.LoanPins.active_iff
#print axioms Storage.LoanPins.scope
#print axioms Storage.LoanPins.already_held
#print axioms Storage.LoanPins.retained
#print axioms Storage.LoanPins.prepare_iff
#print axioms Storage.LoanPins.prepare_exact
#print axioms Storage.LoanPins.prepared_plan
#print axioms Storage.ViewPins.start_ok
#print axioms Storage.ViewPins.slice_iff
#print axioms Storage.ViewPins.origin
#print axioms Storage.ViewPins.subview
#print axioms Storage.ViewPins.slice_ok
#print axioms Storage.ViewPins.pinned
#print axioms Storage.ViewPins.same_protection
#print axioms Storage.ViewPins.every_prefix
#print axioms Storage.ViewPins.resume
#print axioms Storage.ViewPins.read_iff
#print axioms Storage.ViewPins.frozen
#print axioms Storage.ViewPins.expired
#print axioms Storage.ViewPins.backed
#print axioms Storage.SplitPins.check_iff
#print axioms Storage.SplitPins.shared_denied
#print axioms Storage.SplitPins.routed
#print axioms Storage.SplitPins.every_prefix
#print axioms Storage.SplitPins.sound
#print axioms Storage.SplitPins.resume
#print axioms Storage.SplitPins.shared_stable
#print axioms Storage.SplitCommute.project
#print axioms Storage.SplitCommute.commute
#print axioms Storage.SplitCommute.observations
#print axioms Storage.SplitCommute.distinct
#print axioms Storage.SplitCommute.segments
#print axioms Storage.SplitCommute.adjacent
#print axioms Storage.SplitCommute.checked
#print axioms Storage.Interleave.serial_ok
#print axioms Storage.Interleave.slide
#print axioms Storage.Interleave.normalize
#print axioms Storage.Interleave.serialize
#print axioms Storage.Interleave.agree
#print axioms Storage.Interleave.erased
#print axioms Storage.Interleave.member
#print axioms Storage.Interleave.cross_of_separate
#print axioms Storage.Interleave.compose
#print axioms Storage.Interleave.checked
#print axioms Storage.Reactive.symmetric
#print axioms Storage.Reactive.square
#print axioms Storage.Reactive.unchanged
#print axioms Storage.Reactive.projections
#print axioms Storage.Reactive.serialize
#print axioms Storage.Reactive.permitted
#print axioms Storage.Reactive.independent
#print axioms Storage.Reactive.agree
#print axioms Owner.TransferExit.send_iff
#print axioms Owner.TransferExit.moved
#print axioms Owner.TransferExit.owner
#print axioms Owner.TransferExit.release_once
#print axioms Owner.TransferExit.final_owner
#print axioms Owner.TransferExit.shared
#print axioms Owner.TransferExit.after_readers
#print axioms Owner.Mailbox.queued
#print axioms Owner.Mailbox.rejected
#print axioms Owner.Mailbox.sealed
#print axioms Owner.Mailbox.drained
#print axioms Owner.Mailbox.held
#print axioms Owner.Mailbox.receive_or_discard
#print axioms Owner.Mailbox.offered
#print axioms Owner.Mailbox.taken
#print axioms Owner.Mailbox.close_only
#print axioms Owner.Mailbox.close_take
#print axioms Owner.Mailbox.eof_iff
#print axioms Owner.Mailbox.close_held
#print axioms Owner.Mailbox.last_message
#print axioms Owner.Senders.initial
#print axioms Owner.Senders.active_iff
#print axioms Owner.Senders.started
#print axioms Owner.Senders.moved
#print axioms Owner.Senders.denied
#print axioms Owner.Senders.sent
#print axioms Owner.Senders.scope
#print axioms Owner.Senders.eof_after
#print axioms Owner.Senders.drain_last
#print axioms Owner.Senders.spawn_iff
#print axioms Owner.Senders.spawned
#print axioms Owner.Senders.closed_empty
#print axioms Owner.Senders.cannot_spawn
#print axioms Owner.Senders.parent_exit
#print axioms Owner.Senders.step_valid
#print axioms Owner.Senders.stable
#print axioms Owner.Senders.no_reopen
#print axioms ForkTree.Below.trans
#print axioms ForkTree.narrow
#print axioms ForkTree.split
#print axioms ForkTree.grants
#print axioms ForkTree.resume_bound
#print axioms ForkTree.nested_shared
#print axioms ForkTree.leaves
#print axioms ForkTree.across
#print axioms ForkTree.Task.unique
#print axioms ForkTree.Task.owns_unique
#print axioms ForkTree.Task.initial_excl
#print axioms ForkTree.Task.give_unique
#print axioms ForkTree.Task.current
#print axioms ForkTree.Task.accepted
#print axioms ForkTree.Task.separate
#print axioms ForkTree.Task.failed
#print axioms ForkTree.Task.borrowed
#print axioms ForkTree.Task.loan_blocked
#print axioms ForkTree.Task.sent
#print axioms ForkTree.Task.received
#print axioms ForkTree.Task.others
#print axioms ForkTree.Task.handoff
#print axioms ForkTree.Task.take_failed
#print axioms ChannelScope.launched
#print axioms ChannelScope.sender_owner
#print axioms ChannelScope.parent_waits
#print axioms ChannelScope.last_sender
#print axioms ChannelScope.worker_left
#print axioms ChannelScope.posted
#print axioms ChannelScope.taken
#print axioms ChannelScope.eof
#print axioms ChannelScope.reader_left
#print axioms ChannelScope.join_guard
#print axioms ChannelScope.join_after
#print axioms Owner.Mailbox.destroy_cleanup
#print axioms ChannelScope.cancelled
#print axioms ChannelScope.disconnected
#print axioms ChannelScope.can_cancel
#print axioms ChannelScope.workers_left
#print axioms ChannelScope.cancel_join
#print axioms ChannelScope.cancel_first
#print axioms ChannelScope.failed_post
#print axioms ChannelScope.finish_worker
#print axioms ChannelScope.post_exit
#print axioms ForkTree.Task.join
#print axioms Owner.SharedScope.fold_size
#print axioms Owner.SharedScope.fold_iff
#print axioms Owner.SharedScope.fold_covers
#print axioms Owner.SharedScope.accessible
#print axioms Owner.SharedScope.emit_sound
#print axioms Owner.SharedScope.join_sound
#print axioms Owner.SharedScope.close_sound
#print axioms Owner.CommonExit.preview_sound
#print axioms Owner.CommonExit.merge_sound
#print axioms Owner.CommonExit.prepare_sound
#print axioms Owner.CommonExit.cleanup_prefix
#print axioms Owner.CommonExit.tail_sound
#print axioms Owner.CommonExit.sound
#print axioms Owner.Residue.restore_capture
#print axioms Owner.Residue.compile_bound
#print axioms Owner.Residue.combine_sound
#print axioms Owner.Residue.combine_iff
#print axioms Owner.Residue.close_sound
#print axioms Owner.Residue.then_sound
#print axioms Storage.Block.check_iff
#print axioms Storage.revoke_iff
#print axioms Storage.empty_ok
#print axioms Storage.checkAll_iff
#print axioms Storage.step_iff
#print axioms Storage.step_sound
#print axioms Storage.grant_eq_bytes
#print axioms Storage.grant_valid
#print axioms Storage.create_range
#print axioms Storage.free_range_iff
#print axioms Storage.run_sound
#print axioms Storage.prefix_sound
#print axioms Storage.erase_sound
#print axioms Arena.start_ok
#print axioms Arena.OK.valid
#print axioms Arena.aligned
#print axioms Arena.alloc_iff
#print axioms Arena.alloc_sound
#print axioms Arena.access_sound
#print axioms Arena.reset_sound
#print axioms Arena.reset_projection
#print axioms Arena.reset_reuse
#print axioms Arena.step_sound
#print axioms Arena.run_sound
#print axioms Arena.erase_sound
#print axioms Arena.Loop.replay
#print axioms Arena.Loop.backedge_iff
#print axioms Arena.Loop.checkRound_iff
#print axioms Arena.Loop.wrapped
#print axioms Arena.Loop.repeat_sound
#print axioms Arena.Loop.prefix_sound
#print axioms Untagged.step_eq
#print axioms Untagged.run_eq
#print axioms Untagged.loop_sound
#print axioms Untagged.prefix_eq
#print axioms Storage.Partition.apart_iff
#print axioms Storage.Partition.available_iff
#print axioms Storage.Partition.split_join
#print axioms Storage.Partition.whole_iff
#print axioms Storage.Partition.positive_step
#print axioms Storage.Partition.positive_run
#print axioms Storage.Partition.positive_whole_iff
#print axioms Storage.Partition.issue_iff
#print axioms Storage.Partition.issue_separate
#print axioms Storage.Partition.release_all
#print axioms Storage.Partition.stale_after_reuse
#print axioms Storage.Partition.borrow_blocks_drain
#print axioms Arena.region_valid
#print axioms Arena.alloc_as_issue
#print axioms Arena.releases_suffice
#eval [0,5].map RevocationTests.probe
#eval [ScalarTests.copies, ScalarTests.edge 0, ScalarTests.edge 1, ScalarTests.unused, ScalarTests.stale].map ScalarTests.result
#eval Scalar.observe Heap.acc (Scalar.source ScalarTests.stale {})
#eval Scalar.observe Scalar.Values.acc (Scalar.erase ScalarTests.stale {})
#eval [Owner.Borrow.Mode.shared, .excl].map ScalarTests.loan
#eval [LocalLoanTests.demo, LocalLoanTests.repeatLoan, LocalLoanTests.stale, LocalLoanTests.fresh, LocalLoanTests.overflow].map LocalLoanTests.result
#eval LocalLoanTests.result LocalLoanTests.illegal
#eval Scalar.observe Scalar.Values.acc (LocalLoan.run LocalLoanTests.illegal {})
#eval [MixedLoanTests.mixed, MixedLoanTests.many, MixedLoanTests.wrong, MixedLoanTests.current].map LocalLoanTests.result
#eval Scalar.observe Scalar.Values.acc (LocalLoan.run MixedLoanTests.wrong {})
#eval [4294967287,4294967288].map fun n => LocalLoanTests.result (MixedLoanTests.boundary n)
#eval [1,2,10,99].map fun z => NamedLoanTests.result (NamedLoanTests.test z)
#eval [7,10,1,9].map fun z => NamedLoanTests.result (NamedLoanTests.nested z)
#eval [NamedLoanTests.mixed,NamedLoanTests.overflow].map NamedLoanTests.result
#eval [[],[false],[true]].map (TargetTests.outcome TargetTests.sample)
#eval TargetTests.outcome TargetTests.repeated [false,false,true]
#eval [TargetTests.sample,TargetTests.lost,TargetTests.different].map TargetTests.accepted
#eval [.done,NestedTests.once false,NestedTests.once true].map fun child => NestedTests.observe NestedTests.sample (NestedTests.enter child)
#eval [false,true].map fun b => NestedTests.cleanupResult (NestedTests.enter (NestedTests.enter (NestedTests.once b)))
#eval Owner.StructuredTests.compare
#eval Owner.ScopedTests.same
#eval Owner.ScopedTests.mixed
#eval Owner.ScopedTests.moved
#eval Owner.LexicalTests.observe 2
#eval Owner.LexicalTests.observe 3
#eval Owner.LexicalTests.denied
#eval Owner.ScopeStackTests.observe true
#eval Owner.ScopeStackTests.observe false
#eval Owner.StackCallTests.observe true
#eval Owner.StackCallTests.observe false
#eval Owner.StackSharedTests.observe true
#eval Owner.StackSharedTests.observe false
#eval Owner.StackExclTests.observe true
#eval Owner.StackExclTests.observe false
#eval Owner.StackLoanTests.observe true
#eval Owner.StackLoanTests.observe false
#eval Owner.StackChainTests.observe true
#eval Owner.StackChainTests.observe false
#eval Owner.StackComposeTests.observe true true
#eval Owner.StackComposeTests.observe true false
#eval Owner.StackComposeTests.observe false true
#eval Owner.StackComposeTests.observe false false
#eval Owner.StackSeriesTests.observe true true 0
#eval Owner.StackSeriesTests.observe true true 1
#eval Owner.StackSeriesTests.observe false false 1
#eval Owner.StackGrowTests.observe true true
#eval Owner.StackGrowTests.observe false false
#eval Owner.StackExclusiveTests.observe true
#eval Owner.StackExclusiveTests.observe false
#eval Owner.StackMixedTests.observe true
#eval Owner.StackMixedTests.observe false
#eval Owner.StackRoundsTests.observe true true
#eval Owner.StackRoundsTests.observe true false
#eval Owner.StackRoundsTests.observe false true
#eval Owner.StackRoundsTests.observe false false
#eval Owner.StackRoundsTests.repeatValues
#eval Owner.StackBackedgeTests.report
#eval Owner.StackWhileTests.observe 0 true
#eval Owner.StackWhileTests.observe 1 true
#eval Owner.StackWhileTests.observe 2 false
#eval Owner.StackJumpTests.observe Owner.StackJumpTests.jumps []
#eval Owner.StackJumpTests.observe Owner.StackJumpTests.mixed [true]
#eval Owner.StackJumpTests.observe Owner.StackJumpTests.jumps [true]
#eval Owner.StackJumpTests.observe Owner.StackJumpTests.jumps [false,true]
#eval Owner.StackJumpTests.observe Owner.StackJumpTests.jumps [true,true,false,true]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.loop []
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.loop [true]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.breaks [true,false]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.falls [true]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.loop [false,true]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.loop [true,true,false,true]
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.fresh []
#eval Owner.StackReturnTests.observe Owner.StackReturnTests.fresh [false]
#eval ETests.report
#eval DepTests.report
#eval (DepTests.good.infer,DepTests.escape.infer)
#eval DepTests.snapshot
#eval DepJoinTests.report
#eval DepJoinTests.snapshot
#eval RenewTests.report
#eval RenewTests.observe RenewTests.twice RenewTests.start
#eval RenewTests.observe RenewTests.twice (RenewTests.twice.tail.take 6)
#eval RenewTests.snapshot RenewTests.twice
#eval RenewTests.snapshot RenewTests.replace
#eval FlowTests.report
#eval FlowTests.inspect FlowTests.both
#eval FlowTests.inspect (.seq FlowTests.firstJoin FlowTests.maybeReplace)
#eval FlowTests.snapshot 55
#eval FlowTests.snapshot 66
#eval LoopTests.report
#eval LoopTests.snapshot []
#eval LoopTests.snapshot LoopTests.twice
#eval DepJumpTests.report
#eval DepJumpTests.sampleRun DepJumpTests.jump []
#eval DepJumpTests.sampleRun DepJumpTests.jump [true,false,true]
#eval DepJumpTests.path DepJumpTests.siblings [false]
#eval DepJumpTests.path DepJumpTests.renamed [false]
#eval BirthTests.report
#eval BirthTests.inner (BirthTests.enter true)
#eval BirthTests.inner (BirthTests.enter false)
#eval BirthTests.clean BirthTests.reused
#eval BirthTests.run [true,true,false,true]
#eval BirthTests.clean BirthTests.left
#eval BirthTests.clean BirthTests.right
#eval PartialTests.report
#eval PartialTests.order PartialTests.a
#eval PartialTests.order PartialTests.b
#eval PartialTests.order PartialTests.chain
#eval PartialTests.order PartialTests.conflict
#eval PartialTests.order BirthTests.renewed
#eval PartialTests.snapshot []
#eval PartialTests.snapshot LoopTests.twice
#eval ParallelTests.report
#eval ParallelTests.snapshot ParallelTests.leftLast
#eval ParallelTests.snapshot ParallelTests.rightLast
#eval CapabilityTests.report
#eval CapabilityTests.join [1,2] ParallelTests.leftLast
#eval CapabilityTests.join [1] ParallelTests.rightLast
#eval ChannelFlowTests.report
#eval ChannelFlowTests.point ChannelFlowTests.cancelFull
#eval ChannelFlowTests.snapshot ChannelFlowTests.cancelFull
#eval ChannelFlowTests.gates ChannelFlowTests.delivered
#eval ChannelFlowTests.gates ChannelFlowTests.wrong
#eval ChannelFlowTests.gates ChannelFlowTests.forgot
#eval ChannelFlowTests.loopCheck
#eval ScheduleTests.race 2 10 3 11
#eval ScheduleTests.race 3 11 2 10
#eval ScheduleTests.cancelled
#eval ScheduleTests.outcome ScheduleTests.reverseRace
#eval ScheduleTests.report
#eval ViewsTests.report
#eval AssemblyTests.report
#eval AssemblyTests.replay
#eval ETests.observe (Owner.StackExclTests.initial ++ Owner.StackReturnTests.path [.move 18 30, .free 23])
#eval ETests.observe (ETests.once ++ (ETests.once ++ []))
#eval [CallTests.base CallTests.restore,CallTests.accept CallTests.d CallTests.restore]
#eval [.done,.round true [] .done].map CallTests.observe
#eval [.done,.round true [] .done].map CallTests.resume
#eval [SummaryTests.twice [],SummaryTests.twice [Owner.Instr.move 9 20]]
#eval Owner.RecursionTests.readBack
#eval Owner.RecursiveArgTests.observe 5
#eval Owner.RecursiveArgTests.observe 6
#eval Owner.RecursiveArgTests.observe 8
#eval Owner.RecursiveArgTests.suspendedNames
#eval Owner.RecursiveArgTests.deep
#eval Owner.RecursiveCallTests.pending
#eval Owner.RecursiveCallTests.finished
#eval Owner.RecursionTests.trace Owner.RecursionTests.pair (Owner.RecursionTests.descend ++ Owner.RecursionTests.unwind)
#eval [SummaryTests.executeAt SummaryTests.first .done,SummaryTests.executeAt SummaryTests.second (.round true [] .done)]
#eval [[10,11],[11,10],[10,10]].map RenameTests.twoArgs
#eval RenameTests.payload
#eval RenameTests.twice RenameTests.early .done
#eval RenameTests.twice (.round false [] .done) RenameTests.early
#eval SharedCallTests.observe [10,10]
#eval SharedCallTests.observe [10,11]
#eval SharedCallTests.observe [10,10] 2147483648
#eval [Owner.Instr.read 1,.write 1 3,.move 1 7,.free 2,.create 7 8 9].map SharedCallTests.permits
#eval [MixedCallTests.allowed (.into 13) [10,10],MixedCallTests.allowed (.into 10) [10,11],MixedCallTests.allowed (.into 10) [10,10]]
#eval MixedCallTests.observe (.into 13) [10,10]
#eval MixedCallTests.observe (.assign MixedCallTests.site) [10,11]
#eval MixedCallTests.observe (.assign MixedCallTests.site) [10,10] 2147483648
#eval [0,1,2,3].map ConstructTests.observe
#eval ConstructTests.caller 1
#eval ConstructTests.cleanup 3 [11,12,13]
#eval [0,1,2,3,4].map (UnwindTests.executeGroup UnwindTests.layers)
#eval UnwindTests.callerExit 2
#eval UnwindTests.reused
#eval [0,1,2,3,4].map (AdoptTests.observe AdoptTests.chain)
#eval AdoptTests.external 2
#eval AdoptTests.retry
#eval RetryTests.observe 1 []
#eval RetryTests.observe 1 [2]
#eval RetryTests.observe 1 [0,1]
#eval RetryTests.ghostExit
#eval ResultExitTests.observe 1 []
#eval ResultExitTests.observe 1 [1,2]
#eval ResultExitTests.independent
#eval ResultExitTests.external
#eval ResultExitTests.reserved 1
#eval ResultExitTests.reserved 2
#eval FallbackTests.observe 1 [1,2] 0
#eval FallbackTests.observe 1 [] 3
#eval FallbackTests.observe 1 [] 2
#eval FallbackTests.afterFailure
#eval FallbackTests.external
#eval [Action.read,.write 2,.free,.bind 9,.bind 12].map RevocationTests.stale
#eval [Place.slot 34,.ref 11,.ref 10].map RevocationTests.observe
#eval [RevocationTests.plain,RevocationTests.futureRef].map fun h => (execute Heap.step h RevocationTests.later).isSome
#eval [4, 0].map fun n => [false, true].map (Storage.PartitionTests.reuse n)
#eval Storage.PartitionTests.alignedGap
#eval [0, 1, 9].map fun n => Storage.Partition.positiveRequest (Storage.PositiveTests.request n)
#eval Storage.PositiveTests.sample
open Owner.ViewLifetimeTests in
#eval [accept (shared roundTrip), accept (middle replace), accept mixed]
#eval Owner.ViewLifetimeTests.result
open Storage.PinnedTests in
#eval scenario [allocate]
open Storage.PinnedTests in
#eval [compare replace, compare (Arena.resetTrace ArenaTests.cfg), revokeByte 12, revokeByte 13, emptyView]
open Storage.ProtectionTests in
#eval [observe nested, observe twice, during (.ref 8)]
open Storage.ProtectionTests in
#eval [12,13,15,16,19,20].map revokeAt
open Storage.IndependentTests in
#eval [31,32].map boundary
open Storage.IndependentTests in
#eval observe [readers, write 2 0 5]
#eval Storage.IndependentTests.mixed Storage.ProtectionTests.third
#eval (Owner.DeferredTests.finish []).map Prod.snd
#eval [[], [(2,9)], [(1,9)]].map Owner.DeferredTests.observe
#eval [8,12,13].map Owner.DeferredTests.stage
#eval Owner.ReplacementTests.raw
#eval [[],[11],[11,22]].map Owner.ReplacementTests.observe
open Owner.ReplaceTreeTests in
#eval [(step second).isSome, (step dependent).isSome, withOutside.isSome]
#eval Owner.ReplaceTreeTests.external
#eval (SHITalgebra.run (Owner.ReplaceTreeTests.program 100)).map fun h => ([10,20,30,40,50].map h.data, [10,20,30,40,50].map h.epoch)
#eval Owner.ExportDepsTests.consume
#eval [[2],[2,1],[2,3],[2,3,1]].map Owner.ExportDepsTests.explicitResult
#eval Owner.ExportDepsTests.outer
#eval [[4,5],[4,1],[5]].map Owner.ExportDepsTests.nested
#eval (Owner.SharedView.compile Owner.SharedViewTests.root Owner.SharedViewTests.reads).map
  (fun es => es.map Owner.Split.Event.addr)
#eval (Owner.SharedView.run Owner.SharedViewTests.root Owner.SharedViewTests.siblings
  {data := fun _ => 7}).map (fun b => (b.data 101, b.data 104, b.acc))
#eval (Owner.Split.run Owner.SplitTests.root Owner.SplitTests.nestedWrites).map
  (fun b => (b.data 102, b.data 104, b.acc))
#eval (Owner.Split.run Owner.SplitTests.root Owner.SplitTests.middleWrites {data := fun _ => 7}).map
  (fun b => (b.data 100, b.data 104, b.data 107, b.acc))
open Owner.BorrowTests in
#eval [Owner.Borrow.check readers, Owner.Borrow.check (loan .shared (.seq writeA (.atom (.read 10)))),
       Owner.Borrow.check (loan .excl readA), Owner.Borrow.check chain]
#eval (Owner.Borrow.run Owner.BorrowTests.chain).map (fun (_, h) => (h.acc, h.data 10, h.epoch 10))
#eval (Owner.run [.create 1 9 7, .move 1 2]).map (fun (e, h) => (e 1, e 2, h.data 9, h.epoch 9))
def block := Owner.withCleanup Owner.empty [.create 1 9 7, .move 1 2, .create 1 8 5] [1]
#eval (block.bind Owner.run).map (fun (_, h) => (h.data 8, h.epoch 8, h.data 9, h.epoch 9))
#eval [true, false].map Owner.JoinTests.changes
#eval (Owner.JoinTests.joined.bind fun f => f.advance [.read 4, .free 4]).isSome
#eval (Owner.JoinTests.aliased.join? Owner.JoinTests.replace).isSome
open Owner.LoopTests
#eval (checked.bind fun g => g.advance finish).isSome
#eval [0,1,5].map observe
#eval (entry.bind fun g => g.checkWhile [] loses).isSome
#eval [Owner.JumpTests.observe Owner.JumpTests.jumps [false],
       Owner.JumpTests.observe Owner.JumpTests.jumps [true],
       Owner.JumpTests.observe Owner.JumpTests.falls [true]]
#eval [true, false].map fun relay => [1, 3].map (Owner.ReturnTests.observe relay)
#eval Owner.ReturnBalanceTests.report true false 1
#eval Owner.ReturnBalanceTests.report true false 3
#eval Owner.ReturnBalanceTests.report true true 3
#eval Owner.ReturnBalanceTests.report true true 1
#eval Owner.ReturnExitTests.observe Owner.ReturnExitTests.old 5
#eval Owner.ReturnExitTests.observe Owner.ReturnExitTests.leaked 2
#eval Owner.ReturnExitTests.observe Owner.ReturnExitTests.missing 4
#eval Owner.ReturnExitTests.observe Owner.ReturnExitTests.replaced 5
#eval Owner.ReturnExitTests.observe Owner.ReturnExitTests.fresh 4
#eval Owner.BundleTests.automatic
#eval [Owner.BundleTests.generated [8, 2, 3] [(2, 20)],
       Owner.BundleTests.generated [2, 3] [(2, 20)]]
#eval Owner.CreationTests.history
#eval Owner.CreationTests.playback
#eval Owner.CreationTests.reused.map fun (st, h) => (st.history, h.data 34, h.epoch 34)
open Owner.AggregateTests in
#eval order packet
open Owner.AggregateTests in
#eval observe seed packet keepChild []
open Owner.AggregateTests in
#eval observe seed packet keepChild [(2,22)]
open Owner.AggregateTests in
#eval observe seed packet both [(1,11),(2,22)]
#eval Owner.AggregateTests.borrowedArena
open Owner.DispatchTests in
#eval (request plain single).isSome
open Owner.DispatchTests in
#eval [true, false].map (observe rich .ignore)
#eval [true, false].map Owner.DispatchTests.sameSlot
open Owner.DispatchTests in
#eval (wrongTag rich, wrongTag plain)
open Owner.NestedResultTests in
#eval [caller .owned, caller .external]
open Owner.NestedResultTests in
#eval [observe .ignore .owned true, observe .ignore .external true, observe keep .owned false]
open Owner.NestedResultTests in
#eval ((plan (.unpack {handlers with owned := some omitArena})).isSome, wrong .owned .external, wrong .external .owned)
open Owner.SameTagTests in
#eval (links left, links right, (plan source).map (·.order))
#eval [true,false].map Owner.CandidateTests.inspect
#eval [[45,34,12],[12,34,45],[34],[34,12,45],[34,45,12]].map Owner.CandidateTests.order
#eval [1,2].map Owner.ProviderTests.observe
#eval Owner.ProviderTests.invalid 1 2
#eval [2,1].map (Owner.ProviderTests.reuse 1)
#eval Owner.DynamicTests.inspect Owner.DynamicTests.batches
#eval [[12],[12,45]].map Owner.DynamicTests.checkSources
#eval Owner.DynamicTests.misuse
#eval Owner.DynamicTests.escape
#eval [1,2].map Owner.DynamicTests.route
#eval Owner.HandleTests.inspect Owner.HandleTests.mixed
#eval Owner.HandleTests.reuse 1
#eval Owner.HandleTests.reuse 2
open Owner.ResizeTests in
#eval report [first,second]
open Owner.ResizeTests in
#eval report [first,short,second]
#eval Owner.ResizeTests.closeAfterError
open Owner.ResizeViewTests in
#eval observe (borrow tooBig)
open Owner.ResizeViewTests in
#eval observe (.seq readOne tooBig)
open Owner.ResizeViewTests in
#eval observe (.seq reuse (.read 20 0))
open Owner.ResizeViewTests in
#eval observe (.seq reuse readOne)
open Owner.SiblingTests in
#eval report viewA expand
open Owner.SiblingTests in
#eval report viewA (.seq expand migrate)
open Owner.SiblingTests in
#eval report viewA oom
#eval Owner.SiblingTests.collision
open ContractTests in
#eval [arenaReport [other], arenaReport [other,other], arenaReport [clear,reuse]]
open ContractTests in
#eval [observe [first], observe [first,second], observe [first,conflict], observe [first,short,conflict]]
open Storage.ImpactTests in
#eval [report (rebuild 20), report (rebuild 16), report (rebuild 12)]
open Storage.AlternativesTests in
#eval [room 3, room 4]
open Storage.AlternativesTests in
#eval [chosen 3 [2], chosen 4 [2], chosen 3 [1], chosen 4 [1]]
open Storage.ReadJoinTests in
#eval [observe current 4 0, observe current 3 0, observe old 4 0, observe old 3 0]
open Storage.ReadJoinTests in
#eval [named 2, named 3, mixed, bound current branches [2]]
open Storage.WriteJoinTests in
#eval [checkWrite (outer []) both, checkWrite (outer [2]) both, checkWrite (outer [1]) safe]
#eval [Storage.WriteJoinTests.observe 4, Storage.WriteJoinTests.observe 3]
#eval Storage.WriteJoinTests.nested
#eval Storage.LoanJoinTests.verdict
#eval Storage.LoanJoinTests.result
#eval Storage.LoanJoinTests.combined
#eval Storage.LoanPinsTests.nested
#eval Storage.LoanPinsTests.verdict
#eval Storage.LoanPinsTests.moved 47
#eval Storage.LoanPinsTests.plan (fun _ => .skip)
#eval Storage.ViewPinsTests.nested
#eval Storage.ViewPinsTests.trial 2 2
#eval Storage.ViewPinsTests.exitPath
#eval Storage.ViewPinsTests.together
#eval Storage.ViewPinsTests.withLoan
#eval Storage.SplitPinsTests.boundary
#eval Storage.SplitPinsTests.observe
#eval Storage.SplitPinsTests.permissions
#eval Storage.SplitPinsTests.sibling
#eval Storage.SplitCommuteTests.pair .read .read
#eval Storage.SplitCommuteTests.pair .read (.write 22)
#eval Storage.SplitCommuteTests.pair (.write 11) .read
#eval Storage.SplitCommuteTests.pair (.write 11) (.write 22)
#eval Storage.SplitCommuteTests.conflict
#eval Storage.InterleaveTests.allOrders
#eval Storage.SplitCommuteTests.report Storage.InterleaveTests.early
#eval Storage.SplitCommuteTests.report Storage.InterleaveTests.late
#eval Storage.ReactiveTests.report Storage.ReactiveTests.inc Storage.ReactiveTests.twice Storage.ReactiveTests.mixed
#eval Storage.ReactiveTests.report Storage.ReactiveTests.branch Storage.ReactiveTests.change [.left,.right]
#eval Storage.ReactiveTests.report Storage.ReactiveTests.branch Storage.ReactiveTests.change [.right,.left,.left]
#eval Owner.TransferExitTests.observe [11,12]
#eval Owner.TransferExitTests.during
#eval Owner.TransferExitTests.afterReaders
#eval Owner.MailboxTests.discard.map Owner.MailboxTests.report
#eval Owner.MailboxTests.deliver.map Owner.MailboxTests.report
#eval Owner.MailboxTests.retry
#eval Owner.CloseSendTests.drain
#eval Owner.CloseSendTests.discard
#eval Owner.SendersTests.handover
#eval Owner.SendersTests.staggered
#eval Owner.SenderSpawnTests.createFirst
#eval Owner.SenderSpawnTests.exitFirst
#eval Owner.SenderSpawnTests.reuse
#eval ForkTreeTests.layout
#eval ForkTreeTests.settle
#eval TaskSendTests.twice
#eval TaskSendTests.replaced
#eval TaskSendTests.replacedSender
#eval TaskReceiveTests.roundTrip
#eval TaskReceiveTests.held
#eval TaskReceiveTests.closeFirst
#eval ChannelScopeTests.compareClose
#eval ChannelScopeTests.normal
#eval ChannelScopeTests.held
#eval ChannelCancelTests.beforePost
#eval ChannelCancelTests.mixed
#eval ChannelCancelTests.retry
#eval ChannelCancelTests.senderExit true
#eval ChannelCancelTests.senderExit false
#eval ChannelCancelTests.senderRights
open Owner.SameTagTests in
#eval [observe true true, observe false true, observe true false]
open Owner.SameTagTests in
#eval (plan ⟨ab, ba, Owner.DispatchTests.plain⟩).isSome
#eval [true, false].map (Owner.SharedScopeTests.observe [.read 20])
#eval [true, false].map (Owner.SharedScopeTests.observe Owner.SharedScopeTests.edit)
#eval Owner.SharedScopeTests.exitChecks
#eval [true, false].map Owner.SharedScopeTests.exported
#eval Owner.CommonExitTests.summary
#eval [true, false].map (Owner.CommonExitTests.playback Owner.SharedScopeTests.edit)
#eval [true, false].map Owner.CommonExitTests.order
#eval (Owner.CommonExit.prepare {} Owner.CommonExitTests.opposed
  Owner.CommonExitTests.names Owner.CommonExitTests.names).isSome
#eval Owner.ResidueTests.snapshot
#eval [true, false].map Owner.ResidueTests.playback
#eval (Owner.ResidueTests.plan >>= fun p => Owner.Residue.close p [20] [(20, 30)] [1, 2, 30] []).isSome
#eval Owner.ResidueTests.sharedParent.map (fun j => j.remaining.history.links)
#eval Owner.ResidueTests.afterOpposed.isSome
#eval StorageTests.overlapResults
#eval StorageTests.accepts [StorageTests.start, ⟨.create 2 22 StorageTests.c, StorageTests.moved⟩]
#eval StorageTests.observed
#eval ArenaTests.layout
#eval ArenaTests.observe (ArenaTests.old ++ [ArenaTests.readOld])
#eval (ArenaTests.executeArena (ArenaTests.reused ++ [ArenaTests.readOld])).isSome
#eval ArenaTests.observe (ArenaTests.reused ++ [.use (.slot 1) .read])
#eval ArenaTests.observe (ArenaTests.freeOne ++ [.reset, .reset])
#eval ArenaTests.replay (ArenaTests.freeOne ++ [.reset] ++ ArenaTests.pair)
#eval ArenaLoopTests.compiled
#eval [0, 1, 5].map ArenaLoopTests.compare
#eval ArenaLoopTests.duringReset
#eval (Arena.Loop.checkRound ArenaTests.cfg ArenaLoopTests.drifts).isSome
#eval (SHITalgebra.run ArenaLoopTests.stale).isSome
#eval (ArenaLoopTests.stale.foldl Untagged.step {}).acc
