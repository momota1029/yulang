import Fresh
import Lean.Elab.Command
import Lean.Util.CollectAxioms

-- Check every declaration from Fresh, including executable definitions,
-- private helpers and generated constants. Each check follows dependencies
-- into imported libraries. The individual reports index the main results.
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Fresh).isPrefixOf m do continue
    for c in data.constants do
      checked := checked + 1
      for a in ← collectAxioms c.name do
        unless a == ``propext || a == ``Quot.sound do
          throwError "{c.name} depends on unexpected axiom {a}"
  logInfo m!"Checked {checked} declarations in Fresh (only propext and Quot.sound allowed)"

open Fresh

#print axioms Fresh.FloatMethods.arity
#print axioms Fresh.FloatMethods.dispatch
#print axioms Fresh.FloatMethods.accepts
#print axioms Fresh.Binders.exports_exact
#print axioms Fresh.Binders.exports_cost
#print axioms Fresh.Binders.Plan.emitted
#print axioms Fresh.Binders.Plan.exact_binding
#print axioms Fresh.Binders.Plan.linked_exact
#print axioms Fresh.ScriptSurface.application
#print axioms Fresh.ScriptSurface.nodes
#print axioms Fresh.ScriptSurface.half_open
#print axioms Fresh.ScriptSurface.visits
#print axioms Fresh.ScriptSurface.assigned
#print axioms Fresh.ScriptSurface.selected
#print axioms Fresh.ModuleScope.allowed
#print axioms Fresh.ModuleScope.nearest
#print axioms Fresh.ModuleScope.frames
#print axioms Fresh.Effect.ScriptRows.Modules.resolved
#print axioms Fresh.Effect.ScriptRows.Modules.selected
#print axioms Fresh.Effect.ScriptRows.Modules.aliases
#print axioms Fresh.Effect.ScriptRows.Modules.all_linked
#print axioms Fresh.Effect.ScriptRows.Modules.exact
#print axioms Fresh.Rule.Item.tokenAt_exact
#print axioms Fresh.Rule.Item.tokenAt_valid
#print axioms Fresh.Rule.Item.tokenAt_fast
#print axioms Fresh.Rule.wordFast_exact
#print axioms Fresh.Rule.captures_exact
#print axioms Fresh.Rule.skip_silent_misses
#print axioms Fresh.Rule.skip_exhausted_span
#print axioms Fresh.Rule.seqRest_eq
#print axioms Fresh.Rule.firstRest_eq
#print axioms Fresh.Rule.seq_exact
#print axioms Fresh.Rule.exact
#print axioms Fresh.Rule.payload_match
#print axioms Fresh.Rule.prefix_whole
#print axioms Fresh.Rule.positions_stall
#print axioms Fresh.Rule.trial_failure
#print axioms Fresh.Rule.trial_success
#print axioms Fresh.Rule.first_success
#print axioms Fresh.Rule.first_span
#print axioms Fresh.Rule.collect_map
#print axioms Fresh.Rule.suffix
#print axioms Fresh.Rule.committed
#print axioms Fresh.Rule.cost
#print axioms Fresh.PatternChoice.commits
#print axioms Fresh.PatternChoice.matched
#print axioms Fresh.PatternChoice.shared
#print axioms Fresh.PatternChoice.bound
#print axioms Fresh.Interval.UnionFlow.WeakCalls.connected
#print axioms Fresh.Interval.UnionFlow.WeakCalls.models
#print axioms Fresh.Interval.UnionFlow.WeakCalls.exact
#print axioms Fresh.Interval.UnionFlow.WeakCalls.offers
#print axioms Fresh.Interval.UnionFlow.WeakCalls.size
#print axioms Fresh.Interval.UnionFlow.TypeAlias.same
#print axioms Fresh.Interval.UnionFlow.TypeAlias.unique
#print axioms Fresh.Interval.UnionFlow.TypeAlias.exact
#print axioms Fresh.Interval.UnionFlow.TypeAlias.bound
#print axioms Fresh.ScriptHandler.first
#print axioms Fresh.ScriptHandler.stack
#print axioms Fresh.ScriptHandler.shallow
#print axioms Fresh.ScriptHandler.wrapped
#print axioms Fresh.ScriptHandler.windows
#print axioms Fresh.ScriptHandler.multishot
#print axioms Fresh.ScriptHandler.unchanged
#print axioms Fresh.ScriptHandler.elide
#print axioms Fresh.ScriptTail.outside
#print axioms Fresh.ScriptTail.install
#print axioms Fresh.ScriptTail.parallel
#print axioms Fresh.ScriptTail.rotate
#print axioms Fresh.ScriptTail.cost
#print axioms Fresh.ScriptHandlerState.outside
#print axioms Fresh.ScriptHandlerState.field
#print axioms Fresh.ScriptHandlerState.reload
#print axioms Fresh.ScriptHandlerState.staged
#print axioms Fresh.ScriptHandlerState.restart_args
#print axioms Fresh.ScriptHandlerState.compile
#print axioms Fresh.ScriptHandlerState.resume
#print axioms Fresh.ScriptQueue.Queue.append
#print axioms Fresh.ScriptQueue.Queue.oldest
#print axioms Fresh.ScriptQueue.Queue.rotate_view
#print axioms Fresh.ScriptQueue.Task.fork_order
#print axioms Fresh.ScriptQueue.Task.pause_order
#print axioms Fresh.ScriptQueue.Task.finish_order
#print axioms Fresh.TaskLifetime.stale_notification
#print axioms Fresh.TaskLifetime.closed
#print axioms Fresh.TaskLifetime.at_most_one_resume
#print axioms Fresh.TaskLifetime.release_balance
#print axioms Fresh.TaskLifetime.writes_after_resume
#print axioms Fresh.TaskLifetime.cancellation
#print axioms Fresh.TaskLifetime.drain_waits
#print axioms Fresh.TaskLifetime.no_orphans
#print axioms Fresh.TaskLifetime.cancel_closes_at_boundary
#print axioms Fresh.ScriptQueue.Queue.charge
#print axioms Fresh.ScriptQueue.Queue.credit
#print axioms Fresh.ScriptQueue.weight
#print axioms Fresh.ScriptQueue.exact
#print axioms Fresh.ScriptConfig.step
#print axioms Fresh.ScriptConfig.walk
#print axioms Fresh.ScriptConfig.exact
#print axioms Fresh.Effect.ScriptRows.instantiate
#print axioms Fresh.Effect.ScriptRows.Graph.exact
#print axioms Fresh.Effect.ScriptRows.Products.first
#print axioms Fresh.Effect.ScriptRows.Products.width
#print axioms Fresh.Effect.ScriptRows.Products.guaranteed
#print axioms Fresh.Effect.ScriptRows.Products.unseeded
#print axioms Fresh.Effect.ScriptRows.Products.linked
#print axioms Fresh.Effect.ScriptRows.Products.models
#print axioms Fresh.Effect.ScriptRows.Products.exact
#print axioms Fresh.Effect.ScriptRows.Products.call
#print axioms Fresh.Effect.ScriptRows.Defaults.opened
#print axioms Fresh.Effect.ScriptRows.Defaults.compose
#print axioms Fresh.Effect.ScriptRows.Defaults.models
#print axioms Fresh.Effect.ScriptRows.Defaults.exact
#print axioms Fresh.Effect.ScriptRows.Defaults.positional
#print axioms Fresh.Effect.ScriptRows.Omission.reached
#print axioms Fresh.Effect.ScriptRows.Omission.exact
#print axioms Fresh.Effect.ScriptRows.Omission.permuted
#print axioms Fresh.Effect.ScriptRows.Omission.insert
#print axioms Fresh.Effect.ScriptRows.Omission.wait
#print axioms Fresh.Effect.ScriptRows.Omission.positions
#print axioms Fresh.Effect.ScriptRows.Omission.inferred
#print axioms Fresh.Effect.ScriptRows.Contract.exact
#print axioms Fresh.Effect.ScriptRows.Contract.pattern
#print axioms Fresh.Effect.ScriptRows.Contract.domain
#print axioms Fresh.Effect.ScriptRows.Contract.strict
#print axioms Fresh.Effect.ScriptRows.Contract.universal
#print axioms Fresh.Effect.ScriptRows.Contract.inferred
#print axioms Fresh.Effect.Dot.conflict_exact
#print axioms Fresh.Effect.Dot.conflict_ambiguous
#print axioms Fresh.Effect.ScriptRows.Spreads.lookup
#print axioms Fresh.Effect.ScriptRows.Spreads.accepts_tail
#print axioms Fresh.Effect.ScriptRows.Spreads.split
#print axioms Fresh.Effect.ScriptRows.Spreads.strict_model
#print axioms Fresh.Effect.ScriptRows.Spreads.exact
#print axioms Fresh.Effect.ScriptRows.Records.marker
#print axioms Fresh.Effect.ScriptRows.Records.clean
#print axioms Fresh.Effect.ScriptRows.Records.routed
#print axioms Fresh.Effect.ScriptRows.Records.accepted
#print axioms Fresh.Effect.ScriptRows.Records.exact
#print axioms Fresh.Effect.ScriptRows.OpenRecord.represent
#print axioms Fresh.Effect.ScriptRows.OpenRecord.accepted
#print axioms Fresh.Effect.ScriptRows.OpenRecord.minimum
#print axioms Fresh.Effect.ScriptRows.OpenRecord.selected
#print axioms Fresh.Effect.ScriptRows.OpenRecord.size
#print axioms Fresh.Effect.ScriptRows.OpenRecord.split
#print axioms Fresh.Effect.ScriptRows.OpenRecord.least
#print axioms Fresh.Effect.ScriptRows.OpenRecord.supplied
#print axioms Fresh.Effect.ScriptRows.OpenRecord.default_exact
#print axioms Fresh.Effect.ScriptRows.OpenRecord.nested
#print axioms Fresh.Effect.ScriptRows.OpenRecord.feasible
#print axioms Fresh.Effect.ScriptRows.OpenRecord.routes
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Handler.exact
#print axioms Fresh.Effect.ScriptRows.OpenRecord.generated
#print axioms Fresh.Effect.ScriptRows.OpenRecord.principal
#print axioms Fresh.Effect.ScriptRows.OpenRecord.accepted_iff
#print axioms Fresh.Effect.ScriptRows.OpenRecord.handled
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.allowed
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.binds
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.possible
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.charged
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.principal
#print axioms Fresh.Effect.ScriptRows.OpenRecord.Binding.accepted_iff
#print axioms Fresh.Effect.ScriptRows.Clauses.removed
#print axioms Fresh.Effect.ScriptRows.Clauses.shielded
#print axioms Fresh.Effect.ScriptRows.Clauses.compiled
#print axioms Fresh.Effect.ScriptRows.Clauses.Code.invisible
#print axioms Fresh.Effect.ScriptRows.Clauses.Code.shallow
#print axioms Fresh.Effect.ScriptRows.Clauses.Code.sound
#print axioms Fresh.Effect.ScriptRows.Clauses.principal
#print axioms Fresh.Effect.ScriptRows.Annotations.models
#print axioms Fresh.Effect.ScriptRows.Annotations.many
#print axioms Fresh.Effect.ScriptRows.Annotations.principal
#print axioms Fresh.Effect.ScriptRows.Annotations.handled
#print axioms Fresh.Effect.ScriptRows.Clauses.accepted_iff
#print axioms Fresh.Effect.ScriptRows.Clauses.handled
#print axioms Fresh.Effect.ScriptRows.Clauses.Term.sound
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.checked
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.inferred
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.residual_exact
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.bound
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.closed
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.effects
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.twice
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.empty
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.returns
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.keeps
#print axioms Fresh.Effect.ScriptRows.Clauses.Examples.next
#print axioms Fresh.Effect.ScriptRows.forward
#print axioms Fresh.Effect.ScriptRows.activate
#print axioms Fresh.Effect.ScriptRows.twice
#print axioms Fresh.Effect.ScriptRows.release_protect
#print axioms Fresh.Effect.ScriptRows.pass_iff
#print axioms Fresh.Effect.ScriptRows.Filtered.closed
#print axioms Fresh.Effect.ScriptRows.Filtered.projected
#print axioms Fresh.Effect.ScriptRows.release_admit
#print axioms Fresh.Effect.ScriptRows.admit_raw
#print axioms Fresh.Effect.ScriptRows.nested
#print axioms Fresh.Effect.ScriptRows.Filtered.route_exact
#print axioms Fresh.Effect.ScriptRows.Filtered.nested_forward
#print axioms Fresh.Effect.ScriptRows.Filtered.summary_exact
#print axioms Fresh.Effect.ScriptRows.Callback.member
#print axioms Fresh.Effect.ScriptRows.Callback.signed
#print axioms Fresh.Effect.ScriptRows.Callback.raw_residual
#print axioms Fresh.Effect.ScriptRows.Callback.projected
#print axioms Fresh.Effect.ScriptRows.Callback.graph_projected
#print axioms Fresh.Effect.ScriptRows.Callback.upper
#print axioms Fresh.Effect.ScriptRows.Callback.Examples.siblings
#print axioms Fresh.Effect.ScriptRows.Callback.Examples.outer_weight
#print axioms Fresh.Effect.ScriptRows.Covariant.absorbs
#print axioms Fresh.Effect.ScriptRows.Covariant.includes
#print axioms Fresh.Effect.ScriptRows.Covariant.reverse_iff
#print axioms Fresh.Effect.ScriptRows.Covariant.strict
#print axioms Fresh.Effect.ScriptRows.Composition.conditional
#print axioms Fresh.Effect.ScriptRows.Composition.exact
#print axioms Fresh.Effect.ScriptRows.Composition.apply_value
#print axioms Fresh.Effect.ScriptRows.Composition.glob
#print axioms Fresh.Effect.ScriptRows.Composition.bypass
#print axioms Fresh.Effect.ScriptRows.Composition.staged
#print axioms Fresh.Effect.ScriptRows.Composition.glob_staged
#print axioms Fresh.Effect.ScriptRows.Composition.strict
#print axioms Fresh.Effect.ScriptRows.Composition.handler
#print axioms Fresh.Effect.ScriptRows.Composition.captured
#print axioms Fresh.Effect.ScriptRows.Composition.twice
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.project_exact
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.certified
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.release_exact
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.absent
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.unchanged
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.forwards
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.order
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.graph_exact
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Probe.exact
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Probe.certified
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Probe.no_self_support
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.miss
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.singleton
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.skip
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.absent
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.sound
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.principal
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.graph
#print axioms Fresh.Effect.ScriptRows.Composition.Stage.Execution.dictionary
#print axioms Fresh.ScriptFair.exact
#print axioms Fresh.ScriptFair.fair
#print axioms Fresh.ScriptFair.overlap
#print axioms Fresh.ScriptFair.same_code
#print axioms Fresh.ScriptCall.enter
#print axioms Fresh.ScriptCall.forward
#print axioms Fresh.ScriptCall.replay
#print axioms Fresh.ScriptCall.writes_count
#print axioms Fresh.ScriptCall.enclosing
#print axioms Fresh.ScriptCall.once
#print axioms Fresh.ScriptLayout.forced
#print axioms Fresh.ScriptLayout.equal
#print axioms Fresh.ScriptLayout.complete
#print axioms Fresh.ScriptLayout.exact
#print axioms Fresh.ScriptLayout.bound
#print axioms Fresh.ScriptLayout.Run.step
#print axioms Fresh.ScriptLayout.Run.simulate
#print axioms Fresh.ScriptLayout.Run.generated
#print axioms Fresh.ScriptLayout.Run.infer
#print axioms Fresh.ScriptLayout.Run.compiled
#print axioms Fresh.ScriptLayout.Run.cost
#print axioms Fresh.ScriptLayout.Replay.infer
#print axioms Fresh.ScriptLayout.Replay.shared
#print axioms Fresh.ScriptLayout.Replay.build
#print axioms Fresh.ScriptLayout.Replay.returns
#print axioms Fresh.ScriptLayout.Replay.many
#print axioms Fresh.ScriptLayout.Replay.compiled
#print axioms Fresh.ScriptLayout.Replay.budget
#print axioms Fresh.ScriptList.Port.invariant
#print axioms Fresh.ScriptList.Port.infer
#print axioms Fresh.ScriptList.Port.empty_calls
#print axioms Fresh.ScriptList.Port.transfer_read
#print axioms Fresh.ScriptList.Port.receives
#print axioms Fresh.ScriptList.Port.reuse
#print axioms Fresh.ScriptList.Port.forward
#print axioms Fresh.ScriptList.Port.replies
#print axioms Fresh.ScriptCenters.sound
#print axioms Fresh.ScriptCenters.least
#print axioms Fresh.ScriptCenters.complete
#print axioms Fresh.ScriptCenters.bound
#print axioms Fresh.Interval.UnionFlow.Ports.generated
#print axioms Fresh.Interval.UnionFlow.Ports.expand
#print axioms Fresh.Interval.UnionFlow.Ports.sound
#print axioms Fresh.Interval.UnionFlow.Ports.complete
#print axioms Fresh.Interval.UnionFlow.Ports.principal
#print axioms Fresh.Interval.UnionFlow.Ports.size
#print axioms Fresh.Interval.UnionFlow.Ports.bound
#print axioms Fresh.Interval.UnionFlow.Ports.dispatch
#print axioms Fresh.Interval.UnionFlow.Ports.infer
#print axioms Fresh.Interval.UnionFlow.FamilyRows.dispatch
#print axioms Fresh.Interval.UnionFlow.FamilyRows.linked
#print axioms Fresh.Interval.UnionFlow.FamilyRows.reopen
#print axioms Fresh.Interval.UnionFlow.FamilyRows.principal
#print axioms Fresh.Interval.UnionFlow.FamilyRows.State.scheme
#print axioms Fresh.Interval.UnionFlow.FamilyRows.State.execution
#print axioms Fresh.Interval.UnionFlow.FamilyRows.State.exact
#print axioms Fresh.Interval.UnionFlow.FamilyRows.State.uniform
#print axioms Fresh.Interval.UnionFlow.FamilyRows.State.evaluate
#print axioms Fresh.Interval.UnionFlow.Ports.transfer
#print axioms Fresh.Effect.Echo.Script.rank
#print axioms Fresh.Effect.Echo.Script.count
#print axioms Fresh.Effect.Echo.Script.simulate
#print axioms Fresh.Effect.Echo.Script.compile
#print axioms Fresh.Effect.Errors.terminal
#print axioms Fresh.Effect.Errors.request
#print axioms Fresh.Effect.Errors.compile
#print axioms Fresh.Effect.Errors.exact
#print axioms Fresh.Effect.Errors.routes
#print axioms Fresh.Effect.Errors.member
#print axioms Fresh.Effect.Errors.fusion
#print axioms Fresh.Effect.Errors.miss
#print axioms Fresh.Effect.Errors.forward
#print axioms Fresh.Effect.Errors.size
#print axioms Fresh.Effect.Packet.restore
#print axioms Fresh.Effect.Packet.criterion
#print axioms Fresh.Effect.Packet.slots
#print axioms Fresh.Effect.Packet.compile
#print axioms Fresh.Effect.Packet.exact
#print axioms Fresh.Effect.Packet.FieldMatch.miss
#print axioms Fresh.Effect.Packet.FieldMatch.present
#print axioms Fresh.Effect.Packet.FieldMatch.sound
#print axioms Fresh.Effect.Packet.FieldMatch.dispatch
#print axioms Fresh.Effect.Packet.FieldMatch.restored
#print axioms Fresh.Effect.Packet.FieldMatch.compiled
#print axioms Fresh.Effect.Packet.FieldMatch.Join.selected
#print axioms Fresh.Effect.Packet.FieldMatch.Join.Plan.safe
#print axioms Fresh.Effect.Packet.FieldMatch.Join.Plan.exact
#print axioms Fresh.Effect.Packet.FieldMatch.Join.Plan.restored
#print axioms Fresh.Effect.Packet.FieldMatch.Join.Plan.matched
#print axioms Fresh.Effect.Packet.FieldMatch.Join.same
#print axioms Fresh.Effect.Packet.FieldMatch.Join.handler
#print axioms Fresh.Effect.Packet.FieldMatch.Join.inferred
#print axioms Fresh.Effect.ScriptRows.Clauses.projected
#print axioms Fresh.Effect.ScriptRows.Clauses.Program.localOffer
#print axioms Fresh.Effect.Packet.FieldMatch.Arm.selected
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.invisible
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.choose_bound
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.sound
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.inferred
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.bound
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.closed
#print axioms Fresh.Effect.Packet.FieldMatch.Store.roundtrip
#print axioms Fresh.Effect.Packet.FieldMatch.Handler.compiled
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.effects
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.skip
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.present
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.twice
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.residual
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.forwarded
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.empty
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.returns
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.retained
#print axioms Fresh.Effect.Packet.FieldMatch.Examples.next
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.absent
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.present
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.total
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.effects
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.Examples.effects
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.Examples.skip
#print axioms Fresh.Effect.Packet.FieldMatch.Nested.Examples.twice
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.exact
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.closed
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.integers
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.calls
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.retained
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.Examples.effects
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.Examples.bound
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.Examples.skip
#print axioms Fresh.Effect.Packet.FieldMatch.Combine.Examples.sum
#print axioms Fresh.ProductCoverage.split
#print axioms Fresh.ProductCoverage.bits
#print axioms Fresh.ProductCoverage.representative
#print axioms Fresh.ProductCoverage.integers
#print axioms Fresh.ProductCoverage.Matrix.hit_iff
#print axioms Fresh.ProductCoverage.Matrix.balance
#print axioms Fresh.ProductCoverage.Matrix.selected
#print axioms Fresh.ProductCoverage.Matrix.exhaustive
#print axioms Fresh.ProductCoverage.Matrix.coverage
#print axioms Fresh.ProductCoverage.Tree.accepts_iff
#print axioms Fresh.ProductCoverage.Tree.onto
#print axioms Fresh.ProductCoverage.Tree.compiled
#print axioms Fresh.ProductCoverage.Tree.exact_coverage
#print axioms Fresh.ProductCoverage.Tree.obligations
#print axioms Fresh.ProductCoverage.Presence.any_value
#print axioms Fresh.ProductCoverage.Presence.accepts_iff
#print axioms Fresh.ProductCoverage.Presence.present
#print axioms Fresh.ProductCoverage.Presence.inferred
#print axioms Fresh.ProductCoverage.Presence.split
#print axioms Fresh.ProductCoverage.Presence.exact_coverage
#print axioms Fresh.ProductCoverage.Presence.counted
#print axioms Fresh.ProductCoverage.Presence.permuted
#print axioms Fresh.ProductCoverage.Presence.Examples.needs_empty
#print axioms Fresh.ProductCoverage.Presence.Examples.with_empty
#print axioms Fresh.ProductCoverage.Presence.Examples.missing_second
#print axioms Fresh.ProductCoverage.Presence.Examples.explicit_required
#print axioms Fresh.ProductCoverage.Presence.Examples.wildcard_reads
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.exhaustive_run
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Build.sound
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.witness
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.independent
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.inferred
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Examples.covered
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Examples.hole
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Examples.effects
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Examples.present
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Product.Examples.twice
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Always.bind_eq
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Supply.exact
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.total
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.same_match
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.same_select
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.same_choose
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.same_trace
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.inferred
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.both
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.closed
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.discharges
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.missing_child
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.missing_replacement
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.guarded
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.forwarded
#print axioms Fresh.Effect.Packet.FieldMatch.Operation.Examples.suspended
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.passes
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.independent
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.inferred
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Boolean.checked
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Boolean.total
#print axioms Fresh.Effect.Packet.FieldMatch.Normal.Boolean.hole
#print axioms Fresh.ScriptPoly.exact
#print axioms Fresh.ScriptPoly.argument
#print axioms Fresh.ScriptPoly.sequence
#print axioms Fresh.ScriptPoly.forget
#print axioms Fresh.ScriptPoly.complete
#print axioms Fresh.ScriptPoly.body
#print axioms Fresh.ScriptPoly.simulate
#print axioms Fresh.ScriptPoly.append_cost
#print axioms Fresh.ScriptPoly.erase_cost
#print axioms Fresh.ScriptPoly.bound
#print axioms Fresh.ScriptPoly.all_checked
#print axioms Fresh.ScriptPoly.count
#print axioms Fresh.ScriptPoly.fetch
#print axioms Fresh.ScriptPoly.compile
#print axioms Fresh.ScriptFormat.instance_exact
#print axioms Fresh.ScriptFormat.complete
#print axioms Fresh.ScriptFormat.correct
#print axioms Fresh.ScriptFormat.allocation
#print axioms Fresh.ScriptFormat.size
#print axioms Fresh.ScriptFormat.suffix
#print axioms Fresh.ScriptFormat.simulate
#print axioms Fresh.ScriptBind.agree
#print axioms Fresh.ScriptBind.stable
#print axioms Fresh.ScriptBind.unfold
#print axioms Fresh.ScriptBind.fair
#print axioms Fresh.ScriptEscape.exact
#print axioms Fresh.ScriptEscape.size
#print axioms Fresh.ScriptEscape.escape
#print axioms Fresh.ScriptEscape.twice
#print axioms Fresh.ScriptEscape.Direct.exact
#print axioms Fresh.ScriptEscape.Direct.covered
#print axioms Fresh.ScriptEscape.Direct.dispatch
#print axioms Fresh.ScriptEscape.Reentry.missing
#print axioms Fresh.ScriptEscape.Reentry.selected
#print axioms Fresh.ScriptEscape.Reentry.Contract.arm
#print axioms Fresh.ScriptEscape.Reentry.execution
#print axioms Fresh.ScriptEscape.CapturedCall.inputs
#print axioms Fresh.ScriptEscape.CapturedCall.bound
#print axioms Fresh.ScriptEscape.CapturedCall.contract
#print axioms Fresh.ScriptHost.terminal
#print axioms Fresh.ScriptHost.checked
#print axioms Fresh.ScriptHost.final_output
#print axioms Fresh.ScriptHost.dispatch
#print axioms Fresh.ScriptHost.direct
#print axioms Fresh.ScriptHost.execution
#print axioms Fresh.Effect.ScriptRows.Sequence.lowering
#print axioms Fresh.Effect.ScriptRows.Sequence.compile
#print axioms Fresh.Effect.ScriptRows.Sequence.correspondence
#print axioms Fresh.Effect.ScriptRows.Sequence.protect
#print axioms Fresh.Effect.ScriptRows.Sequence.activation
#print axioms Fresh.Effect.ScriptRows.Sequence.link
#print axioms Fresh.Effect.ScriptRows.Sequence.least
#print axioms Fresh.Effect.ScriptRows.Sequence.principal
#print axioms Fresh.Effect.ScriptRows.Context.unfold_request
#print axioms Fresh.Effect.ScriptRows.Context.simulate
#print axioms Fresh.Effect.ScriptRows.Context.correspondence
#print axioms Fresh.Effect.ScriptRows.Context.sound
#print axioms Fresh.Effect.ScriptRows.Context.principal
#print axioms Fresh.Effect.ScriptRows.Context.Source.Expr.compile
#print axioms Fresh.Effect.ScriptRows.Context.Source.Report.request
#print axioms Fresh.Effect.ScriptRows.Context.Source.Report.principal
#print axioms Fresh.Effect.ScriptRows.Context.Source.Report.link
#print axioms Fresh.Effect.ScriptRows.Context.Windows.expand_view
#print axioms Fresh.Effect.ScriptRows.Context.Windows.capture
#print axioms Fresh.Effect.ScriptRows.Context.Windows.resume_block
#print axioms Fresh.Effect.ScriptRows.Context.Windows.simulation
#print axioms Fresh.Effect.ScriptRows.Context.Windows.correspondence
#print axioms Fresh.Effect.ScriptRows.Context.Windows.sound
#print axioms Fresh.Effect.ScriptRows.Context.Windows.principal
#print axioms Fresh.Effect.ScriptRows.Context.Windows.accumulate
#print axioms Fresh.Effect.ScriptRows.Context.Windows.link
#print axioms Fresh.Effect.ScriptRows.Context.Code.execute_eval
#print axioms Fresh.Effect.ScriptRows.Context.Code.Block.correct
#print axioms Fresh.Effect.ScriptRows.Context.Code.Body.correct
#print axioms Fresh.Effect.ScriptRows.Context.Code.Image.correct
#print axioms Fresh.Effect.ScriptRows.Context.Code.Image.correspondence
#print axioms Fresh.Effect.ScriptRows.Context.Code.Image.principal
#print axioms Fresh.Effect.ScriptRows.Context.Code.Image.program
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.push_correct
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.shots_correct
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.simulation
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.correspondence
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.program
#print axioms Fresh.Effect.ScriptRows.Context.Code.Counted.principal
#print axioms Fresh.Effect.ScriptRows.Reply.install
#print axioms Fresh.Effect.ScriptRows.Reply.immediate
#print axioms Fresh.Effect.ScriptRows.Reply.move_bind
#print axioms Fresh.Effect.ScriptRows.Reply.correspondence
#print axioms Fresh.Effect.ScriptRows.Reply.sound
#print axioms Fresh.Effect.ScriptRows.Reply.Source.step
#print axioms Fresh.Effect.ScriptRows.Reply.Source.solves
#print axioms Fresh.Effect.ScriptRows.Reply.Source.unique
#print axioms Fresh.Effect.ScriptRows.Reply.Source.execution
#print axioms Fresh.Effect.ScriptRows.Reply.Source.principal
#print axioms Fresh.Effect.ScriptRows.Reply.Source.source_principal
#print axioms Fresh.Effect.ScriptRows.CallbackState.Source.pass
#print axioms Fresh.Effect.ScriptRows.CallbackState.Source.sound
#print axioms Fresh.Effect.ScriptRows.CallbackState.Source.principal
#print axioms Fresh.Effect.ScriptRows.CallbackState.Report.exact
#print axioms Fresh.Effect.ScriptRows.CallbackState.Report.execution
#print axioms Fresh.Effect.ScriptRows.CallbackState.Report.principal
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.closed
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.Report.exact
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.least
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.reinstall
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.Report.holds_iff
#print axioms Fresh.Effect.ScriptRows.CallbackState.Transfer.Report.resume
#print axioms Fresh.Effect.ScriptRows.CallbackState.Routing.Table.step
#print axioms Fresh.Effect.ScriptRows.CallbackState.Routing.Table.dispatch
#print axioms Fresh.Effect.ScriptRows.CallbackState.Routing.Table.residual
#print axioms Fresh.Effect.ScriptRows.CallbackState.Routing.Table.exact
#print axioms Fresh.Effect.ScriptRows.FreshCallback.execute
#print axioms Fresh.Effect.ScriptRows.FreshCallback.principal
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Layout.replay
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Layout.invoke
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.correspondence
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.sound
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.principal
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.Image.restore
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.Image.add_eq
#print axioms Fresh.Effect.ScriptRows.FreshCallback.Payload.Image.exact
#print axioms Fresh.ScriptEscape.Dispatch.selected
#print axioms Fresh.ScriptEscape.Dispatch.covered
#print axioms Fresh.ScriptEscape.Dispatch.unpack
#print axioms Fresh.ScriptEscape.Dispatch.recursive
#print axioms Fresh.ScriptList.Chunk.length
#print axioms Fresh.ScriptList.Chunk.append_valid
#print axioms Fresh.ScriptList.Chunk.append_items
#print axioms Fresh.ScriptList.Chunk.linear
#print axioms Fresh.ScriptList.Chunk.flatten_exact
#print axioms Fresh.ScriptList.Chunk.index
#print axioms Fresh.ScriptList.Chunk.seek_exact
#print axioms Fresh.ScriptList.Chunk.append_fits
#print axioms Fresh.ScriptList.read_merge
#print axioms Fresh.ScriptList.center
#print axioms Fresh.ScriptList.all_paths
#print axioms Fresh.Effect.ScriptRows.Collect.residual
#print axioms Fresh.Effect.ScriptRows.Collect.shielded
#print axioms Fresh.Effect.ScriptRows.Collect.sound
#print axioms Fresh.Effect.ScriptRows.Collect.bind_exact
#print axioms Fresh.Effect.ScriptRows.Collect.exact
#print axioms Fresh.Effect.ScriptRows.Collect.open_tail
#print axioms Fresh.Effect.ScriptRows.ListFlow.forced
#print axioms Fresh.Effect.ScriptRows.ListFlow.invariant
#print axioms Fresh.Effect.ScriptRows.ListFlow.append_forced
#print axioms Fresh.Effect.ScriptRows.ListFlow.append_bound
#print axioms Fresh.Effect.ScriptRows.ListFlow.append_interval
#print axioms Fresh.Effect.ScriptRows.ListFlow.fixed_append
#print axioms Fresh.Effect.ScriptRows.ListFlow.projection
#print axioms Fresh.Effect.ScriptRows.ListFlow.execution
#print axioms Fresh.Effect.ScriptRows.ListFlow.unique_tail
#print axioms Fresh.Effect.ScriptRows.ListFlow.empty_tail
#print axioms Fresh.Effect.ScriptRows.ListFlow.read_exact
#print axioms Fresh.Effect.ScriptRows.Index.Report.discharge
#print axioms Fresh.Effect.ScriptRows.Index.Report.reopen
#print axioms Fresh.Effect.ScriptRows.Index.Report.flow
#print axioms Fresh.Effect.ScriptRows.Index.Report.list
#print axioms Fresh.Effect.ScriptRows.Index.Report.call_exact
#print axioms Fresh.Effect.ScriptRows.Index.Report.read_field
#print axioms Fresh.Effect.ScriptRows.MethodBody.exact_check
#print axioms Fresh.Effect.ScriptRows.MethodBody.invoke
#print axioms Fresh.Effect.ScriptRows.MethodBody.row_exact
#print axioms Fresh.Effect.ScriptRows.MethodBody.registered
#print axioms Fresh.Effect.ScriptRows.MethodPermission.exact_check
#print axioms Fresh.Effect.ScriptRows.MethodPermission.total
#print axioms Fresh.Effect.ScriptRows.MethodPermission.exact_tree
#print axioms Fresh.Effect.ScriptRows.MethodPermission.rejected
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.step
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.sound
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.invoke
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.Frame.agree
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.Frame.captured
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.Frame.static_tag
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.Frame.skip_self
#print axioms Fresh.Effect.ScriptRows.RecursiveMember.checked
#print axioms Fresh.Effect.ScriptRows.RecursiveMember.safe
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.run_prefix
#print axioms Fresh.Effect.ScriptRows.MethodRecursion.stable
#print axioms Fresh.Effect.ScriptRows.RecursiveMember.sum_trace
#print axioms Fresh.Effect.ScriptRows.RecursiveMember.sum_replay
#print axioms Fresh.Effect.ScriptRows.RecursiveMember.sum_forward
#print axioms Fresh.Effect.ScriptRows.Prerequisites.descend
#print axioms Fresh.Effect.ScriptRows.Prerequisites.project_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.query_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.query_unique
#print axioms Fresh.Effect.ScriptRows.Prerequisites.delegate
#print axioms Fresh.Effect.ScriptRows.Prerequisites.handle
#print axioms Fresh.Effect.ScriptRows.Prerequisites.shared_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.redirect
#print axioms Fresh.Effect.ScriptRows.Prerequisites.same_answer
#print axioms Fresh.Effect.ScriptRows.Prerequisites.siblings
#print axioms Fresh.Effect.ScriptRows.Prerequisites.column_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.column_independent
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.same_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.offers
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.read_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.test_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.check_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.query_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.substitute
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.redirect
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.handle
#print axioms Fresh.Effect.ScriptRows.Prerequisites.Inputs.smaller_iff
#print axioms Fresh.Effect.ScriptRows.Prerequisites.Inputs.universal_iff
#print axioms Fresh.Effect.ScriptRows.Prerequisites.Inputs.input_eq_iff
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.inner_key
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.select_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.replay_bound
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.sound
#print axioms Fresh.Effect.ScriptRows.Prerequisites.RowEq.Dispatch.observed
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.widen_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.column
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.fields_exact
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.dispatch
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.Tag.equal
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverJoin.Tag.column
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.packed
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.restored
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.restoredFields
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.transfer
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.dispatch
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.call
#print axioms Fresh.Effect.ScriptRows.Prerequisites.ReceiverPort.handler
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.principal
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.shared
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.compression_iff
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.execution
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.checked
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.drive_safe
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.handlers
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.upper
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.active
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.shared_live
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.least
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.handled
#print axioms Fresh.Effect.ScriptRows.DictionaryRows.Report.joint
#print axioms Fresh.Effect.ScriptRows.Index.Report.twoShot
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Report.agrees_iff
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Report.rows_exact
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Report.elements_exact
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Report.collector
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Report.execution
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.stages
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.search_ok
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.handling
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.result
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.Read.frame
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.Read.seek
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.Read.agrees
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Indexed.Read.exact
#print axioms Fresh.Effect.ScriptRows.CollectorCheck.Tree.run
#print axioms Fresh.Effect.ScriptRows.Each.exact
#print axioms Fresh.Effect.ScriptRows.Each.forwarded
#print axioms Fresh.Effect.ScriptRows.Each.run
#print axioms Fresh.Effect.ScriptRows.Each.Iteration.residual
#print axioms Fresh.Effect.ScriptRows.Each.Iteration.execution
#print axioms Fresh.Effect.ScriptRows.Each.Iteration.full
#print axioms Fresh.Effect.ScriptRows.Fold.invariant
#print axioms Fresh.Effect.ScriptRows.Fold.sound
#print axioms Fresh.Effect.ScriptRows.Fold.principal
#print axioms Fresh.Effect.ScriptRows.Fold.Body.checked
#print axioms Fresh.Effect.ScriptRows.Fold.Body.execute
#print axioms Fresh.Effect.ScriptRows.Fold.Report.values_iff
#print axioms Fresh.Effect.ScriptRows.Fold.Report.row_iff
#print axioms Fresh.Effect.ScriptRows.Fold.Report.projected
#print axioms Fresh.Effect.ScriptRows.Fold.Report.execution
#print axioms Fresh.Effect.ScriptRows.ForIn.capture
#print axioms Fresh.Effect.ScriptRows.ForIn.residual
#print axioms Fresh.Effect.ScriptRows.ForIn.pending
#print axioms Fresh.Effect.ScriptRows.ForIn.execution
#print axioms Fresh.Effect.ScriptRows.StateRows.Report.paths
#print axioms Fresh.Effect.ScriptRows.StateRows.Report.partial_empty
#print axioms Fresh.Effect.ScriptRows.StateRows.Report.exact
#print axioms Fresh.Effect.ScriptRows.Exchange.Tree.append_iff
#print axioms Fresh.Effect.ScriptRows.Exchange.sound
#print axioms Fresh.Effect.ScriptRows.Exchange.principal
#print axioms Fresh.Effect.ScriptRows.Exchange.untouched
#print axioms Fresh.Effect.ScriptRows.Exchange.exact
#print axioms Fresh.Effect.ScriptRows.Exchange.activation
#print axioms Fresh.Effect.ScriptRows.Exchange.call
#print axioms Fresh.Effect.ScriptRows.Local.Scope.paths
#print axioms Fresh.Effect.ScriptRows.Local.Scope.universal
#print axioms Fresh.Effect.ScriptRows.Local.Scope.minimal
#print axioms Fresh.Effect.ScriptRows.Local.Scope.reply
#print axioms Fresh.Effect.ScriptRows.Local.Scope.simultaneous
#print axioms Fresh.Effect.ScriptRows.Local.erase
#print axioms Fresh.Effect.ScriptRows.Local.inference
#print axioms Fresh.ScriptList.Port.spread
#print axioms Fresh.Effect.ScriptRows.StateRows.Code.sound
#print axioms Fresh.Effect.ScriptRows.StateRows.Program.execution
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Expr.correct
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Expr.checked
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.valid
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.correspondence
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.execution
#print axioms Fresh.Effect.ScriptRows.StateRows.Report.shared_exact
#print axioms Fresh.Effect.ScriptRows.StateRows.Report.shared_least
#print axioms Fresh.Effect.ScriptRows.StateRows.Source.Decl.stored
#print axioms Fresh.Effect.ScriptRows.Shared.sharing
#print axioms Fresh.Effect.ScriptRows.Shared.linked
#print axioms Fresh.Effect.ScriptRows.Shared.rows
#print axioms Fresh.Effect.ScriptRows.Shared.principal
#print axioms Fresh.Effect.ScriptRows.Shared.Path.member
#print axioms Fresh.Effect.ScriptRows.Shared.Path.residual
#print axioms Fresh.Effect.ScriptRows.Shared.cooccurrence
#print axioms Fresh.Effect.ScriptRows.Shared.Branches.exact
#print axioms Fresh.Effect.ScriptRows.Shared.Branches.checked
#print axioms Fresh.Effect.ScriptRows.Shared.Branches.execution
#print axioms Fresh.Effect.ScriptRows.Shared.Branches.correspondence
#print axioms Fresh.Effect.ScriptRows.Application.order
#print axioms Fresh.Effect.ScriptRows.Application.selected
#print axioms Fresh.Effect.ScriptRows.Application.dispatch
#print axioms Fresh.Effect.ScriptRows.Application.strict_necessary
#print axioms Fresh.Effect.ScriptRows.Selected.Decl.valid
#print axioms Fresh.Effect.ScriptRows.Selected.Decl.compile
#print axioms Fresh.Effect.ScriptRows.Selected.Family.earlier
#print axioms Fresh.Effect.ScriptRows.Selected.Family.principal
#print axioms Fresh.Effect.ScriptRows.Selected.Family.execution
#print axioms Fresh.Effect.ScriptRows.Selected.Family.dispatch
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.execution
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.projected
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.necessary
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.retains
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.unchanged
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.mixed
#print axioms Fresh.Effect.ScriptRows.Selected.Choice.principal
#print axioms Fresh.Effect.ScriptRows.Display.Report.exact
#print axioms Fresh.Effect.ScriptRows.Display.Report.unionExact
#print axioms Fresh.Effect.ScriptRows.Display.Report.together
#print axioms Fresh.Effect.ScriptRows.Display.Report.projection
#print axioms Fresh.Effect.ScriptRows.Display.Report.principal
#print axioms Fresh.Effect.ScriptRows.Selected.identity
#print axioms Fresh.Effect.ScriptRows.Shared.Report.exact
#print axioms Fresh.Effect.ScriptRows.Arithmetic.Report.closed
#print axioms Fresh.Effect.ScriptRows.Arithmetic.Report.minimal
#print axioms Fresh.Effect.ScriptRows.Arithmetic.Report.projection
#print axioms Fresh.Effect.ScriptRows.Arithmetic.Report.principal
#print axioms Fresh.Effect.ScriptRows.Arithmetic.combine_checked
#print axioms Fresh.Effect.ScriptRows.Arithmetic.Two.execution
#print axioms Fresh.Effect.ScriptRows.Once.safe
#print axioms Fresh.Effect.ScriptRows.Once.bind
#print axioms Fresh.Effect.ScriptRows.Once.exact
#print axioms Fresh.Effect.ScriptRows.Once.execution
#print axioms Fresh.Effect.ScriptRows.Once.tree
#print axioms Fresh.Effect.ScriptRows.Once.handling
#print axioms Fresh.Effect.ScriptRows.Once.first
#print axioms Fresh.Effect.ScriptRows.Once.iteration
#print axioms Fresh.ScriptList.Columns.field
#print axioms Fresh.ScriptList.Columns.unpack
#print axioms Fresh.ScriptList.Columns.combine
#print axioms Fresh.ScriptList.Columns.lookup
#print axioms Fresh.ScriptList.Columns.all_paths
#print axioms Fresh.ScriptSuffix.exact
#print axioms Fresh.ScriptSuffix.loop
#print axioms Fresh.ScriptSuffix.residual
#print axioms Fresh.ScriptSuffix.cost
#print axioms Fresh.ScriptSuffix.Multiplicity.sound
#print axioms Fresh.ScriptSuffix.Multiplicity.justified
#print axioms Fresh.ScriptSuffix.Multiplicity.exact
#print axioms Fresh.ScriptSuffix.Multiplicity.shallow
#print axioms Fresh.ScriptSuffix.Multiplicity.execute
#print axioms Fresh.ScriptSuffix.Multiplicity.Client.safe
#print axioms Fresh.ScriptSuffix.Multiplicity.Client.exact
#print axioms Fresh.ScriptSuffix.Multiplicity.Client.published
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.iteration
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.guard
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.checked
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Block.verified
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Block.observed
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Block.accepted
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.LastReply.more
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.LastReply.origin
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.LastReply.projected
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.shallow
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Plan.bound
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.preserve
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.prefixBound
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.isolated
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.ordered
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.checked
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Source.typed
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Source.answers
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Source.accepted
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.shallow
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Body.bound
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.visit
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.checked
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Source.accepted
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Work.thenBound
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Table.correct
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Table.bound
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Search.arms
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Search.shallow
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Search.checked
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Program.valid
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.relay_preserves
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.accepted
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Syntax.dispatch
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Syntax.correct
#print axioms Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source.Syntax.accepted
#print axioms Fresh.ScriptOrder.site
#print axioms Fresh.ScriptOrder.prefix_path
#print axioms Fresh.ScriptOrder.suffix_path
#print axioms Fresh.ScriptOrder.row_spec
#print axioms Fresh.ScriptOrder.Run.path
#print axioms Fresh.ScriptOrder.bounds
#print axioms Fresh.ScriptOrder.sound
#print axioms Fresh.ScriptOrder.singleton
#print axioms Fresh.ScriptOrder.exact
#print axioms Fresh.ScriptOrder.least
#print axioms Fresh.ScriptOrder.visited
#print axioms Fresh.ScriptOrder.search_exact
#print axioms Fresh.ScriptOrder.per_op
#print axioms Fresh.ScriptOrder.compile
#print axioms Fresh.ScriptOrigin.head
#print axioms Fresh.ScriptOrigin.child
#print axioms Fresh.ScriptOrigin.region
#print axioms Fresh.ScriptOrigin.query
#print axioms Fresh.ScriptOrigin.exact
#print axioms Fresh.ScriptOrigin.depth
#print axioms Fresh.ScriptOrigin.compile
#print axioms Fresh.ScriptDependencies.member
#print axioms Fresh.ScriptDependencies.step
#print axioms Fresh.ScriptDependencies.closed
#print axioms Fresh.ScriptDependencies.unique
#print axioms Fresh.ScriptDependencies.before
#print axioms Fresh.ScriptDependencies.exact
#print axioms Fresh.ScriptDependencies.visited
#print axioms Fresh.ScriptDependencies.compile
#print axioms Fresh.ScriptReferences.scanned
#print axioms Fresh.ScriptReferences.defaults
#print axioms Fresh.ScriptReferences.Source.linked
#print axioms Fresh.ScriptReferences.Source.members
#print axioms Fresh.ScriptReferences.Source.scope_exact
#print axioms Fresh.ScriptReferences.Source.same_inference
#print axioms Fresh.ScriptReferences.Source.principal
#print axioms Fresh.ScriptReferences.Source.sound
#print axioms Fresh.ScriptReferences.Source.complete
#print axioms Fresh.ScriptSlice.exported
#print axioms Fresh.ScriptSlice.live
#print axioms Fresh.ScriptSlice.source
#print axioms Fresh.ScriptSlice.local_cut
#print axioms Fresh.ScriptSlice.stable
#print axioms Fresh.ScriptSlice.order
#print axioms Fresh.ScriptSlice.paths
#print axioms Fresh.ScriptSlice.exact
#print axioms Fresh.ScriptSlice.absent
#print axioms Fresh.ScriptSlice.reuse
#print axioms Fresh.ScriptSlice.once
#print axioms Fresh.ScriptSlice.cost
#print axioms Fresh.ScriptSlice.compile
#print axioms Fresh.ScriptReinstall.test
#print axioms Fresh.ScriptReinstall.forward
#print axioms Fresh.ScriptReinstall.summarize
#print axioms Fresh.ScriptReinstall.first
#print axioms Fresh.ScriptReinstall.last
#print axioms Fresh.ScriptReinstall.linear
#print axioms Fresh.ScriptReinstall.sequence
#print axioms Fresh.ScriptReinstall.width
#print axioms Fresh.ScriptReinstall.follows
#print axioms Fresh.ScriptTransfer.enabled
#print axioms Fresh.ScriptTransfer.reached
#print axioms Fresh.ScriptTransfer.restore
#print axioms Fresh.ScriptTransfer.count
#print axioms Fresh.ScriptTransfer.work
#print axioms Fresh.WordMachine.roundtrip
#print axioms Fresh.WordMachine.checked_exact
#print axioms Fresh.WordMachine.fast_exact
#print axioms Fresh.WordMachine.prepared
#print axioms Fresh.WordMachine.bounded
#print axioms Fresh.WordProgram.lowered
#print axioms Fresh.WordProgram.compact
#print axioms Fresh.WordProgram.lookup
#print axioms Fresh.WordProgram.work
#print axioms Fresh.WordProgram.charged
#print axioms Fresh.WordProgram.end_to_end
#print axioms Fresh.WordControl.steps
#print axioms Fresh.WordControl.value
#print axioms Fresh.WordControl.trace
#print axioms Fresh.WordControl.compiled
#print axioms Fresh.WordControl.end_to_end
#print axioms Fresh.FlowOrder.finished
#print axioms Fresh.FlowOrder.painted
#print axioms Fresh.FlowOrder.ordered
#print axioms Fresh.FlowComponents.sink
#print axioms Fresh.FlowComponents.extend
#print axioms Fresh.FlowComponents.ordered_pass
#print axioms Fresh.FlowComponents.partitioned
#print axioms Fresh.FlowComponents.equivalent
#print axioms Fresh.FlowComponents.tied
#print axioms Fresh.FlowComponents.falls
#print axioms Fresh.FlowBuckets.perm
#print axioms Fresh.FlowBuckets.ordered
#print axioms Fresh.FlowBits.planned
#print axioms Fresh.FlowBits.between
#print axioms Fresh.FlowBits.cyclic
#print axioms Fresh.FlowBits.seeded
#print axioms Fresh.FlowBits.frozen
#print axioms Fresh.FlowBits.closed
#print axioms Fresh.FlowBits.exact_bit
#print axioms Fresh.FlowBatch.partition
#print axioms Fresh.FlowBatch.scanned
#print axioms Fresh.FlowBatch.entry
#print axioms Fresh.FlowBatch.transfers
#print axioms Fresh.FlowBatch.selected
#print axioms Fresh.FlowBatch.split_ok
#print axioms Fresh.FlowBatch.pack_exact
#print axioms Fresh.FlowBatch.exact_copy
#print axioms Fresh.FlowBatch.reduced
#print axioms Fresh.FlowBatch.no_worse
#print axioms Fresh.FlowBatch.projected
#print axioms Fresh.FlowBatch.cost
#print axioms Fresh.FlowBatch.setup_bound
#print axioms Fresh.FlowBatch.total
#print axioms Fresh.FlowBatch.total_reduced
#print axioms Fresh.FlowShare.group_exact
#print axioms Fresh.FlowShare.minimal
#print axioms Fresh.FlowShare.sweep_exact
#print axioms Fresh.FlowShare.sweep_cost
#print axioms Fresh.FlowShare.pack_exact
#print axioms Fresh.FlowShare.short_cost
#print axioms Fresh.FlowShare.single_sweep
#print axioms Fresh.FlowShare.profiles
#print axioms Fresh.FlowShare.copy_cost
#print axioms Fresh.FlowShare.no_worse
#print axioms Fresh.FlowShare.projected
#print axioms Fresh.FlowShare.checked
#print axioms Fresh.FlowShare.charged_le
#print axioms Fresh.FlowShare.total_reduced
#print axioms Fresh.FlowShare.isolated
#print axioms Fresh.FlowProgram.same_group
#print axioms Fresh.FlowProgram.group_bound
#print axioms Fresh.FlowProgram.same_inference
#print axioms Fresh.FlowProgram.bounded
#print axioms Fresh.FlowProgram.reduced
#print axioms Fresh.FlowProgram.compiled
#print axioms Fresh.FlowProgram.initialized
#print axioms Fresh.FlowProgram.costs
#print axioms Fresh.FlowProgram.charged
#print axioms Fresh.FlowProgram.end_to_end
#print axioms Fresh.ScriptPermission.meet_allows
#print axioms Fresh.ScriptPermission.forward_same
#print axioms Fresh.ScriptPermission.through_allows
#print axioms Fresh.ScriptPermission.dispatch
#print axioms Fresh.ScriptPermission.later_argument
#print axioms Fresh.ScriptPermission.protected_remains
#print axioms Fresh.ScriptPermission.recursive
#print axioms Fresh.ScriptPermission.recursive_layers

#print axioms Fresh.Interval.UnionFlow.Returns.Cells.streaming
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.count
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.compiled_observe

#print axioms Fresh.Condition.Stack.preserved
#print axioms Fresh.Condition.Stack.equivalence
#print axioms Fresh.Condition.Stack.all_any
#print axioms Fresh.Condition.Delimiters.resume
#print axioms Fresh.Condition.Optional.taken
#print axioms Fresh.Condition.Optional.local_result
#print axioms Fresh.Condition.Optional.sound
#print axioms Fresh.Condition.Optional.principal
#print axioms Fresh.Condition.ArmGate.taken
#print axioms Fresh.Condition.ArmGate.sound
#print axioms Fresh.Condition.ArmGate.principal
#print axioms Fresh.Effect.ScriptRows.Guard.arm
#print axioms Fresh.Effect.ScriptRows.Guard.capture
#print axioms Fresh.Effect.ScriptRows.Guard.passes
#print axioms Fresh.Effect.ScriptRows.Guard.principal
#print axioms Fresh.Effect.ScriptRows.Guard.local_bound
#print axioms Fresh.Effect.ScriptRows.Guard.execute
#print axioms Fresh.Condition.Backup.snapshot
#print axioms Fresh.Interval.UnionFlow.ScriptJoin.typed
#print axioms Fresh.Interval.UnionFlow.ScriptJoin.demand
#print axioms Fresh.Interval.UnionFlow.ScriptJoin.live

private def readX (label : String) : Expr :=
  .get (.branch (.var 0) (.record "x" (.lit .int)) (.record label (.lit .str))) "x"

example : infer [.atom .bool] (readX "x") = some (.join (.atom .int) (.atom .str)) := by simp [infer, readX, accepts, guard, project]

example : ¬ ∃ t, Typing [.atom .bool] (readX "y") t :=
  (rejection _ _).mp (by simp [infer, readX, accepts, guard, project])

example : ¬ ∃ t, Typing [.atom .int] (readX "x") t :=
  (rejection _ _).mp (by simp [infer, readX, accepts, guard, failure])

example : ¬ ∃ t, Typing [] (readX "x") t :=
  (rejection _ _).mp (by simp [infer, readX, guard])

example : infer [.never] (.get (.var 0) "x") = some .never := rfl

#print axioms Fresh.infer
#print axioms Fresh.sound
#print axioms Fresh.complete
#print axioms Fresh.principal
#print axioms Fresh.rejection

private def identityApp : Raw := .app (.lam (.var 0)) (.lit .int)

example : search [.atom .str] [] identityApp = [] := by
  simp [search, choices, identityApp, infer, invoke, Input.test, Input.ty, accepts]

example : search [.atom .str, .atom .int] [] identityApp = [.atom .int] := by
  simp [search, choices, identityApp, infer, invoke, Input.test, Input.ty, accepts]

-- A callback accepting any input can be used where an int callback is expected.
example : infer [] (.app (.lam (.arr (.atom .int) (.atom .str))
    (.app (.var 0) (.lit .int))) (.lam .any (.lit .str))) = some (.atom .str) := by
  simp [infer, invoke, Input.test, Input.ty, accepts]

example : infer [] (.app (.lam (.arr .any (.atom .str)) (.lit .int))
    (.lam (.atom .int) (.lit .str))) = none := by
  simp [infer, invoke, Input.test, Input.ty, accepts]

private def selectFn (i : Input) : Expr :=
  .branch (.lit .bool) (.lam (.atom .int) (.var 0)) (.lam i (.lit .str))

example : infer [] (.app (selectFn .any) (.lit .int)) =
    some (.join (.atom .int) (.atom .str)) := by
  simp [selectFn, infer, guard, invoke, Input.test, Input.ty, accepts]

example : infer [] (.app (selectFn (.atom .str)) (.lit .int)) = none := by
  simp [selectFn, infer, guard, invoke, Input.test, Input.ty, accepts]

#print axioms Fresh.arrow_order
#print axioms Fresh.search
#print axioms Fresh.search_sound
#print axioms Fresh.search_exact
#print axioms Fresh.search_rejection
#print axioms Fresh.unbounded_exact
#print axioms Fresh.identity_no_least

-- One slot shared by the parameter and its result.
example : synth [] (.lam (.var 0)) = ⟨1, ⟨.arr 0 (.param 0), []⟩⟩ := rfl

-- The outer argument is captured under the inner binder.
example : synth [] (.lam (.lam (.app (.var 1) (.var 0)))) =
    ⟨2, ⟨.arr 0 (.arr 1 (.result (.param 0) (.param 1))),
      [.callable (.param 0) (.param 1)]⟩⟩ := rfl

example : (synth [] identityApp).instantiate [.atom .int] = some (.atom .int) := by
  simp [synth, identityApp, Raw.slots, Scheme.instantiate, generate, Output.run,
    Constraint.check, assign, Symbolic.eval, Input.test, Input.ty, accepts, invoke]

example : (synth [] identityApp).instantiate [.atom .str] = none := by
  simp [synth, identityApp, Raw.slots, Scheme.instantiate, generate, Output.run,
    Constraint.check, assign, Symbolic.eval, Input.test, Input.ty, accepts]

example : (synth [] identityApp).instantiate [] = none := rfl

-- Two independent parameter types even though the lambdas are siblings.
example : (synth [] (.branch (.lit .bool) (.lam (.var 0)) (.lam (.var 0)))).instantiate
    [.atom .int, .atom .str] =
    some (.join (.arr (.atom .int) (.atom .int)) (.arr (.atom .str) (.atom .str))) := by
  simp [synth, Raw.slots, Scheme.instantiate, generate, Output.run,
    Constraint.check, assign, Symbolic.eval, Input.ty, accepts]

-- No assignment lets the same parameter act as both a bool and a record.
private def clash : Raw := .lam (.branch (.var 0) (.get (.var 0) "x") (.lit .int))

example : ¬ ∃ t, Derives (fun _ => True) [] clash t := by
  rw [← synth_satisfiable]
  rintro ⟨xs, len, ok⟩
  simp [synth, clash, Raw.slots] at len
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp len
  cases i <;> simp [synth, clash, generate, Constraint.check, assign,
    Symbolic.eval, Input.ty, accepts] at ok

#print axioms Fresh.synth
#print axioms Fresh.Scheme.instantiate
#print axioms Fresh.synth_sound
#print axioms Fresh.synth_complete
#print axioms Fresh.synth_principal
#print axioms Fresh.synth_satisfiable

-- Regression for the old probe. Only the new solver runs past the shortcut.
private def nestedField : Raw := .lam (.get (.get (.var 0) "outer") "inner")
#guard Reference.probe [] nestedField == none
#guard probe [] nestedField == some true
#guard passes (synth [] nestedField) [.field "outer" (.field "inner" .any)]

#guard probe [] identityApp == some true
#guard probe [] clash == some false
#guard probe [] (.lam (.app (.var 0) (.var 0))) == some true
#guard probe [] (.lam (.lam (.app (.var 1) (.var 0)))) == some true
#guard probe [] (.lam (.get (.var 0) "name")) == some true
#guard probe [] (.lam (.var 1)) == some false
#guard probe [] (.app (.lit .int) (.lit .int)) == some false
#guard probe [.arr (.atom .str) .never] (.app (.var 0) (.lit .int)) == some false
#guard probe [.arr (.atom .str) .never] (.app (.var 0) (.lit .str)) == some true

#guard (inferRaw [] identityApp).isSome
#guard (inferRaw [] clash).isNone
#guard (inferRaw [] (.lam (.app (.var 0) (.var 0)))).isSome

#print axioms Fresh.Small.shrink_mem
#print axioms Fresh.Small.finite_witness
#print axioms Fresh.probe_correct
#print axioms Fresh.exhaustive_exact
#print axioms Fresh.inferRaw
#print axioms Fresh.solve_exact
#print axioms Fresh.raw_principal
#print axioms Fresh.raw_success
#print axioms Fresh.raw_rejection
#print axioms Fresh.solve_typable

-- Two forced constructors, then a successful pass.
#guard Refine.decideWith [] nestedField (some 2) == none
#guard Refine.decideWith [] nestedField (some 3) == some true
#guard solve [] nestedField
#guard !solve [] (.app nestedField (.record "outer" (.lit .int)))
#guard solve [] (.app nestedField (.record "outer" (.record "inner" (.lit .str))))

-- Both uses of x.outer refer to the same slot.
private def innerClash : Raw :=
  .lam (.branch (.get (.var 0) "outer") (.get (.get (.var 0) "outer") "inner") (.lit .int))
#guard Reference.probe [] innerClash == none
#guard probe [] innerClash == some false
#guard (inferRaw [] innerClash).isNone

-- Applying a function stored under a field must refine its result as well.
private def callback : Raw :=
  .lam (.get (.app (.get (.var 0) "f") (.lit .int)) "result")
#guard Reference.probe [] callback == none
#guard probe [] callback == some true
#guard solve [] (.app callback (.record "f" (.lam (.record "result" (.var 0)))))
#guard !solve [] (.app callback (.record "f" (.lam (.var 0))))

-- Rigid any in a supplied environment is distinct from an unknown slot.
#guard !solve [.top] (.get (.var 0) "x")
#guard solve [.never] (.get (.var 0) "x")
#guard solve [.arr (.arr (.atom .int) (.atom .bool)) .top]
  (.app (.var 0) (.lam (.lit .bool)))
#guard !solve [.arr (.arr (.atom .int) (.atom .bool)) .top]
  (.app (.var 0) (.lam (.var 0)))

private def path : Nat → Raw
  | 0 => .var 0
  | n+1 => .get (path n) "next"

#guard Refine.decideWith [] (.lam (path 32)) (some 32) == none
#guard Refine.decideWith [] (.lam (path 32)) (some 33) == some true
#guard (inferRaw [] (.lam (path 32))).isSome

-- A plain self-application has a finite solution. Applying that lambda
-- to itself forces an inconsistent cycle before any refinement.
private def selfApply : Raw := .lam (.app (.var 0) (.var 0))
private def omegaTerm : Raw := .app selfApply selfApply

#guard Refine.drive (Refine.prepare [] omegaTerm) (Refine.exponent [] omegaTerm)
  omegaTerm.slots (some 16) (Refine.initial omegaTerm) 0 == none
#guard Refine.decideWith [] omegaTerm (some 0) == some false
#guard (inferRaw [] omegaTerm).isNone
#guard Refine.decideWith [] selfApply (some 0) == none
#guard solve [] selfApply
#guard solve [] (.app selfApply (.lam (.var 0)))

theorem omega_detected : Cycle.conflict (synth [] omegaTerm).output.constraints = true := by
  decide +kernel

theorem omega_untypable : ¬ ∃ t, Derives (fun _ => True) [] omegaTerm t := by
  rw [← synth_satisfiable]
  intro h
  exact Bool.false_ne_true ((Cycle.no_conflict h).symm.trans omega_detected)

-- This cycle goes through another binder, without identical application operands.
private def applyToSelf : Raw := .lam (.app (.var 0) selfApply)
#guard Refine.decideWith [] (.app applyToSelf selfApply) (some 0) == some false
#guard Refine.decideWith [] (.app selfApply applyToSelf) (some 0) == some false
#guard solve [] applyToSelf
#guard solve [] (.app applyToSelf (.lam (.lit .int)))
#guard Refine.decideWith [] (.app selfApply
  (.branch (.lit .bool) selfApply (.lam (.lit .int)))) (some 0) == some false

-- A positive requirement on one binder must not leak to an independent binder.
#guard solve [] (.app (.lam (.lam (.app (.var 0) (.var 0)))) selfApply)
#guard Refine.decideWith [] (.app selfApply (.lam (.var 0))) (some 0) == none
#guard probe [] (.app selfApply (.branch (.lit .bool)
  (.lam (.lit .int)) (.lam (.lit .bool)))) == some true

#print axioms Fresh.Cycle.call_clause
#print axioms Fresh.Cycle.no_conflict
#print axioms Fresh.Cycle.conflict
#print axioms omega_detected
#print axioms omega_untypable
#print axioms Fresh.Refine.compare_correct
#print axioms Fresh.Refine.run_ok
#print axioms Fresh.Refine.prepare_ok
#print axioms Fresh.Refine.advance
#print axioms Fresh.Refine.initial_model
#print axioms Fresh.Refine.reached_iff
#print axioms Fresh.Refine.decideWith_ok
#print axioms Fresh.full_decision
#print axioms Fresh.solve_eq_reference
#print axioms Fresh.inferRaw_eq_reference

namespace DotTests
open Fresh.Qualified

private def scope (ids : List Nat) : Scope :=
  ⟨fun k => if k = "size" then ids else [], fun _ _ => .int⟩

private def site (x : Input) (ids : List Nat) : Call :=
  ⟨x, fun i t => if i = 7 ∧ t = x then ids else []⟩

private def box : Input := .field "size" (.atom .str)
private def runSize (ids : List Nat) (cs : List Call) :=
  inferLet (scope ids) (.bind .var .var) "size" cs

#guard (runSize [7, 8] []).isNone
#guard (runSize [7] []).isSome
#guard (runSize [7] [site box []]).isNone
#guard (runSize [7] [site box [10, 11]]).isNone
#guard (runSize [] [site (.atom .int) [10]]).isNone
#guard match runSize [7, 7] [site (.atom .str) [9], site box [10, 10], site box [11]] with
  | some [⟨.atom .int, some 9⟩, ⟨.atom .int, some 10⟩, ⟨.atom .int, some 11⟩] => true
  | _ => false
#guard match runSize [] [site box [10]] with
  | some [⟨.atom .str, none⟩] => true
  | _ => false
#guard match inferLet (scope [7, 8]) (.bind (.record "size" .var) .var) "size"
    [site (.atom .bool) [], site (.atom .str) []] with
  | some [⟨.atom .bool, none⟩, ⟨.atom .str, none⟩] => true
  | _ => false

#print axioms Fresh.Qualified.lower_exact
#print axioms Fresh.Qualified.unique_exact
#print axioms Fresh.Qualified.selection_exact
#print axioms Fresh.Qualified.instance_exact
#print axioms Fresh.Qualified.let_exact
end DotTests

namespace CompanionTests
open Fresh.Companion

private def boxWorld (roles : List Nat) : World where
  scope := ⟨fun _ => roles, fun _ _ => .bool⟩
  member owner k :=
    if owner = 20 then
      match k with
      | "get" => some ⟨.var 0, rfl⟩
      | "inner" => some ⟨.get (.var 0) "value", rfl⟩
      | "bad" => some ⟨.get (.lit .int) "value", rfl⟩
      | _ => none
    else none

private def callBox (x : Input) : Site :=
  ⟨x, fun o i _ => if o = some 21 ∧ i = 7 then [42] else []⟩

#guard match run (boxWorld [7, 8]) (.construct 20) "get"
    [callBox (.atom .int), callBox (.atom .str)] with
  | some [⟨.atom .int, none⟩, ⟨.atom .str, none⟩] => true
  | _ => false
#guard match run (boxWorld [7]) (.construct 20) "inner"
    [callBox (.field "value" (.atom .str))] with
  | some [⟨.atom .str, none⟩] => true
  | _ => false
#guard (run (boxWorld [7]) (.construct 20) "inner"
  [⟨.atom .int, fun _ _ _ => [42]⟩]).isNone
#guard (run (boxWorld [7]) (.construct 20) "bad" []).isNone
#guard match run (boxWorld [7]) (.construct 21) "get" [callBox (.atom .int)] with
  | some [⟨.atom .bool, some 42⟩] => true
  | _ => false
#guard (run (boxWorld []) (.construct 21) "get"
  [callBox (.field "get" (.atom .str))]).isNone
#guard (run (boxWorld [7, 8]) (.structural .var) "get" []).isNone

#print axioms Fresh.Companion.method_principal
#print axioms Fresh.Companion.priority
#print axioms Fresh.Companion.fallback_exact
#print axioms Fresh.Companion.apply_eq
#print axioms Fresh.Companion.let_principal

open Fresh.Flow

-- make(x) = C(x), relay(x) = make(x), y = relay(x)
private def relay (o : Owner) : Term 0 :=
  .define (.construct o .var)
    (.define (.call 0 .var) (.bind (.call 0 .var) .var))

-- pack(x) = {k: x}, make(x) = C(pack(x)), id(x) = x, y = id(make(x))
private def packed (k : String) (o : Owner) : Term 0 :=
  .define (.record k .var)
    (.define (.construct o (.call 0 .var))
      (.define .var (.bind (.call 1 .var) (.call 0 .var))))

#guard match dispatch (boxWorld [7, 8]) (relay 20) "get"
    [callBox (.atom .int), callBox (.atom .str)] with
  | some [⟨.atom .int, none⟩, ⟨.atom .str, none⟩] => true
  | _ => false
#guard match dispatch (boxWorld [7]) (packed "value" 20) "inner"
    [callBox (.atom .str), callBox (.atom .bool)] with
  | some [⟨.atom .str, none⟩, ⟨.atom .bool, none⟩] => true
  | _ => false
#guard (dispatch (boxWorld [7]) (packed "other" 20) "inner" []).isNone
#guard (dispatch (boxWorld [7]) (packed "value" 20) "inner" []).isSome
#guard match dispatch (boxWorld [7]) (packed "value" 21) "get"
    [⟨.atom .int, fun o i x =>
      if o = some 21 ∧ i = 7 ∧ x = .field "value" (.atom .int) then [52] else []⟩] with
  | some [⟨.atom .bool, some 52⟩] => true
  | _ => false
#guard (dispatch (boxWorld [7]) (.define .var (.call 0 .var)) "get"
    [callBox (.field "get" (.atom .int))]).isNone
#guard match dispatch (boxWorld [7, 8]) (.define (.record "get" .var) (.call 0 .var))
    "get" [callBox (.atom .int)] with
  | some [⟨.atom .int, none⟩] => true
  | _ => false

#print axioms Fresh.Companion.direct_principal
#print axioms Fresh.Flow.subst_exact
#print axioms Fresh.Flow.result_exact
#print axioms Fresh.Flow.nominal_iff
#print axioms Fresh.Flow.payload_exact
#print axioms Fresh.Flow.specialize_exact
#print axioms Fresh.Flow.dispatch_principal
#print axioms Fresh.Flow.dispatch_fallback
#print axioms Fresh.Flow.dispatch_unknown

open Fresh.Chain

private def methods (roles : List Nat) : Library where
  scope := (boxWorld roles).scope
  member o k :=
    match o, k with
    | 10, "foo" => some (.producer (packed "value" 20))
    | 10, "wrap" => some (.producer (.record "slot" (.construct 20 .var)))
    | 10, "id" => some (.producer .var)
    | 10, "next" => some (.producer (.construct 10 .var))
    | 20, "bar" => some (.structural ⟨.get (.var 0) "value", rfl⟩)
    | 20, "take" => some (.producer .var)
    | _, _ => none

-- The first method changes the nominal owner and the payload.
#guard match inferChain (methods [7, 8]) (relay 10) ["foo"] "bar"
    [callBox (.atom .int), callBox (.atom .str)] with
  | some [⟨.atom .int, none⟩, ⟨.atom .str, none⟩] => true
  | _ => false
#guard match inferChain (methods [7, 8]) (relay 10) ["wrap", "slot"] "take"
    [callBox (.atom .bool)] with
  | some [⟨.atom .bool, none⟩] => true
  | _ => false
#guard (inferChain (methods []) (relay 10) ["wrap", "wrong"] "take" []).isNone
#guard (inferChain (methods [7]) (relay 10) ["wrap", "slot"] "bar"
    [⟨.atom .int, fun _ _ _ => [42]⟩]).isNone
#guard (inferChain (methods [7]) (relay 10) ["id"] "bar"
    [callBox (.field "bar" (.atom .int))]).isNone
#guard match inferChain (methods [7]) (relay 10) ["id"] "bar"
    [⟨.field "bar" (.atom .int), fun o i _ => if o = none ∧ i = 7 then [31] else []⟩] with
  | some [⟨.atom .bool, some 31⟩] => true
  | _ => false
#guard match inferChain (methods [7]) (relay 10) ["foo"] "other"
    [⟨.atom .str, fun o i x =>
      if o = some 20 ∧ i = 7 ∧ x = .field "value" (.atom .str) then [32] else []⟩] with
  | some [⟨.atom .bool, some 32⟩] => true
  | _ => false
#guard match inferChain (methods []) (relay 10) (List.replicate 64 "next" ++ ["foo"])
    "bar" [callBox (.atom .str)] with
  | some [⟨.atom .str, none⟩] => true
  | _ => false

#print axioms Fresh.Chain.follow_exact
#print axioms Fresh.Chain.reaches_exact
#print axioms Fresh.Chain.chain_exact
#print axioms Fresh.Chain.chain_principal
#print axioms Fresh.Chain.chain_producer
#print axioms Fresh.Chain.chain_fallback
#print axioms Fresh.Chain.chain_unknown

open Fresh.Deferred

private def catalog : Catalog where
  lib := { methods [7, 8] with
    scope := ⟨fun k => match k with
      | "first" => [11]
      | "show" => [12]
      | "next" | "foo" | "bar" => [7, 8]
      | _ => [], fun _ _ => .str⟩ }
  returnsValue i k := i == 11 && k == "first"

private def exampleSite (x : Input) : CallSite where
  site := ⟨x, fun owner i t =>
    if owner.isSome then []
    else if i = 11 ∧ t = .atom .int then [51]
    else if i = 11 ∧ t = .atom .str then [52]
    else if i = 12 ∧ t = .atom .bool then [61]
    else if i = 12 ∧ t = .field "show" (.atom .int) then [62]
    else []⟩
  value _ _ j := if j = 51 then .atom .bool else .field "show" (.atom .int)

private def pairSites := [exampleSite (.atom .int), exampleSite (.atom .str)]

-- f(x) = g(x).next; g(x) = if ... then f(x) else A(x)
private def late : Group :=
  [(0, .select 1 "next"), (1, .branch (.call 0) (.value (relay 10)))]

private def useFoo : Query := ⟨0, ["foo"], "bar"⟩
private def useFirst : Query := ⟨0, ["first"], "show"⟩

#guard match inferRecursive catalog useFoo late pairSites with
  | some [.last ⟨.atom .int, none⟩, .last ⟨.atom .str, none⟩] => true
  | _ => false
#guard match inferRecursive catalog useFoo late.reverse pairSites with
  | some [.last ⟨.atom .int, none⟩, .last ⟨.atom .str, none⟩] => true
  | _ => false
#guard (inferRecursive catalog useFoo [(0, .select 1 "next"), (1, .call 0)] []).isNone
#guard (solveGroup catalog.lib (constraints
  [(0, .branch (.value (relay 10)) (.value (relay 20)))])).isNone
#guard match solveGroup catalog.lib (constraints [(0, .call 1), (1, .call 0)]) with
  | some s => (s 0).isNone && (s 1).isNone
  | none => false

-- g obtains the nominal bound from a branch; g(x).id returns the input variable.
private def delayedInput : Group :=
  [(0, .select 1 "id"), (1, .branch (.call 2) (.value (relay 10))), (2, .call 1)]

#guard match resolve catalog useFirst (constraints delayedInput) with
  | some (.qualified (.link 11 (.last (.role 12 .str)))) => true
  | _ => false
#guard match inferRecursive catalog useFirst delayedInput pairSites with
  | some [.link 51 (.atom .bool) (.last ⟨.atom .str, some 61⟩),
          .link 52 (.field "show" (.atom .int)) (.last ⟨.atom .str, some 62⟩)] => true
  | _ => false
#guard (inferRecursive catalog useFirst delayedInput []).isSome
#guard (inferRecursive catalog useFirst delayedInput [exampleSite (.atom .bool)]).isNone

-- Only the first candidate would allow the second step. That cannot resolve ambiguity.
private def overlapping : CallSite :=
  ⟨⟨.atom .int, fun _ i t =>
    if i = 11 then [51, 52] else if i = 12 ∧ t = .atom .bool then [61] else []⟩,
    (exampleSite (.atom .int)).value⟩
#guard (inferRecursive catalog useFirst delayedInput [overlapping]).isNone
#guard (inferRecursive catalog useFirst delayedInput
  [⟨⟨.atom .str, fun _ i _ => if i = 11 then [52] else []⟩, overlapping.value⟩]).isNone
#guard match inferRecursive catalog ⟨0, ["id", "first"], "show"⟩ late
    [exampleSite (.atom .int)] with
  | some [.link 51 (.atom .bool) (.last ⟨.atom .str, some 61⟩)] => true
  | _ => false

#print axioms Fresh.Deferred.least
#print axioms Fresh.Deferred.solve_exact
#print axioms Fresh.Deferred.solvable
#print axioms Fresh.Deferred.solve_order
#print axioms Fresh.Associated.binds_exact
#print axioms Fresh.Associated.instance_path
#print axioms Fresh.Deferred.freeze_exact
#print axioms Fresh.Deferred.resolve_exact
#print axioms Fresh.Deferred.group_order
#print axioms Fresh.Deferred.qualified_exact
#print axioms Fresh.Deferred.known_exact
#print axioms Fresh.Deferred.model_exact
#print axioms Fresh.Deferred.recursive_exact
#print axioms Fresh.Deferred.recursive_order
#print axioms Fresh.Deferred.recursive_qualified_exact

-- A.first uses First A (value = B); B.back returns A.
-- There are also two visible roles named back, which must not be consulted.
private def cycleCatalog : Catalog where
  lib := {
    scope := { catalog.lib.scope with
      roles := fun k => if k = "back" then [7, 8] else catalog.lib.scope.roles k }
    member := fun o k =>
      if o = 30 ∧ k = "back" then some (.producer (.construct 10 .var))
      else catalog.lib.member o k }
  returnsValue := catalog.returnsValue

private def feedback (ids : List Nat) : Feedback.Context where
  catalog := cycleCatalog
  visible i o := if i = 11 ∧ o = 10 then ids else []
  value _ _ j := if j = 71 then .construct 30 .var else .construct 40 .var

private def ring (root : Body) : Group :=
  [(1, .select 0 "first"), (2, .select 1 "back"), (0, root)]

private def anchored := ring (.branch (.call 2) (.value (relay 10)))
private def afterBack : Query := ⟨2, ["foo"], "bar"⟩

#guard match Feedback.resolve (feedback [71, 71]) afterBack anchored with
  | some (s, _) =>
    match Feedback.witness (feedback [71, 71]) s 0 "first",
          Feedback.witness (feedback [71, 71]) s 1 "back" with
    | some (.associated 11 71, .nominal 30 (.leaf ())),
      some (.direct, .nominal 10 (.leaf ())) => true
    | _, _ => false
  | _ => false
#guard match Feedback.infer (feedback [71]) afterBack anchored.reverse pairSites with
  | some [.last ⟨.atom .int, none⟩, .last ⟨.atom .str, none⟩] => true
  | _ => false
#guard (Feedback.resolve (feedback []) afterBack anchored).isNone
#guard (Feedback.resolve (feedback [71, 72]) afterBack anchored).isNone
#guard (Feedback.resolve (feedback [72]) afterBack anchored).isNone

-- A downstream consumer receives no support from the ring or an unrelated seed.
private def unsupportedRing : Group :=
  (3, .select 2 "foo") :: (4, .value (relay 10)) :: ring (.call 2)
#guard match Feedback.solve (feedback [71]) unsupportedRing with
  | some s => (s 0).isNone && (s 1).isNone && (s 2).isNone && (s 3).isNone && (s 4).isSome
  | _ => false
#guard (Feedback.resolve (feedback [71]) afterBack unsupportedRing).isNone

-- Constraining the output cannot pick a dictionary. A unique but incompatible
-- output conflicts even if the destination was populated first.
private def constrained : Group := (1, .value (relay 30)) :: anchored
#guard (Feedback.resolve (feedback [71]) afterBack constrained).isSome
#guard (Feedback.resolve (feedback [71, 72]) afterBack constrained).isNone
#guard (Feedback.solve (feedback [72]) constrained).isNone
#guard (Feedback.solve (feedback [72]) constrained.reverse).isNone

#print axioms Fresh.Deferred.stable_induction
#print axioms Fresh.Feedback.step_exact
#print axioms Fresh.Feedback.grounded_exact
#print axioms Fresh.Feedback.solve_iff
#print axioms Fresh.Feedback.no_self_support
#print axioms Fresh.Feedback.witness_exact
#print axioms Fresh.Feedback.resolve_exact
#print axioms Fresh.Feedback.resolve_order
-- 0: y(x) = A(x).unwrap
-- 2: A.unwrap(x) = if ... then x else y(x)
-- 3: a later user of B.run; the implementation of run calls y.
private def exported : Poly.Definition where
  registry := {
    methods := fun o k => match o, k with
      | 0, "unwrap" => [2]
      | 1, "run" => [5]
      | _, _ => []
    casts := fun _ _ => [] }
  catalog := catalog
  group := [(0, .select 1 "unwrap"), (1, .value (.construct 0 .var)),
    (2, .branch (.value .var) (.call 0)), (3, .select 4 "run"),
    (4, .value (.construct 1 .var)), (5, .call 0)]
  query := useFirst

private def early := (0,2) :: exported.start

#guard (exported.generalizeAt exported.start).isNone
#guard Fresh.Components.same early 0 2
#guard !(early.contains (3,5)) && exported.finalGraph.contains (3,5)
#guard match exported.generalizeAt early with
  | some (.link 11 (.last (.role 12 .str))) => true
  | _ => false
#guard match exported.inferAt early pairSites with
  | some [.link 51 (.atom .bool) (.last ⟨.atom .str, some 61⟩),
          .link 52 (.field "show" (.atom .int)) (.last ⟨.atom .str, some 62⟩)] => true
  | _ => false
#guard match exported.inferAt exported.finalGraph pairSites with
  | some [.link 51 (.atom .bool) (.last ⟨.atom .str, some 61⟩),
          .link 52 (.field "show" (.atom .int)) (.last ⟨.atom .str, some 62⟩)] => true
  | _ => false
#guard (exported.inferAt early []).isSome
#guard (exported.inferAt early [overlapping]).isNone
#guard (exported.inferAt early [exampleSite (.atom .bool)]).isNone
-- No field fallback after role selection, even if the returned type has show.
#guard (exported.inferAt early
  [⟨⟨.atom .str, fun _ i _ => if i = 11 then [52] else []⟩, overlapping.value⟩]).isNone
#guard (exported.inferAt exported.finalGraph
  [⟨⟨.atom .str, fun _ i _ => if i = 11 then [52] else []⟩, overlapping.value⟩]).isNone

-- No seed, a nominal constructor numbered 0, and a mixed union all differ
-- from a proof that the receiver is exactly the parameter.
private def changed (body : Body) : Poly.Definition :=
  { exported with group := [(0, body)] }
#guard ((changed (.call 0)).generalizeAt [(0,0)]).isNone
#guard ((changed (.value (.construct 0 .var))).generalizeAt []).isNone
#guard ((changed (.branch (.value .var) (.value (.construct 0 .var)))).generalizeAt []).isNone
#guard ((changed (.value .var)).generalizeAt []).isSome

#print axioms Fresh.Deferred.execute_qualified_exact
#print axioms Fresh.Poly.parameter_exact
#print axioms Fresh.Poly.substitution
#print axioms Fresh.Poly.Definition.concrete_let_exact
#print axioms Fresh.Poly.Definition.generalize_exact
#print axioms Fresh.Poly.Definition.uses_exact
#print axioms Fresh.Poly.Definition.stable_export
#print axioms Fresh.Poly.Definition.early_let_exact
#print axioms Fresh.Poly.Definition.separate_calls
end CompanionTests

namespace UnionTests
open Fresh.Union Fresh.Components Fresh.Deferred

private def env (castIDs : List Nat) : Registry where
  methods x k := match x, k with
    | 10, "foo" => [2]
    | 30, "bar" => [4]
    | _, _ => []
  casts x y := if x = 20 ∧ y = 10 then castIDs else []

private def both : Registry :=
  { env [90] with methods := fun x k =>
      if x = 20 ∧ k = "foo" then [5] else (env [90]).methods x k }

private def ctor (x : Nat) : Body := .value (.construct x .var)

-- main = receiver.foo, receiver = A | B, A.foo = C | helper, helper = main.
-- The last two references are the return path from the method to the user.
private def loop : Group :=
  [(0, .select 1 "foo"), (1, .branch (ctor 10) (ctor 20)),
   (2, .branch (ctor 30) (.call 3)), (3, .call 0)]

#guard !same (initial (constraints loop)) 0 2
#guard match analyze (env [90]) loop with
  | some r => same r.graph 0 2 && same r.graph 0 3 && !same r.graph 0 1 &&
      headsAt r.bounds 0 == [30] && (headsAt r.bounds 1).contains 10 &&
      (headsAt r.bounds 1).contains 20
  | _ => false
#guard (analyze (env [90,90]) loop.reverse).isSome
#guard (analyze (env []) loop).isNone
#guard (analyze (env [90,91]) loop).isNone
#guard (analyze both ((5, ctor 30) :: loop)).isNone
#guard match choose (env []) [10,10] "foo" with
  | .ok (10,2) => true
  | _ => false
#guard match choose (env []) [10,20] "foo" with
  | .error .invalidCast => true
  | _ => false
#guard match choose both [20,10] "foo" with
  | .error .ambiguousOwner => true
  | _ => false
#guard match choose (env [90]) [20] "foo" with
  | .error .missing => true
  | _ => false

-- The second dependency appears only after the first yields C.
-- Binding 4 joins the SCC only when both method edges are present.
private def cascade : Group :=
  [(0, .select 1 "foo"), (1, ctor 10), (2, .branch (ctor 30) (.call 3)),
   (3, .select 0 "bar"), (4, .call 0)]

#guard !same ((0,2)::initial (constraints cascade)) 0 4
#guard !same ((3,4)::initial (constraints cascade)) 0 4
#guard match analyze (env [90]) cascade with
  | some r => same r.graph 0 2 && same r.graph 0 3 && same r.graph 0 4 &&
      !same r.graph 0 1 && headsAt r.bounds 4 == [30]
  | _ => false

-- Late union growth invalidates the initially unique choice.
private def lateUnion : Group :=
  [(0, .select 1 "foo"), (1, .branch (ctor 10) (.call 0)),
   (2, ctor 20), (5, ctor 30)]

#guard match choose both (headsAt (roundFacts both (constraints lateUnion)
    (initial (constraints lateUnion))) 1) "foo" with
  | .ok (10,2) => true
  | _ => false
#guard (analyze both lateUnion).isNone
#guard (analyze both lateUnion.reverse).isNone
#guard match analyze (env [90]) lateUnion with
  | some r => same r.graph 0 1 && !same r.graph 0 2 && headsAt r.bounds 0 == [20]
  | _ => false

-- No return bound is required to discover the reference.
#guard match analyze (env [90]) [(0, .select 1 "foo"), (1, ctor 10), (2, .call 0)] with
  | some r => same r.graph 0 2 && (headsAt r.bounds 0).isEmpty
  | _ => false

-- Binding 3 is just a call. Its dependency 0 still has an unresolved dot.
-- Checking only the syntax in 3's original component would be premature.
#guard !same (initial (constraints loop)) 3 0
#guard !canClose (env [90]) (constraints loop) (initial (constraints loop)) 3
#guard canClose (env [90]) (constraints loop) (initial (constraints loop)) 1
#guard canClose (env [90]) (constraints loop) (regroup (env [90]) (constraints loop)) 3

-- The first installed edge does not settle the second dot.
#guard !canClose (env [90]) (constraints cascade) ((0,2)::initial (constraints cascade)) 0
#guard canClose (env [90]) (constraints cascade) (regroup (env [90]) (constraints cascade)) 0
#guard !canClose both (constraints lateUnion) (regroup both (constraints lateUnion)) 0

-- A later caller may add an incoming edge to an already settled method.
private def inbound : Group := [(0, .select 1 "foo"), (1, ctor 10), (2, ctor 30)]
#guard canClose (env [90]) (constraints inbound) (initial (constraints inbound)) 2
#guard !canClose (env [90]) (constraints inbound) (initial (constraints inbound)) 0
#guard match analyze (env [90]) inbound with
  | some r => r.graph.contains (0,2) && !same r.graph 0 2 &&
      canClose (env [90]) (constraints inbound) r.graph 2
  | _ => false
end UnionTests

#print axioms Fresh.Horn.closed
#print axioms Fresh.Horn.least
#print axioms Fresh.Components.reach_exact
#print axioms Fresh.Components.same_exact
#print axioms Fresh.Components.insert_path
#print axioms Fresh.Components.merge_exact
#print axioms Fresh.Components.closes_cycle
#print axioms Fresh.Components.block_exact
#print axioms Fresh.Components.split_exact
#print axioms Fresh.Union.convertible_exact
#print axioms Fresh.Union.choose_exact
#print axioms Fresh.Union.choose_invariant
#print axioms Fresh.Union.finite_heads
#print axioms Fresh.Union.summary_exact
#print axioms Fresh.Union.round_sound
#print axioms Fresh.Union.round_exact
#print axioms Fresh.Union.regroup_stable
#print axioms Fresh.Union.bounds_exact
#print axioms Fresh.Union.split_eq_batch
#print axioms Fresh.Union.graph_exact
#print axioms Fresh.Union.component_order
#print axioms Fresh.Union.choose_bounds
#print axioms Fresh.Union.analyze_exact
#print axioms Fresh.Union.accepted
#print axioms Fresh.Union.report_bounds
#print axioms Fresh.Union.report_edges
#print axioms Fresh.Union.method_cycle
#print axioms Fresh.Union.accepted_order
#print axioms Fresh.Union.final_bounds
#print axioms Fresh.Union.local_round_exact
#print axioms Fresh.Union.canClose_exact
#print axioms Fresh.Union.dependency_first
#print axioms Fresh.Union.bounds_fixed
#print axioms Fresh.Union.choice_fixed
#print axioms Fresh.Union.outgoing_fixed
#print axioms Fresh.Union.component_fixed
#print axioms Fresh.Union.initial_safe
#print axioms Fresh.Union.stays_ready
#print axioms Fresh.Union.final_ready

namespace ExtrudeTests
open Fresh.Extrude

-- Each pair counts fresh proxies, then inequalities including the definition.
private def sizes (b : Problem) (uses : Nat) :=
  [directSize b uses, sharedSize b uses (extrude b), sharedSize b uses (boundaryOnly b)]

private def chain (pos : Bool) : Problem :=
  ⟨(List.range 8).map fun i => (i,i+1), [⟨⟨8,pos⟩,0⟩]⟩

-- Sixteen distinct outer demands share a single positive local slot.
private def wide : Problem :=
  ⟨[], (List.range 16).map fun i => ⟨⟨0,true⟩,i⟩⟩

private def cycle : Problem := ⟨[(0,1),(1,0)], [⟨⟨0,true⟩,0⟩]⟩

#guard sizes (chain true) 7 == [⟨0,72⟩, ⟨9,145⟩, ⟨1,73⟩]
#guard sizes (chain false) 7 == [⟨0,72⟩, ⟨1,73⟩, ⟨1,73⟩]
#guard sizes wide 7 == [⟨0,128⟩, ⟨1,24⟩, ⟨1,24⟩]
#guard sizes wide 0 == [⟨0,16⟩, ⟨1,17⟩, ⟨1,17⟩]
#guard sizes cycle 7 == [⟨0,24⟩, ⟨2,35⟩, ⟨1,25⟩]
#guard sizes ⟨cycle.bounds, []⟩ 7 == [⟨0,16⟩, ⟨0,16⟩, ⟨0,16⟩]

-- The middle slot occurs with both signs. The first argument crosses two arrows.
private def nested : Shape :=
  .arr (.arr (.leaf 0 0) (.field "x" (.leaf 1 1))) (.leaf 1 2)

#guard nested.ports true == [⟨⟨0,true⟩,0⟩, ⟨⟨1,false⟩,1⟩, ⟨⟨1,true⟩,2⟩]
#guard (extrude ⟨cycle.bounds, nested.ports true⟩).keys.length == 4

end ExtrudeTests

#print axioms Fresh.Extrude.keys_exact
#print axioms Fresh.Extrude.copies_exact
#print axioms Fresh.Extrude.copies_scoped
#print axioms Fresh.Extrude.extrude_exact
#print axioms Fresh.Extrude.boundary_exact
#print axioms Fresh.Extrude.witness_least
#print axioms Fresh.Extrude.different_proxies
#print axioms Fresh.Extrude.Shape.ports_exact
#print axioms Fresh.Extrude.Shape.project_exact
#print axioms Fresh.Extrude.polarity_matters
#print axioms Fresh.Extrude.keys_unique
#print axioms Fresh.Extrude.fewest_keys
#print axioms Fresh.Extrude.boundary_size
#print axioms Fresh.Extrude.smaller_iff
#print axioms Fresh.Extrude.no_reuse

namespace CaptureTests
open Fresh.Capture

-- The captured type is under a field and the highest slot occurs only
-- in the function domain. Slot 3 must not be used for the new parameter.
private def sparse : List Symbolic := [.field "f" (.arr 3 (.param 0))]
private def useField : Raw := .lam (.app (.get (.var 1) "f") (.var 0))
private def fieldScheme := prepare sparse useField

#guard fieldScheme.start == 4 && fieldScheme.arity == 1
#guard match fieldScheme.shared, fieldScheme.perUse.constraints with
  | [.has "f" _], [.callable (.select "f" _) (.param 4)] => true
  | _, _ => false

-- The same symbolic package can be used under different outer solutions.
private def context (arg : Input) : Assignment := fun i => if i == 3 then arg else .atom .bool
#guard match fieldScheme.run (context .any) [.any] [[.atom .int], [.atom .str]] with
  | some [.arr .any (.atom .bool), .arr (.atom .int) (.atom .bool),
      .arr (.atom .str) (.atom .bool)] => true
  | _ => false
#guard (fieldScheme.run (context (.atom .int)) [.atom .int] [[.atom .int], [.atom .str]]).isNone
#guard (fieldScheme.run (context .any) [.any] [[]]).isNone
#guard (fieldScheme.run (context .any) [.any] []).isSome

-- Neither a failing shared constraint nor a failing local constraint may
-- be dropped merely because the binding has no uses.
#guard ((prepare [.param 0] (.lam (.get (.var 1) "x"))).run (context .any) [.any] []).isNone
#guard ((prepare [] (.lam (.get (.var 0) "x"))).run (context .any) [.any] []).isNone

private def relation (a b : Nat) : Inequality := ⟨.param a, .param b⟩
#guard match attach sparse useField [relation 0 3, relation 4 3, relation 0 4] with
  | some s => s.shared.length == 1 && s.perUse.length == 2
  | none => false
#guard (attach sparse useField [relation 1 4]).isNone
#guard (attach sparse useField [relation 4 5]).isNone

private def xInt : Assignment := fun _ => .atom .int
private def idInt : Input := .arr (.atom .int) (.atom .int)
#guard (callback.run xInt [idInt] [[idInt], [.arr .any (.atom .int)]]).isSome
#guard (callback.run xInt [idInt] [[.arr .any .any]]).isNone
#guard (callback.run xInt [idInt] [[.arr (.atom .str) (.atom .int)]]).isNone
end CaptureTests

#print axioms Fresh.generate_eq
#print axioms Fresh.Capture.origins
#print axioms Fresh.Capture.shared_slot
#print axioms Fresh.Capture.local_slot
#print axioms Fresh.Capture.concrete_fixed
#print axioms Fresh.Capture.split_exact
#print axioms Fresh.Capture.one_eq
#print axioms Fresh.Capture.run_eq
#print axioms Fresh.Capture.let_exact
#print axioms Fresh.Capture.constant
#print axioms Fresh.Capture.attach_exact
#print axioms Fresh.Capture.bounded_exact
#print axioms Fresh.Capture.argument_bound
#print axioms Fresh.Capture.callback_exact
#print axioms Fresh.Capture.cannot_freshen_capture

namespace CapturedMethodTests
open Fresh.CapturedMethod Fresh.Deferred
open CompanionTests

-- x is captured at slot 4. The inner lambda has a fresh argument y.
private def path (g : Group) (q : Query) (body : Raw := .var 1) : Definition :=
  ⟨catalog, g, q, 4, [], body⟩

private def given (x : Input) : Assignment := fun i => if i = 4 then x else .any
private def here (ids : List Nat) : Context where
  visible o r _ := if o.isNone && r == 12 then ids else []
  value _ _ _ := .any
private def call (x : Input) (ids : List Nat) : Use := ⟨(here ids).atInput x, []⟩

private def showQuery : Query := ⟨0, [], "show"⟩
private def readShow := path delayedInput showQuery
private def hasShow : Input := .field "show" (.atom .int)
private def arguments : List (List Input) := [[.atom .int], [.atom .str]]

-- Delayed .id returns the outer variable. Even if the actual x has
-- a show field, the frozen Show role must be satisfied by the outer site.
#guard match readShow.run (given hasShow) (here [70,70]) [.any] arguments with
  | some (.last ⟨.atom .str, some 70⟩, [.arr .any (.atom .str),
      .arr (.atom .int) (.atom .str), .arr (.atom .str) (.atom .str)]) => true
  | _ => false
#guard (readShow.run (given hasShow) (here []) [.any] arguments).isNone
#guard (readShow.run (given hasShow) (here [70,71]) [.any] []).isNone
#guard (readShow.run (given hasShow) (here []) [.any] []).isNone
#guard ((path [(0, .call 0)] showQuery).run (given hasShow) (here [70]) [.any] []).isNone

-- Here the field was known *before* closure. y is applied to the result
-- of the projection. Its domain must therefore accept the captured int.
private def before : Group :=
  [(0, .call 1), (1, .branch (.call 0) (.value (.record "show" .var)))]
private def applyField := path before showQuery (.app (.var 0) (.var 1))
private def consume : Input := .arr (.atom .int) (.atom .bool)
#guard match applyField.run (given (.atom .int)) (here [70]) [consume]
    [[.arr .any (.atom .str)]] with
  | some (.last ⟨.atom .int, none⟩,
      [.arr _ (.atom .bool), .arr _ (.atom .str)]) => true
  | _ => false
#guard (applyField.run (given (.atom .int)) (here [70]) [consume]
    [[.arr (.atom .str) (.atom .str)]]).isNone

-- Late nominal method edges and an associated-type chain respectively.
#guard match (path late.reverse useFoo).run (given (.atom .bool)) (here []) [.any] arguments with
  | some (.last ⟨.atom .bool, none⟩, [.arr _ (.atom .bool), .arr _ (.atom .bool),
      .arr _ (.atom .bool)]) => true
  | _ => false
private def outerTable : Context :=
  ⟨(exampleSite .any).site.visible, (exampleSite .any).value⟩
#guard match (path delayedInput useFirst).run (given (.atom .int)) outerTable [.any] arguments with
  | some (.link 51 (.atom .bool) (.last ⟨.atom .str, some 61⟩), [_,_,_]) => true
  | _ => false

-- λy. if flag then (root x).show else y.show
private def two := path delayedInput showQuery (.branch (.lit .bool) (.var 1) (.var 3))
private def localUses := [call hasShow [80], call hasShow [81], call (.atom .int) [82]]
#guard match two.runBoth (given hasShow) (here [70]) [.any] localUses with
  | some (.last ⟨_,some 70⟩, [_,.arr (.field "show" _) (.join (.atom .str) (.atom .str)),
      .arr (.field "show" _) _, .arr (.atom .int) _],
      [.last ⟨_,some 80⟩, .last ⟨_,some 81⟩, .last ⟨_,some 82⟩]) => true
  | _ => false
#guard (two.runBoth (given hasShow) (here []) [.any] localUses).isNone
#guard (two.runBoth (given hasShow) (here [70]) [.any] [call hasShow []]).isNone
#guard (two.runBoth (given hasShow) (here [70]) [.any] [call hasShow [80,81]]).isNone
#guard (two.runBoth (given hasShow) (here [70]) [.any] []).isSome

end CapturedMethodTests

#print axioms Fresh.Deferred.tail_bound
#print axioms Fresh.CapturedMethod.select_exact
#print axioms Fresh.CapturedMethod.select_order
#print axioms Fresh.CapturedMethod.discharge_exact
#print axioms Fresh.CapturedMethod.resolve_exact
#print axioms Fresh.CapturedMethod.role_fixed
#print axioms Fresh.CapturedMethod.field_first
#print axioms Fresh.CapturedMethod.producer_first
#print axioms Fresh.CapturedMethod.Definition.capture_fixed
#print axioms Fresh.CapturedMethod.Definition.run_order
#print axioms Fresh.CapturedMethod.Definition.replay
#print axioms Fresh.CapturedMethod.Definition.same_evidence
#print axioms Fresh.CapturedMethod.Definition.let_exact
#print axioms Fresh.CapturedMethod.Definition.local_exact
#print axioms Fresh.CapturedMethod.Definition.both_exact
#print axioms Fresh.CapturedMethod.fixed_binding

namespace RecBlockTests
open Fresh.RecBlock

example (Δ : List Symbolic) (ρ : Assignment) :
    let ms : List Member :=
      [⟨0,[1],.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩,
       ⟨1,[0],.app (.var 1) (.var 0)⟩]
    let ti := Ty.arr (.atom .int) (.atom .int)
    let ts := Ty.arr (.atom .str) (.atom .str)
    (compile Δ ms).Admits ρ [(0,ti),(1,ts)] ∧
      ¬ ∃ σ, Typed Δ ms ρ σ ∧ Below (σ 0).ty ti ∧ Below (σ 1).ty ts :=
  separate_instances Δ ρ 0 1 (.atom .int) (.atom .str) (by
    rw [← input_exact]
    simp [Input.test, Input.ty, accepts])

-- The selection in 0 closes 0 → 2 → 3 → 0. The later edge 6 → 4 only adds a caller.
private def ring : Program :=
  ⟨UnionTests.env [90], UnionTests.loop ++ [(6, .select 0 "bar"), (4, .call 0)],
    fun _ => .app (.var 1) (.var 0)⟩
private def early := (0,2) :: ring.start
private def outer : Assignment := fun _ => .any
private def returns (x r : Input) : Witness := ⟨fun _ => ⟨x,r⟩, [[],[],[]]⟩
private def uniform (x : Input) := returns x x
private def uses := [(0,uniform (.atom .int)), (2,uniform (.atom .str))]

#guard (ring.prepareAt ring.start 0 []).isNone
#guard (ring.prepareAt ring.start 3 []).isNone
#guard ring.ids early 0 == [0,2,3] && (ring.members early 0).map Member.peers == [[2],[3],[0]]
#guard !early.contains (6,4) && ring.finalGraph.contains (6,4)
#guard match ring.inferAt early 0 [] outer (uniform .any) uses with
  | some [.arr (.atom .int) (.atom .int), .arr (.atom .str) (.atom .str)] => true
  | _ => false
#guard match (ring.generalize 3 []).bind (fun s => s.run outer (uniform .any) uses) with
  | some [.arr (.atom .int) (.atom .int), .arr (.atom .str) (.atom .str)] => true
  | _ => false
#guard (ring.inferAt early 0 [] outer (uniform .any) [(1,uniform .any)]).isNone
#guard (ring.generalize 7 []).isNone
#guard ({ ring with registry := UnionTests.both }.generalize 0 []).isNone

-- A member cannot pick a different input when called through the method edge.
private def mismatch : Witness :=
  ⟨fun i => ⟨if i = 2 then .atom .str else .atom .int, .any⟩, [[],[],[]]⟩
#guard (ring.inferAt early 0 [] outer (uniform .any) [(0,mismatch)]).isNone
private def bad : Program := { ring with
  body := fun i => if i = 3 then .get (.lit .int) "absent" else ring.body i }
#guard (bad.inferAt early 0 [] outer (uniform .any) []).isNone
#guard (ring.inferAt early 0 [] outer (uniform .any) []).isSome

-- A nested lambda has its own local slot after the recursive references.
private def nested : Program :=
  { ring with body := fun i =>
      if i = 3 then .app (.lam (.app (.var 2) (.var 0))) (.var 0) else ring.body i }
#guard (nested.inferAt early 0 [] outer (uniform .any) []).isNone
#guard (nested.inferAt early 0 [] outer { uniform .any with nested := [[],[],[.any]] } []).isSome

open CompanionTests CapturedMethodTests
-- Body 2 joins a recursive result with the outer x.show, at index 2.
private def captured : Program :=
  { ring with body := fun i =>
      if i = 2 then .branch (.lit .bool) (ring.body i) (.var 2) else ring.body i }
private def enclosing : Enclosing := ⟨catalog, delayedInput, showQuery, 4, []⟩
private def shows (x : Input) := returns x (.atom .str)
#guard match captured.runWith 0 enclosing (given hasShow) (here [70]) (shows .any)
    [(0,shows (.atom .int)),(2,shows (.atom .str))] with
  | some (.last ⟨.atom .str,some 70⟩,
      [.arr (.atom .int) (.atom .str), .arr (.atom .str) (.atom .str)]) => true
  | _ => false
#guard (captured.runWith 0 enclosing (given hasShow) (here [70]) (shows .any)
    [(0,uniform (.atom .int))]).isNone
#guard (captured.runWith 0 enclosing (given hasShow) (here []) (shows .any) []).isNone

-- The enclosing dictionary cannot discharge a pending edge inside the ring.
-- A pending selection in an outside caller need not delay this component.
#guard (captured.runWithAt ring.start 3 enclosing (given hasShow) (here [70]) (shows .any) []).isNone
#guard (captured.runWithAt early 3 enclosing (given hasShow) (here []) (shows .any) []).isNone
#guard match captured.runWithAt early 3 enclosing (given hasShow) (here [70]) (shows .any)
    [(0,shows (.atom .int)),(2,shows (.atom .str))] with
  | some (.last ⟨.atom .str,some 70⟩,
      [.arr (.atom .int) (.atom .str), .arr (.atom .str) (.atom .str)]) => true
  | _ => false

end RecBlockTests

#print axioms Fresh.RecBlock.captured_fixed
#print axioms Fresh.RecBlock.arg_slot
#print axioms Fresh.RecBlock.signature_exact
#print axioms Fresh.RecBlock.environment_exact
#print axioms Fresh.RecBlock.block_exact
#print axioms Fresh.RecBlock.instance_exact
#print axioms Fresh.RecBlock.let_exact
#print axioms Fresh.RecBlock.forward_call
#print axioms Fresh.RecBlock.return_or_forward
#print axioms Fresh.RecBlock.separate_instances
#print axioms Fresh.RecBlock.Program.ids_exact
#print axioms Fresh.RecBlock.Program.members_exact
#print axioms Fresh.RecBlock.Program.prepare_exact
#print axioms Fresh.RecBlock.Program.same_block
#print axioms Fresh.RecBlock.Program.members_fixed
#print axioms Fresh.RecBlock.Program.stable
#print axioms Fresh.RecBlock.Program.early_exact
#print axioms Fresh.RecBlock.Program.early_checked_exact
#print axioms Fresh.RecBlock.Program.peers_exact
#print axioms Fresh.RecBlock.Program.generalize_exact
#print axioms Fresh.RecBlock.Program.checked_exact
#print axioms Fresh.RecBlock.Program.agrees_with_batch
#print axioms Fresh.RecBlock.Enclosing.fixed
#print axioms Fresh.RecBlock.Program.captured_exact
#print axioms Fresh.RecBlock.Program.captured_early_exact

namespace BlockSolverTests
open Fresh.RecBlock RecBlockTests

private def identityPair : List Member :=
  [⟨0,[1],.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩,
   ⟨1,[0],.app (.var 1) (.var 0)⟩]
private def intId : Input := .arr (.atom .int) (.atom .int)
private def strId : Input := .arr (.atom .str) (.atom .str)
private def mixed : List Request := [(0,intId),(1,strId),(0,strId)]

-- One monomorphic assumption cannot meet both requests. External
-- instantiations can do so, including two uses of the same binding.
#guard (Problem.solve ⟨[],identityPair,outer,mixed⟩).isNone
#guard match realize [] identityPair outer mixed with
  | some [.arr (.atom .int) (.atom .int), .arr (.atom .str) (.atom .str),
      .arr (.atom .str) (.atom .str)] => true
  | _ => false
#guard (realize [] identityPair outer [(0,.arr (.atom .int) (.atom .str))]).isNone
#guard (realize [] identityPair outer [(4,intId)]).isNone
#guard (realize [] [] outer []).isSome
#guard (realize [] [] outer [(0,.any)]).isNone

-- A field obligation travels backwards across a recursive call. The
-- result is used as a condition, so it must be bool all the way round.
private def through : List Member :=
  [⟨19,[700000],.branch (.app (.var 1) (.var 0)) (.lit .bool) (.lit .bool)⟩,
   ⟨700000,[19],.branch (.lit .bool) (.get (.var 0) "enabled") (.app (.var 1) (.var 0))⟩]
private def fields : Problem := ⟨[],through,outer,[]⟩
#guard fields.slots == 4
#guard match fields.search (some 1) with
  | .pending => true
  | _ => false
#guard match fields.solve with
  | some w => match (w.types 19).arg, (w.types 700000).arg, (w.types 700000).out with
    | .field "enabled" (.atom .bool), .field "enabled" (.atom .bool), .atom .bool =>
        (RecBlock.compile [] through).check outer w
    | _,_,_ => false
  | _ => false
#guard (realize [] through.reverse outer [(19,.arr (.field "enabled" (.atom .bool)) (.atom .bool))]).isSome
#guard (realize [] through outer [(19,.arr (.field "enabled" (.atom .int)) .any)]).isNone

-- The given outer assignment is fixed, including any. Local lambda
-- inputs must use different slots in separate bodies.
private def localPair : List Member :=
  [⟨2,[],.lam (.get (.var 0) "a")⟩,⟨3,[],.lam (.get (.var 0) "b")⟩]
#guard match solveBlock [] localPair outer with
  | some ⟨_,[[.field "a" _],[.field "b" _]]⟩ => true
  | _ => false
#guard (solveBlock [.param 0] [⟨5,[],.get (.var 1) "x"⟩] outer).isNone
#guard (solveBlock [.param 0] [⟨5,[],.get (.var 1) "x"⟩] (fun _ => .field "x" .any)).isSome
#guard (solveBlock [] [⟨7,[],.var 1⟩] outer).isNone

-- The previously explicit witnesses for the late method SCC and its
-- captured dictionary are now inferred.
#guard (ring.inferSccAt ring.start 3 [] outer).isNone
#guard (ring.inferSccAt early 3 [] outer).isSome
#guard (ring.inferScc 0 [] outer).isSome
#guard (bad.inferScc 0 [] outer).isNone
#guard (bad.answerAt early 0 [] outer []).isNone
#guard ({ ring with registry := UnionTests.both }.inferScc 0 [] outer).isNone
#guard match ring.answer 3 [] outer [(0,intId),(2,strId)] with
  | some [.arr _ (.atom .int), .arr _ (.atom .str)] => true
  | _ => false
#guard (nested.answerAt early 0 [] outer [(0,intId),(3,strId)]).isSome
open CapturedMethodTests
private def showsBoth : List Request :=
  [(0,.arr (.atom .int) (.atom .str)),(2,strId)]
#guard (captured.answerWithAt ring.start 3 enclosing (given hasShow) (here [70]) showsBoth).isNone
#guard match captured.answerWithAt early 3 enclosing (given hasShow) (here [70]) showsBoth with
  | some (.last ⟨.atom .str,some 70⟩,[.arr _ (.atom .str),.arr _ (.atom .str)]) => true
  | _ => false
#guard (captured.answerWith 3 enclosing (given hasShow) (here [70]) showsBoth).isSome
#guard (captured.answerWith 3 enclosing (given hasShow) (here [70]) [(0,intId)]).isNone
#guard (captured.answerWith 0 enclosing (given hasShow) (here []) []).isNone

-- f(x) = h(x).tail, h(y) = f(y). The mutual recursion would need
-- a result strictly deeper than itself. No refinement pass is needed.
private def growing : List Member :=
  [⟨0,[1],.get (.app (.var 1) (.var 0)) "tail"⟩,⟨1,[0],.app (.var 1) (.var 0)⟩]
private def shrinking : List Member :=
  [⟨7,[7],.app (.var 1) (.get (.var 0) "tail")⟩]
#guard match Problem.search ⟨[],growing,outer,[]⟩ (some 0) with
  | .rejected => true
  | _ => false
#guard BlockCycle.conflict shrinking
#guard (solveBlock [] growing outer).isNone
#guard (solveBlock [] shrinking outer).isNone
#guard !BlockCycle.conflict identityPair
#guard !BlockCycle.conflict through
-- A local self-application still receives the parity check before refinement.
#guard match Problem.search ⟨[],[⟨700000,[],omegaTerm⟩],outer,[]⟩ (some 0) with
  | .rejected => true
  | _ => false
-- A projection with no return path is compatible with finite inputs.
#guard (solveBlock [] [⟨0,[1],.get (.app (.var 1) (.var 0)) "tail"⟩,
  ⟨1,[],.record "tail" (.lit .bool)⟩] outer).isSome

end BlockSolverTests

#print axioms Fresh.decorated_mem
#print axioms Fresh.RecBlock.check_cons
#print axioms Fresh.RecBlock.Program.resolved_exact
#print axioms Fresh.Refine.Tests.andThen
#print axioms Fresh.Refine.Checks.tests
#print axioms Fresh.Refine.findModel_ok
#print axioms Fresh.RecBlock.Problem.accepted
#print axioms Fresh.RecBlock.Problem.types_pack
#print axioms Fresh.RecBlock.Problem.types_independent
#print axioms Fresh.RecBlock.Problem.drop_pack
#print axioms Fresh.RecBlock.Problem.test_ok
#print axioms Fresh.RecBlock.Problem.small_model
#print axioms Fresh.RecBlock.BlockCycle.no_conflict
#print axioms Fresh.Cycle.no_conflict_of_checks
#print axioms Fresh.RecBlock.BlockCycle.no_local_conflict
#print axioms Fresh.RecBlock.Problem.search_ok
#print axioms Fresh.RecBlock.Problem.solve_sound
#print axioms Fresh.RecBlock.Problem.solve_exact
#print axioms Fresh.RecBlock.Problem.rejection
#print axioms Fresh.RecBlock.solve_checked
#print axioms Fresh.RecBlock.solve_block_exact
#print axioms Fresh.RecBlock.infer_block_exact
#print axioms Fresh.RecBlock.principal
#print axioms Fresh.RecBlock.use_checked
#print axioms Fresh.RecBlock.solve_use_exact
#print axioms Fresh.RecBlock.replay
#print axioms Fresh.RecBlock.realize_exact
#print axioms Fresh.RecBlock.Program.infer_scc_exact
#print axioms Fresh.RecBlock.Program.scc_principal
#print axioms Fresh.RecBlock.Program.scc_rejection
#print axioms Fresh.RecBlock.Program.answer_exact
#print axioms Fresh.RecBlock.Program.answer_checked
#print axioms Fresh.RecBlock.Program.ready_at_exact
#print axioms Fresh.RecBlock.Program.early_principal
#print axioms Fresh.RecBlock.Program.answer_at_exact
#print axioms Fresh.RecBlock.Program.solved_stable
#print axioms Fresh.RecBlock.Program.answer_with_exact
#print axioms Fresh.RecBlock.Program.answer_with_at_exact

namespace BodySourceTests
open Fresh.BodySource Fresh.Deferred Fresh.RecBlock
open UnionTests BlockSolverTests RecBlockTests

-- No Raw body and no imported signature. The receiver is itself recursive.
-- The method edge brings declaration 2 into the component of 0 and 1.
private def closedGroup : Group :=
  [(0,.select 1 "foo"), (1,.branch (ctor 10) (.call 0)), (2,.branch (ctor 10) (.call 0))]
private def closedBlock : Block := ⟨env [],closedGroup,[]⟩
private def closedUses : List Request := [(0,intId),(2,strId),(0,strId)]
private def wrong : Request := (0,.arr (.atom .int) (.atom .str))

#guard closedBlock.start.contains (0,1) && !closedBlock.start.contains (0,2)
#guard (closedBlock.resolveAt closedBlock.start 0).isNone
#guard (closedBlock.inferSccAt closedBlock.start 1 outer).isNone
#guard match closedBlock.resolve 1 with
  | some [⟨0,[1,2],.app (.var 2) (.app (.var 1) (.var 0))⟩,
      ⟨1,[0],.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩,
      ⟨2,[0],.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩] => true
  | _ => false
#guard (closedBlock.inferScc 2 outer).isSome
#guard match closedBlock.answer 0 outer closedUses with
  | some [.arr (.atom .int) (.atom .int), .arr (.atom .str) (.atom .str),
      .arr (.atom .str) (.atom .str)] => true
  | _ => false
#guard (closedBlock.answer 0 outer [wrong]).isNone
#guard (closedBlock.answer 0 outer [(9,intId)]).isNone
#guard (closedBlock.inferScc 9 outer).isNone

-- Permuting declarations changes positions, preserving the source IDs.
private def flipped : Block := { closedBlock with group := closedGroup.reverse }
#guard match flipped.resolve 0 with
  | some [_,_,⟨0,[2,1],.app (.var 1) (.app (.var 2) (.var 0))⟩] => true
  | _ => false
#guard (flipped.answer 1 outer closedUses).isSome
#guard (flipped.answer 1 outer [wrong]).isNone
#guard ({ closedBlock with imports := [(2,.ground (.atom .bool))] }.answer 0 outer closedUses).isSome

-- An imported receiver has its already instantiated signature. The
-- concrete value of captured slot 4 is shared by every use in this SCC.
private def linked : Block :=
  ⟨env [90],loop ++ [(6,.select 0 "bar"),(4,.call 0)],[(1,.arr 4 (.param 4))]⟩
private def installed := (0,2) :: linked.start
private def fixedInt := CapturedMethodTests.given (.atom .int)
private def fixedStr := CapturedMethodTests.given (.atom .str)
#guard !installed.contains (6,4) && linked.finalGraph.contains (6,4)
#guard (linked.inferSccAt linked.start 3 fixedInt).isNone
#guard match linked.resolveAt installed 0 with
  | some [⟨0,[2],.app (.var 1) (.app (.var 2) (.var 0))⟩,⟨2,[3],_⟩,⟨3,[0],_⟩] => true
  | _ => false
#guard (linked.answerAt installed 3 fixedInt [(0,intId)]).isSome
#guard (linked.answer 0 fixedInt [(0,intId)]).isSome
#guard (linked.answer 0 fixedInt [(0,strId)]).isNone
#guard (linked.answer 0 fixedStr [(0,strId)]).isSome
#guard (linked.answer 0 fixedStr [(0,strId),(0,intId)]).isNone
#guard ({ linked with imports := [] }.inferScc 0 fixedInt).isNone
#guard ({ linked with registry := env [] }.inferScc 0 fixedInt).isNone
#guard ({ linked with registry := env [90,91] }.inferScc 0 fixedInt).isNone
#guard ({ linked with registry := both }.inferScc 0 fixedInt).isNone

-- Calling foo(x) would succeed in both cases. The actual method takes
-- the result of receiver(x). An upper bound of any for that result
-- does not meet the method's int input requirement.
private def outside (out : Ty) : Block :=
  ⟨env [],[(0,.select 1 "foo"),(1,ctor 10),(2,ctor 10)],
    [(1,.ground (.arr (.atom .int) out)),(2,.ground intId.ty)]⟩
#guard ((outside (.atom .int)).answer 0 outer [(0,intId)]).isSome
#guard ((outside .top).resolve 0).isSome
#guard ((outside .top).inferScc 0 outer).isNone
#guard ((outside .top).answer 0 outer []).isNone

-- A repeated call site shares its peer slot. The return of the value
-- term must really be a nominal constructor over its parameter.
private def repeated : Block := ⟨env [],
  [(0,.branch (.select 1 "foo") (.select 1 "foo")),(1,ctor 10),(2,.call 0)],
  [(1,.ground intId.ty)]⟩
#guard match repeated.resolve 0 with
  | some [⟨0,[2],.branch _ (.app (.var 1) _) (.app (.var 1) _)⟩,_] => true
  | _ => false
#guard (repeated.answer 2 outer [(0,intId)]).isSome
#guard (Block.inferScc ⟨env [],[(0,.value (.bind .var (.construct 10 .var)))],[]⟩ 0 outer).isSome
#guard (Block.inferScc ⟨env [],[(0,.value (.construct 10 (.record "k" .var)))],[]⟩ 0 outer).isNone
#guard (Block.inferScc ⟨env [],[(0,.select 1 "foo"),(1,.call 1)],[]⟩ 0 outer).isNone

end BodySourceTests

#print axioms Fresh.BodySource.constructor_exact
#print axioms Fresh.BodySource.site_exact
#print axioms Fresh.BodySource.head_exact
#print axioms Fresh.BodySource.pick_exact
#print axioms Fresh.BodySource.valid_exact
#print axioms Fresh.BodySource.heads_exact
#print axioms Fresh.BodySource.settled_body
#print axioms Fresh.BodySource.dependencies
#print axioms Fresh.BodySource.registered
#print axioms Fresh.BodySource.edges_at
#print axioms Fresh.BodySource.paths_at
#print axioms Fresh.BodySource.same_at
#print axioms Fresh.BodySource.lower_exact
#print axioms Fresh.BodySource.lower_fixed
#print axioms Fresh.BodySource.Block.Stage.part
#print axioms Fresh.BodySource.Block.Stage.ids_exact
#print axioms Fresh.BodySource.Block.Stage.peers_exact
#print axioms Fresh.BodySource.Block.Stage.build_exact
#print axioms Fresh.BodySource.Block.Corresponds.admits
#print axioms Fresh.BodySource.Block.Stage.build_fixed
#print axioms Fresh.BodySource.Block.declared_exact
#print axioms Fresh.BodySource.Block.resolve_exact
#print axioms Fresh.BodySource.Block.generated
#print axioms Fresh.BodySource.Block.generated_at
#print axioms Fresh.BodySource.Block.infer_exact
#print axioms Fresh.BodySource.Block.principal
#print axioms Fresh.BodySource.Block.rejection
#print axioms Fresh.BodySource.Block.answer_exact
#print axioms Fresh.BodySource.Block.answer_sound
#print axioms Fresh.BodySource.Block.principal_at
#print axioms Fresh.BodySource.Block.answer_at_exact
#print axioms Fresh.BodySource.Block.stable
#print axioms Fresh.BodySource.Block.agrees_with_batch

namespace LinkedTests
open Fresh.BodySource Fresh.Components Fresh.Deferred Fresh.Union
open Fresh.RecBlock (Request)
open UnionTests BlockSolverTests BodySourceTests

-- The earlier single-SCC example needed an external type for 1. Its
-- definition now suffices, even for incompatible uses of the same ID.
private def chain : Program := ⟨env [90],linked.group⟩
private def uses : List Request := [(6,intId),(0,strId),(1,intId),(6,strId),(4,intId)]

#guard match chain.resolve with
  | some r =>
    same r.graph 0 2 && same r.graph 0 3 &&
    Program.targets r 0 == [1] && Program.targets r 4 == [0] &&
    (Program.targets r 6).contains 0 && (Program.targets r 6).contains 4 &&
    (Program.targets r 6).length == 2 &&
    chain.rank r.graph 1 < chain.rank r.graph 0 && chain.rank r.graph 0 < chain.rank r.graph 4 &&
    chain.rank r.graph 4 < chain.rank r.graph 6
  | none => false
#guard match chain.infer with
  | some e => e.entries.lookup 0 == some .relay && e.entries.lookup 6 == some .relay &&
    (e.answer uses).isSome && (e.answer [wrong]).isNone && (e.answer [(99,.any)]).isNone
  | none => false
#guard match chain.answer uses with
  | some [⟨.atom .int,.atom .int⟩,⟨.atom .str,.atom .str⟩,⟨.atom .int,.atom .int⟩,
          ⟨.atom .str,.atom .str⟩,⟨.atom .int,.atom .int⟩] => true
  | _ => false
#guard (chain.viaBlock (0,strId)).isSome
#guard (chain.viaBlock (6,intId)).isSome
#guard (chain.viaBlock wrong).isNone
#guard (chain.answer [(6,.atom .int)]).isNone
#guard (chain.answer [(0,.field "f" .any)]).isNone
#guard (chain.answer [(1,.any),(0,.arr (.field "v" intId) (.field "v" .any))]).isSome
#guard ({ chain with group := chain.group.reverse }.answer uses).isSome
#guard (Program.answer ⟨env [],closedGroup⟩ closedUses).isSome
#guard (Program.answer ⟨env [],closedGroup⟩ [wrong]).isNone

-- A mixed component. The receiver has a constructor arm. Its method
-- body just recurs, so no finite nominal result reaches function 0.
private def mixedScc : Program :=
  ⟨env [],[(0,.select 1 "foo"),(1,.branch (ctor 10) (.call 0)),(2,.call 2)]⟩
#guard match mixedScc.resolve with
  | some r => same r.graph 0 1 && Program.targets r 0 == [2] &&
    Program.form r 0 == .openResult && Program.form r 1 == .relay
  | none => false
#guard match mixedScc.answer [wrong,(1,strId),(2,intId)] with
  | some [⟨.any,.atom .str⟩,⟨.atom .str,.atom .str⟩,⟨.any,.atom .int⟩] => true
  | _ => false
#guard (mixedScc.viaBlock wrong).isSome
#guard (mixedScc.answer [(1,wrong.2)]).isNone
#guard (mixedScc.viaBlock (1,wrong.2)).isNone

-- Two uses of one receiver plus an independently generalized method.
private def twice : Program :=
  ⟨env [],[(0,.branch (.select 1 "foo") (.select 1 "foo")),(1,ctor 10),(2,ctor 30)]⟩
#guard match twice.resolve with
  | some r => (Program.targets r 0).length == 2 && (twice.link r 0 (.atom .str)).imports.length == 2
  | none => false
#guard (twice.answer [(0,strId),(0,intId)]).isSome
#guard (twice.viaBlock (0,strId)).isSome
#guard (twice.viaBlock wrong).isNone

-- Check the entire program even when no use mentions the offending SCC.
#guard (Program.answer ⟨env [],[]⟩ []).isSome
#guard (Program.answer ⟨env [],[]⟩ [(0,.any)]).isNone
#guard (Program.answer ⟨env [],[(0,ctor 10),(5,.call 8)]⟩ [(0,intId)]).isNone
#guard (Program.answer ⟨env [],[(0,.select 1 "foo"),(1,ctor 10)]⟩ []).isNone
#guard (Program.answer ⟨env [],[(0,.select 1 "foo"),(1,.call 1),(2,ctor 30)]⟩ []).isNone
#guard (Program.answer ⟨env [],[(0,.value (.construct 10 (.record "k" .var)))]⟩ []).isNone
#guard ({ chain with registry := env [] }.infer).isNone
#guard ({ chain with registry := env [90,91] }.infer).isNone
#guard ({ chain with registry := both }.infer).isNone

-- The newly installed 0 -> 2 edge suffices to finish {0,2,3}.
-- The incoming 6 -> 4 edge has not been installed at this point.
#guard (chain.inferAt chain.block.start 0).isNone
#guard (chain.inferAt chain.block.start 1).isSome
#guard (chain.inferAt installed 6).isNone
#guard (chain.answerAt installed 0 [(0,intId),(3,strId),(0,strId)]).isSome
#guard (chain.answerAt installed 0 [(1,intId)]).isNone
#guard (chain.answerAt installed 0 [wrong]).isNone
#guard match chain.inferAt installed 0, chain.inferAt chain.block.finalGraph 0 with
  | some early, some final => early.entries == final.entries
  | _,_ => false
#guard (chain.answerAt chain.block.finalGraph 6 [(6,strId)]).isSome

-- A broken, disconnected component blocks the whole program but does
-- not invalidate the settled exports of the other component.
private def partialGroup : Program := ⟨env [],closedGroup ++ [(8,.call 9),(11,.select 8 "foo")]⟩
private def partialGraph := (0,2) :: partialGroup.block.start
#guard partialGroup.infer.isNone
#guard (partialGroup.answerAt partialGraph 0 closedUses).isSome
#guard (partialGroup.inferAt partialGraph 8).isNone
#guard (partialGroup.inferAt partialGraph 11).isNone
#guard (partialGroup.inferAt partialGraph 9).isNone

-- Each output appears once. Inputs come from earlier frames, including
-- the receiver and the selected declaration at the second call site.
#guard match chain.schedule with
  | some [last,bar,recGroup,recv] =>
    recv.root == 1 && recv.inputs.entries.isEmpty &&
    recGroup.inputs.entries == recv.output.entries &&
    (recGroup.output.entries.map Prod.fst) == [0,2,3] &&
    bar.root == 4 && bar.inputs.entries == [(0,.relay)] &&
    last.root == 6 && last.inputs.entries.lookup 0 == some .relay &&
    last.inputs.entries.lookup 4 == some .relay && (last.inputs.answer [(0,intId),(4,strId)]).isSome
  | _ => false
#guard match ({ chain with group := chain.group.reverse }).schedule with
  | some c => c.length == 4 && Program.read c 3 == some .relay
  | _ => false
#guard match mixedScc.schedule with
  | some [caller,method] => caller.inputs.entries == [(2,.openResult)] &&
    method.root == 2 && caller.output.entries.lookup 1 == some .relay &&
    caller.output.entries.lookup 0 == some .openResult
  | _ => false
#guard match twice.schedule with
  | some [caller,_,_] => caller.inputs.entries.length == 2
  | _ => false
#guard match (Program.schedule ⟨env [],[]⟩) with
  | some [] => true
  | _ => false
#guard partialGroup.schedule.isNone
#guard (Program.gather [] [1]).isNone

end LinkedTests

#print axioms Fresh.BodySource.Program.At.declared
#print axioms Fresh.BodySource.Program.BodyOK.refs
#print axioms Fresh.BodySource.Program.Direct.closed
#print axioms Fresh.BodySource.Program.BodyOK.map
#print axioms Fresh.BodySource.Program.Instance.payload
#print axioms Fresh.BodySource.Program.resolve_exact
#print axioms Fresh.BodySource.Program.Closed.resolved
#print axioms Fresh.BodySource.Program.resolved_stage
#print axioms Fresh.BodySource.Program.paths
#print axioms Fresh.BodySource.Program.same_inside
#print axioms Fresh.BodySource.Program.rank_le
#print axioms Fresh.BodySource.Program.rank_equal
#print axioms Fresh.BodySource.Program.rank_lt
#print axioms Fresh.BodySource.Program.region_final
#print axioms Fresh.BodySource.Program.Region.split
#print axioms Fresh.BodySource.Program.Global.split
#print axioms Fresh.BodySource.Program.Global.instance_of
#print axioms Fresh.BodySource.Program.full_form
#print axioms Fresh.BodySource.Program.resolved_full
#print axioms Fresh.BodySource.Program.form_exact
#print axioms Fresh.BodySource.Program.model_at
#print axioms Fresh.BodySource.Program.model_global
#print axioms Fresh.BodySource.Program.specialize_global
#print axioms Fresh.BodySource.Program.specialize_self
#print axioms Fresh.BodySource.Program.specialize_instance
#print axioms Fresh.BodySource.Program.covers_form
#print axioms Fresh.BodySource.Program.covers
#print axioms Fresh.BodySource.Program.offers_exact
#print axioms Fresh.BodySource.Program.closed_exact
#print axioms Fresh.BodySource.Program.names_exact
#print axioms Fresh.BodySource.Program.tabulate_exact
#print axioms Fresh.BodySource.Program.binds_exact
#print axioms Fresh.BodySource.Program.infer_exact
#print axioms Fresh.BodySource.Program.rejection
#print axioms Fresh.BodySource.Program.binding_sound
#print axioms Fresh.BodySource.Program.binding_complete
#print axioms Fresh.BodySource.Program.admits_exact
#print axioms Fresh.BodySource.Program.principal
#print axioms Fresh.BodySource.Program.Form.parameter_complete
#print axioms Fresh.BodySource.Program.Form.choose_sound
#print axioms Fresh.BodySource.Program.Form.choose_complete
#print axioms Fresh.BodySource.Program.Exports.instantiated
#print axioms Fresh.BodySource.Program.Exports.instantiate_iff
#print axioms Fresh.BodySource.Program.instantiate_sound
#print axioms Fresh.BodySource.Program.instantiate_exact
#print axioms Fresh.BodySource.Program.Exports.realizes
#print axioms Fresh.BodySource.Program.Exports.answer_exact
#print axioms Fresh.BodySource.Program.answer_sound
#print axioms Fresh.BodySource.Program.answer_exact
#print axioms Fresh.BodySource.Program.answer_none
#print axioms Fresh.BodySource.Program.targets_exact
#print axioms Fresh.BodySource.Program.target_before
#print axioms Fresh.BodySource.Program.imports_exact
#print axioms Fresh.BodySource.Program.checks_exact
#print axioms Fresh.BodySource.Program.component_exact
#print axioms Fresh.BodySource.Program.link_types
#print axioms Fresh.BodySource.Program.link_witness
#print axioms Fresh.BodySource.Program.link_sound
#print axioms Fresh.BodySource.Program.link_principal
#print axioms Fresh.BodySource.Program.via_block_exact
#print axioms Fresh.BodySource.Program.via_block_agrees
#print axioms Fresh.BodySource.Program.Instance.reachable
#print axioms Fresh.BodySource.Program.Region.instance_at
#print axioms Fresh.BodySource.Program.form_at
#print axioms Fresh.BodySource.Program.snapshot_binds
#print axioms Fresh.BodySource.Program.infer_at_exact
#print axioms Fresh.BodySource.Program.Region.admits
#print axioms Fresh.BodySource.Program.principal_at
#print axioms Fresh.BodySource.Program.snapshot_eq
#print axioms Fresh.BodySource.Program.stable
#print axioms Fresh.BodySource.Program.agrees_with_batch
#print axioms Fresh.BodySource.Program.answer_at_exact
#print axioms Fresh.BodySource.Program.answer_at_sound
#print axioms Fresh.BodySource.Program.Built.read_sound
#print axioms Fresh.BodySource.Program.run_complete
#print axioms Fresh.BodySource.Program.schedule_exact
#print axioms Fresh.BodySource.Program.schedule_sound
#print axioms Fresh.BodySource.Program.frame_exact
#print axioms Fresh.BodySource.Program.scheduled_infer
#print axioms Fresh.BodySource.Program.schedule_once

namespace Fresh.Interval.Tests
open Refine

private def x := I.hole 0
private def y := I.hole 1
private def z := I.hole 700000
private def int := I.atom .int
private def str := I.atom .str
private def f := I.field "f"
private def pair (a b : Input) : Assignment := fun i => if i == 0 then a else b

-- A witness at any must not discard the more precise int solution.
private def loose := bounds 0 [int] [y] ++ bounds 1 [] [.any]
#guard (solve []).isSome
#guard (infer [(x,x),(x,.any),(f int,f int)]) == some []
#guard match infer loose with
  | some out =>
    (interval out 0).hi.contains y && (interval out 1).lo.contains int &&
    check out (pair (.atom .int) .any) && check out (pair (.atom .int) (.atom .int)) &&
    check out (pair .any .any) && !check out (pair .any (.atom .int)) &&
    !check out (pair (.atom .str) .any)
  | none => false
#guard (solve (loose ++ [(y,int)])).isSome
#guard (solve (loose ++ [(y,str)])).isNone
#guard (solve (bounds 0 [] [str,int])).isNone
#guard (solve (bounds 0 [int,str] [.any])).isSome
#guard accepts (lowerType Refine.blank [int,str]) .any
#guard !accepts (lowerType Refine.blank [int,str]) (.atom .int)
#guard accepts (lowerType Refine.blank []) (.atom .int)
#guard (solve (bounds 0 [int] [int] ++ bounds 1 [str] [str])).isSome
#guard (solve (bounds 0 [int] [int] ++ bounds 0 [str] [str])).isNone
#guard (solve [(x,y),(y,x),(str,x),(y,int)]).isNone
#guard (solve [(x,y),(y,x),(int,x),(y,int)]).isSome
#guard (solve [(f int,.field "g" int)]).isNone
#guard (solve [(x,.arr int str),(x,f int)]).isNone
#guard (solve [(.any,f x)]).isNone

-- Transitivity first exposes two arrows. Descent reverses the domain,
-- then propagation must travel through the original graph once more.
private def delayed : Constraints :=
  [(.arr x (f int),z),(z,.arr str (f y)),(x,str),(y,int)]
#guard match infer delayed with
  | some out => (interval out 0).lo.contains str && (interval out 1).lo.contains int
  | none => false
#guard match solve delayed with
  | some σ => σ 0 == .atom .str && σ 1 == .atom .int && σ 700000 == .arr (.atom .str) (.field "f" (.atom .int))
  | none => false
#guard (graph delayed).table.length == 3
#guard (solve (delayed ++ [(y,str)])).isNone
#guard (solve (delayed.reverse ++ delayed)).isSome
#guard (solve [(x,.arr int .any),(x,.arr str .any)]).isSome
#guard (solve [(.arr int .any,x),(.arr str .any,x),(x,.arr int .any)]).isNone

-- Repeating a variable is different from requiring infinite descent.
#guard (solve [(x,f x)]).isNone
#guard (solve [(f x,x)]).isSome
#guard (solve [(x,.arr x .any)]).isSome
#guard (solve [(x,.arr .any x)]).isNone
#guard (solve [(x,f y),(y,z),(z,f x)]).isNone
#guard (solve [(x,.arr y z),(y,.arr z x),(z,.arr x y)]).isNone

private def nest : Nat → I → I
  | 0, t => t
  | n+1, t => f (nest n t)
#guard (solve [(x,nest 20 int)]).isSome
#guard (solve [(x,nest 12 int),(x,nest 12 str)]).isNone

end Fresh.Interval.Tests

namespace Fresh.Interval.Named.Tests

private def modes : Declarations
  | "sink" => .contravariant
  | _ => .covariant
private def x : Term := .var 0
private def y : Term := .var 1
private def z : Term := .var 2
private def int : Term := .atom .int
private def str : Term := .atom .str
private def boxT (a : Term) : Term := .app "box" a
private def sink (a : Term) : Term := .app "sink" a

#guard (solve modes [(boxT int,boxT .any)]).isSome
#guard (solve modes [(boxT .any,boxT int)]).isNone
#guard (solve modes [(sink .any,sink int)]).isSome
#guard (solve modes [(sink int,sink .any)]).isNone
#guard (solve modes [(sink (sink int),sink (sink .any))]).isSome
#guard (solve modes [(sink (sink .any),sink (sink int))]).isNone
#guard (solve modes [(boxT int,.app "other" int)]).isNone
#guard (solve modes [(sink x,.arr x .any)]).isNone
#guard (solve modes [(x,boxT x)]).isNone
#guard (solve modes [(x,sink x)]).isSome
-- sink int ≤ x ≤ sink y requires y ≤ int. No Input is below
-- both int and str, even if there is no explicit lower bound.
#guard (solve modes [(x,sink y),(sink int,x),(y,int)]).isSome
#guard (solve modes [(x,sink y),(sink int,x),(y,str)]).isNone
#guard (solve modes [(x,sink y),(sink int,x),(str,y)]).isNone

private def nested : Problem := [(boxT (sink x),z),(z,boxT (sink int)),(x,y),(y,int)]
#guard match solve modes nested with
  | some ρ => match ρ 0,ρ 1,ρ 2 with
    | .atom .int,.atom .int,.app "box" (.app "sink" (.atom .int)) => true
    | _,_,_ => false
  | none => false
#guard (solve modes ((y,str)::nested)).isNone
#guard (solve modes [(x,.arr (sink int) .any),(x,.arr (sink str) .any)]).isSome

-- Keep the same table for two later demands. The constraints from the
-- first inference remain in force in both extensions.
#guard match infer modes [(boxT int,boxT x),(x,y)] with
  | none => false
  | some out =>
    (extend modes out [(y,int)]).isSome && (extend modes out [(y,.any)]).isSome &&
    (extend modes out [(y,str)]).isNone
#guard match infer modes [(x,y)] with
  | some out => (extend modes out [(int,x),(y,int)]).isSome &&
    (extend modes out [(str,x),(y,str)]).isSome &&
    (extend modes out [(int,x),(y,str)]).isNone
  | none => false

end Fresh.Interval.Named.Tests

#print axioms Fresh.Interval.bounds_exact
#print axioms Fresh.Interval.append_exact
#print axioms Fresh.Interval.split_exact
#print axioms Fresh.Interval.self_part
#print axioms Fresh.Interval.subparts
#print axioms Fresh.Interval.endpoints
#print axioms Fresh.Interval.below_node
#print axioms Fresh.Interval.Derived.valid
#print axioms Fresh.Interval.Derived.sound
#print axioms Fresh.Interval.Derived.least
#print axioms Fresh.Interval.kept
#print axioms Fresh.Interval.saturated
#print axioms Fresh.Interval.saturate_iff
#print axioms Fresh.Interval.saturate_exact

namespace Fresh.Interval.Indexed.Tests
open Fresh.Refine

private def x := I.hole 0
private def y := I.hole 1
private def z := I.hole 2
private def counts (xs : List Constraints) :=
  let c := batches xs
  (c.g.done.length,c.s.trials)

#guard counts [] = (0,0)
#guard counts [[],[(x,x)],[]] = (0,1)
#guard counts [[(x,y)],[(y,z)],[(y,z),(y,y)]] = (3,5)
#guard counts [[(y,z)],[(x,y)]] = (3,3)
#guard counts [[(x,y),(y,z),(z,x)]] = (6,15)
#guard counts [[(x,y)],[],[(y,z)],[(z,x)]] = (6,15)
#guard counts [[(.field "k" x,.field "other" y)]] = (1,1)

private def arrows := build [(.arr (.field "k" x) y,.arr (.field "k" z) (.hole 3))]
#guard arrows.s.trials = 4
#guard arrows.g.lower x = [z]
#guard arrows.g.upper y = [.hole 3]
#guard arrows.g.lower z = []
#guard (arrows.extend [(z,x)]).s.trials = 5

end Fresh.Interval.Indexed.Tests

#print axioms Fresh.Interval.Indexed.Packed.pop
#print axioms Fresh.Interval.Indexed.Packed.offer
#print axioms Fresh.Interval.Indexed.Packed.feed
#print axioms Fresh.Interval.Indexed.Stack.has_feed
#print axioms Fresh.Interval.Indexed.Stack.trials_feed
#print axioms Fresh.Interval.Indexed.Rows.add
#print axioms Fresh.Interval.Indexed.Rows.fire
#print axioms Fresh.Interval.Indexed.Rows.cost
#print axioms Fresh.Interval.Indexed.Inv.done
#print axioms Fresh.Interval.Indexed.Packed.strictMark
#print axioms Fresh.Interval.Indexed.Inv.strictAdd
#print axioms Fresh.Interval.Indexed.Inv.step
#print axioms Fresh.Interval.Indexed.Inv.extend
#print axioms Fresh.Interval.Indexed.Inv.complete
#print axioms Fresh.Interval.Indexed.Inv.rowLength
#print axioms Fresh.Interval.Indexed.Inv.cap
#print axioms Fresh.Interval.Indexed.Inv.bound
#print axioms Fresh.Interval.Indexed.Closed.exact
#print axioms Fresh.Interval.Indexed.Closed.edge
#print axioms Fresh.Interval.Indexed.Closed.lower
#print axioms Fresh.Interval.Indexed.Closed.upper
#print axioms Fresh.Interval.Indexed.Closed.cost
#print axioms Fresh.Interval.Indexed.Closed.bound
#print axioms Fresh.Interval.erase_nodup
#print axioms Fresh.Interval.Indexed.Projection.keys_mem
#print axioms Fresh.Interval.Indexed.Projection.lower
#print axioms Fresh.Interval.Indexed.Projection.upper
#print axioms Fresh.Interval.Indexed.Projection.root_eq
#print axioms Fresh.Interval.Indexed.Projection.step_eq
#print axioms Fresh.Interval.Indexed.Projection.single_row
#print axioms Fresh.Interval.Indexed.Projection.entries_bound
#print axioms Fresh.Interval.Indexed.Projection.keys_bound
#print axioms Fresh.Interval.Indexed.Projection.rigid_bound
#print axioms Fresh.Interval.Indexed.Projection.children_eq
#print axioms Fresh.Interval.Indexed.Projection.request_count
#print axioms Fresh.Interval.Indexed.Projection.scan_cost
#print axioms Fresh.Interval.Indexed.Projection.total
#print axioms Fresh.Interval.Indexed.Projection.total_bound
#print axioms Fresh.Interval.Indexed.Projection.cost

namespace Fresh.Interval.Indexed.Projection.Tests
open Fresh.Refine

private def x := I.hole 0
private def y := I.hole 1
private def int := I.atom .int
private def bool := I.atom .bool
private def cs : Constraints := [(x,int),(x,bool),(y,int),(y,bool)]
private def c := build cs

-- Two different rows contain the same two rigid endpoints.
#guard (entries c true (List.replicate 64 x)).length = 3
#guard (entries c true [x,y,x]).length = 6
#guard (rigid c true [x,y,x]).length = 2
#guard (seed (.hole 50)).eval c = ⟨[],[]⟩
#guard (follow ⟨[.arr x bool, .arr x int],[]⟩ true).eval c = ⟨[],[int,bool]⟩
#guard (follow ⟨[],[.arr bool x, .arr int x]⟩ false).eval c = ⟨[],[int,bool]⟩

end Fresh.Interval.Indexed.Projection.Tests
#print axioms Fresh.Interval.Indexed.initial
#print axioms Fresh.Interval.Indexed.Closed.extend
#print axioms Fresh.Interval.Indexed.build
#print axioms Fresh.Interval.Indexed.batches

#print axioms Fresh.Interval.normalize_exact
#print axioms Fresh.Interval.span_lo
#print axioms Fresh.Interval.span_hi
#print axioms Fresh.Interval.span_order
#print axioms Fresh.Interval.step_order
#print axioms Fresh.Interval.span_fits
#print axioms Fresh.Interval.rigid_tag
#print axioms Fresh.Interval.Fits.upper
#print axioms Fresh.Interval.Fits.step
#print axioms Fresh.Interval.step_span
#print axioms Fresh.Interval.span_possible
#print axioms Fresh.Interval.step_possible
#print axioms Fresh.Interval.lookup_entry
#print axioms Fresh.Interval.Fits.forces
#print axioms Fresh.Interval.build_ok
#print axioms Fresh.Interval.Built.mono
#print axioms Fresh.Interval.candidate_built
#print axioms Fresh.Interval.read_built
#print axioms Fresh.Interval.model
#print axioms Fresh.Interval.check_exact
#print axioms Fresh.Interval.solve_sound
#print axioms Fresh.Interval.solve_complete
#print axioms Fresh.Interval.solve_exact
#print axioms Fresh.Interval.rejection
#print axioms Fresh.Interval.infer_exact
#print axioms Fresh.Interval.principal
#print axioms Fresh.Interval.interval_lo
#print axioms Fresh.Interval.interval_hi
#print axioms Fresh.Interval.within_of_sat
#print axioms Fresh.Interval.only_bounds
#print axioms Fresh.Interval.within_exact
#print axioms Fresh.Interval.intervals_exact
#print axioms Fresh.Interval.add_exact
#print axioms Fresh.Interval.add_rejection
#print axioms Fresh.Interval.lower_exact
#print axioms Fresh.Interval.holds_exact
#print axioms Fresh.Interval.merge_exact
#print axioms Fresh.Interval.Named.decode_field
#print axioms Fresh.Interval.Named.read_encode
#print axioms Fresh.Interval.Named.decode_read
#print axioms Fresh.Interval.Named.roundtrip
#print axioms Fresh.Interval.Named.encode_mono
#print axioms Fresh.Interval.Named.decode_mono
#print axioms Fresh.Interval.Named.encode_exact
#print axioms Fresh.Interval.Named.compile_exact
#print axioms Fresh.Interval.Named.decode_sound
#print axioms Fresh.Interval.Named.normalize_exact
#print axioms Fresh.Interval.Named.solve_sound
#print axioms Fresh.Interval.Named.solve_complete
#print axioms Fresh.Interval.Named.solve_exact
#print axioms Fresh.Interval.Named.rejection
#print axioms Fresh.Interval.Named.infer_exact
#print axioms Fresh.Interval.Named.principal
#print axioms Fresh.Interval.Named.intervals_exact
#print axioms Fresh.Interval.Named.extend_sound
#print axioms Fresh.Interval.Named.extend_exact

namespace Fresh.Interval.Center.Tests
open Named (Term)

private def modes : Declarations
  | "list" | "cell" => .invariant
  | "sink" => .contravariant
  | _ => .covariant

private def x : Term := .var 0
private def y : Term := .var 1
private def z : Term := .var 2
private def int : Term := .atom .int
private def str : Term := .atom .str
private def boxT (a : Term) : Term := .app "box" a
private def sink (a : Term) : Term := .app "sink" a
private def listT (a : Term) : Term := .app "list" a

#guard (solve modes []).isSome
#guard (solve modes [.le (boxT int) (boxT .any)]).isSome
#guard (solve modes [.le (listT int) (listT .any)]).isNone
#guard (solve modes [.le (listT .any) (listT int)]).isNone
#guard (solve modes [.le (listT int) (.app "cell" int)]).isNone
#guard (solve modes [.le (listT (boxT int)) (listT (boxT .any))]).isNone
#guard (solve modes [.le (listT (sink .any)) (listT (sink int))]).isNone
#guard (solve modes [.le (listT (.arr .any int)) (listT (.arr int .any))]).isNone
#guard (solve modes [.le (listT (listT x)) (listT (listT int)),.le str x]).isNone

-- No lower bound, and no direct edge between the two rigid uppers.
#guard (solve modes [.within 0 [] [listT int,listT .any]]).isNone
#guard (solve modes [.within 0 [] [boxT (listT int),boxT (listT .any)]]).isNone
#guard (solve modes [.within 0 [] [.arr int (listT int),.arr str (listT .any)]]).isNone
-- sink any satisfies both upper bounds. Forcing the intermediate
-- argument to be another sink removes that solution.
#guard (solve modes [.within 0 [] [sink (sink (listT int)),sink (sink (listT .any))]]).isSome
#guard (solve modes [.within 0 [sink (sink y)]
    [sink (sink (listT int)),sink (sink (listT .any))]]).isNone
#guard (solve modes [.within 0 [] [sink (listT int),sink (listT .any)]]).isSome
#guard (solve modes [.within 0 [] [listT y,listT (boxT (listT int))],
    .le y (boxT (listT .any))]).isNone
#guard match solve modes [.within 0 [] [listT y,listT (boxT (listT int))],
    .le y (boxT (listT int))] with
  | some ρ => match ρ 1 with
    | .app "box" (.app "list" (.atom .int)) => true
    | _ => false
  | none => false

-- The center is shared across all occurrences, including later ones.
private def independent : System := [.within 0 [int] [int],.within 1 [str] [str]]
#guard (solve modes independent).isSome
#guard (solve modes (.same 0 1 :: independent)).isNone
#guard (solve modes [.within 0 [boxT int] [boxT int],.within 0 [boxT str] [boxT .any]]).isNone
#guard (solve modes [.within 0 [listT (listT int)] [],.within 0 [] [listT (listT str)]]).isNone
#guard (solve modes [.le (listT x) x]).isSome
#guard (solve modes [.le x (listT x)]).isNone
#guard (solve modes [.le (listT (listT x)) (listT x)]).isNone
#guard (solve modes [.le x (listT y),.le y (boxT x)]).isNone
#guard (solve modes [.within 1000000000 [int] [int]]).isSome

private def openList : System :=
  [.within 0 [boxT int] [boxT .any],.le (listT x) (listT y)]
#guard match infer modes openList with
  | some out => (extend modes out [.within 1 [boxT int] [boxT int]]).isSome &&
      (extend modes out [.within 1 [boxT .any] [boxT .any]]).isSome &&
      (extend modes out [.within 1 [boxT str] [boxT str]]).isNone
  | none => false
#guard match infer modes [.within 0 [] [boxT (listT y),boxT (listT z)]] with
  | some out => (extend modes out [.within 1 [int] [int],.within 2 [int] [int]]).isSome &&
      (extend modes out [.within 1 [int] [int],.within 2 [.any] [.any]]).isNone
  | none => false
#guard match infer modes [.same 0 1,.within 0 [int] []] with
  | some out => (extend modes out [.le y int]).isSome && (extend modes out [.le y str]).isNone
  | none => false

#guard (inferBounds modes [.within 0 [sink (listT x)] [sink (listT x)]]).isNone
#guard match inferBounds modes [.within 0 [sink (listT y)] [sink (listT y)]] with
  | some f => match (f 0).lo,(f 0).hi,(f 42).lo,(f 42).hi with
    | [.app "sink" (.app "list" (.var 1))],[.app "sink" (.app "list" (.var 1))],[],[] => true
    | _,_,_,_ => false
  | none => false
#guard match inferBounds modes [.within 0 [boxT int] [boxT .any]] with
  | some f => match (f 0).lo,(f 0).hi with
    | [l],[u] => match view modes false l u with
      | .app "box" (.leaf false (.atom .int) .any) => true
      | _ => false
    | _,_ => false
  | none => false
#guard match view modes false (listT (boxT x)) (listT (boxT y)) with
  | .app "list" (.app "box" (.leaf true (.var 0) (.var 1))) => true
  | _ => false
#guard match view modes false (listT (listT x)) (listT (listT y)) with
  | .app "list" (.app "list" (.leaf true (.var 0) (.var 1))) => true
  | _ => false
#guard match view modes false (.arr x (sink y)) (.arr y (sink z)) with
  | .arr (.leaf false (.var 1) (.var 0)) (.app "sink" (.leaf false (.var 2) (.var 1))) => true
  | _ => false
#guard match view modes false (boxT x) (listT y) with
  | .leaf false (.app "box" (.var 0)) (.app "list" (.var 1)) => true
  | _ => false

end Fresh.Interval.Center.Tests

#print axioms Fresh.Interval.Graph.decrease
#print axioms Fresh.Interval.Rigid.refl
#print axioms Fresh.Interval.Rigid.field
#print axioms Fresh.Interval.Rigid.arrow
#print axioms Fresh.Interval.Rigid.forget
#print axioms Fresh.Interval.Rigid.align_le
#print axioms Fresh.Interval.Rigid.trans
#print axioms Fresh.Interval.Rigid.antisymm
#print axioms Fresh.Interval.Rigid.structural
#print axioms Fresh.Interval.Rigid.closure
#print axioms Fresh.Interval.Rigid.Fits.weak
#print axioms Fresh.Interval.Rigid.root
#print axioms Fresh.Interval.Rigid.Fits.step
#print axioms Fresh.Interval.Rigid.span_eq
#print axioms Fresh.Interval.Rigid.Fits.fixed
#print axioms Fresh.Interval.Rigid.walk_ok
#print axioms Fresh.Interval.Rigid.Built.mono
#print axioms Fresh.Interval.Rigid.Built.unique
#print axioms Fresh.Interval.Rigid.lookup
#print axioms Fresh.Interval.Rigid.pending_iff
#print axioms Fresh.Interval.Rigid.pending_ok
#print axioms Fresh.Interval.Rigid.stable_entry
#print axioms Fresh.Interval.Rigid.read_built
#print axioms Fresh.Interval.Rigid.model
#print axioms Fresh.Interval.Rigid.run_nodes
#print axioms Fresh.Interval.Rigid.result_exact
#print axioms Fresh.Interval.Rigid.result_ok
#print axioms Fresh.Interval.Rigid.check_exact
#print axioms Fresh.Interval.Rigid.solve_sound
#print axioms Fresh.Interval.Rigid.solve_complete
#print axioms Fresh.Interval.Rigid.solve_exact
#print axioms Fresh.Interval.Rigid.reverse_edge
#print axioms Fresh.Interval.Rigid.infer_exact
#print axioms Fresh.Interval.Rigid.table_exact
#print axioms Fresh.Interval.Rigid.only_bounds
#print axioms Fresh.Interval.Rigid.within_exact
#print axioms Fresh.Interval.Rigid.add_exact

namespace Fresh.Interval.Rigid.Pair.Tests
open Fresh.Refine

private def x := I.hole 0
private def box := I.field "box"
private def plain : Labels := fun _ => false
private def inv : Labels := fun _ => true
private def loop : Constraints := [(x,box x)]
private def domain : Constraints := [(x,.arr x .any)]

#guard (pool (graph loop)).length = 6
#guard !finiteCheck plain (graph loop)
#guard !finiteCheck inv (graph loop)
#guard finiteCheck plain (graph [(box x,x)])
#guard finiteCheck plain (graph domain)
#guard !finiteCheck plain (graph ((.arr x .any,x) :: domain))
-- Head mismatch is a separate check. The depth graph alone is acyclic.
#guard finiteCheck plain (graph [(x,.atom .int),(x,.atom .bool)])

#guard !accepts plain [(x,.atom .int),(x,.atom .bool)]
#guard !accepts plain [(.any,x),(x,.atom .int)]
#guard accepts plain domain
#guard !accepts inv loop

-- Shared output with no explicit common node for the two boxes.
private def mixed : Constraints :=
  let y := I.hole 1
  [(x,.arr (.atom .int) (box y)),(x,.arr (.atom .bool) (box (.atom .int))),(.atom .bool,y)]

#guard accepts plain mixed
#guard !accepts inv mixed

private def readAt (v cs i) := (prepare v cs).map (fun g => decode v g i)

#guard readAt plain loop 0 = none
#guard readAt plain domain 0 = some (.arr .any .any)
#guard readAt inv [(x,box (.atom .bool))] 0 = some (.field "box" (.atom .bool))
#guard readAt plain mixed 100 = some .any
#guard readAt inv mixed 0 = none

private def project (v cs i p) := (prepare v cs).map fun g =>
  (inspect (Indexed.build g.edges) v (Indexed.Projection.seed (.hole i)) p).shape

private def nested : Constraints := [(x,.arr (.atom .int) (box (.atom .bool)))]

#guard project plain loop 0 [] = none
#guard project inv nested 0 [] = some (some (.arr .any .any))
#guard project inv nested 0 [true] = some (some .any)
#guard project inv nested 0 [false] = some (some (.field "box" .any))
#guard project inv nested 0 [false,false] = some (some (.atom .bool))
#guard project inv nested 0 [false,true] = some none
#guard project inv nested 101 [] = some (some .any)

#guard project plain (copies 3) 3 [true,false] = some (some (.arr .any .any))
#guard project plain (copies 3) 3 [false,true,false] = some (some .any)
#guard project plain (copies 3) 3 [false,true,false,true] = some none

end Fresh.Interval.Rigid.Pair.Tests

#print axioms Fresh.Interval.Compatible.downward
#print axioms Fresh.Interval.Compatible.step_span
#print axioms Fresh.Interval.Rigid.Pair.Kernel.valid
#print axioms Fresh.Interval.Rigid.Pair.Kernel.align
#print axioms Fresh.Interval.Rigid.Pair.Kernel.compatible
#print axioms Fresh.Interval.Rigid.Pair.Kernel.high_shape
#print axioms Fresh.Interval.Rigid.Pair.Kernel.low_shape
#print axioms Fresh.Interval.Rigid.Pair.Kernel.step
#print axioms Fresh.Interval.Rigid.Pair.single
#print axioms Fresh.Interval.Rigid.Pair.both
#print axioms Fresh.Interval.Rigid.Pair.fragments
#print axioms Fresh.Interval.Rigid.Pair.step_cover
#print axioms Fresh.Interval.Rigid.Pair.Short.mono
#print axioms Fresh.Interval.Rigid.Pair.Bounded.step
#print axioms Fresh.Interval.Rigid.Pair.Kernel.fixed_span
#print axioms Fresh.Interval.Rigid.Pair.Kernel.built
#print axioms Fresh.Interval.Rigid.Pair.Kernel.read
#print axioms Fresh.Interval.Rigid.Pair.Kernel.model
#print axioms Fresh.Interval.Rigid.Pair.restrict
#print axioms Fresh.Interval.Rigid.Pair.finite
#print axioms Fresh.Interval.Rigid.Pair.pool_size
#print axioms Fresh.Interval.Rigid.Pair.in_pool
#print axioms Fresh.Interval.Rigid.Pair.root_pool
#print axioms Fresh.Interval.Rigid.Pair.next_pool
#print axioms Fresh.Interval.Rigid.Pair.stuck
#print axioms Fresh.Interval.Rigid.Pair.removed
#print axioms Fresh.Interval.Rigid.Pair.height
#print axioms Fresh.Interval.Rigid.Pair.finite_sound
#print axioms Fresh.Interval.Rigid.Pair.finite_complete
#print axioms Fresh.Interval.Rigid.Pair.Kernel.finite_exact
#print axioms Fresh.Interval.Rigid.Pair.seed_cases
#print axioms Fresh.Interval.Rigid.Pair.descend_mem
#print axioms Fresh.Interval.Rigid.Pair.lock_mem
#print axioms Fresh.Interval.Rigid.Pair.inside
#print axioms Fresh.Interval.Rigid.Pair.holds
#print axioms Fresh.Interval.Rigid.Pair.Holds.passes
#print axioms Fresh.Interval.Rigid.Pair.Closed.fire
#print axioms Fresh.Interval.Rigid.Pair.least
#print axioms Fresh.Interval.Rigid.Pair.computed
#print axioms Fresh.Interval.Rigid.Pair.cap
#print axioms Fresh.Interval.Rigid.Pair.Inv.skip
#print axioms Fresh.Interval.Rigid.Pair.Inv.advance
#print axioms Fresh.Interval.Rigid.Pair.Inv.finish
#print axioms Fresh.Interval.Rigid.Pair.complete
#print axioms Fresh.Interval.Rigid.Pair.edge
#print axioms Fresh.Interval.Rigid.Pair.Closed.kernel
#print axioms Fresh.Interval.Rigid.Pair.exact
#print axioms Fresh.Interval.Rigid.Pair.equivalent
#print axioms Fresh.Interval.Rigid.Pair.fire_bound
#print axioms Fresh.Interval.Rigid.Pair.run_bound
#print axioms Fresh.Interval.Rigid.Pair.compute_bound
#print axioms Fresh.Interval.Rigid.Pair.tasks_size
#print axioms Fresh.Interval.Rigid.Pair.next_bound
#print axioms Fresh.Interval.Rigid.Pair.peel_bound
#print axioms Fresh.Interval.Rigid.Pair.finite_iff
#print axioms Fresh.Interval.Rigid.Pair.rows_exact
#print axioms Fresh.Interval.Rigid.Pair.expand_bound
#print axioms Fresh.Interval.Rigid.Pair.rows_bound
#print axioms Fresh.Interval.Rigid.Pair.Starts.pool_mem
#print axioms Fresh.Interval.Rigid.Pair.Valid.starts
#print axioms Fresh.Interval.Rigid.Pair.Kernel.starts_exact
#print axioms Fresh.Interval.Rigid.Pair.Kernel.depth_exact
#print axioms Fresh.Interval.Rigid.Pair.Kernel.next_starts
#print axioms Fresh.Interval.Rigid.Pair.Kernel.rows_pool
#print axioms Fresh.Interval.Rigid.Pair.fanout
#print axioms Fresh.Interval.Rigid.Pair.graph_bound
#print axioms Fresh.Interval.Rigid.Pair.Kernel.shared_bound
#print axioms Fresh.Interval.Rigid.Pair.unrelated
#print axioms Fresh.Interval.Rigid.Pair.fire_incident
#print axioms Fresh.Interval.Rigid.Pair.Inv.fire_size
#print axioms Fresh.Interval.Rigid.Pair.Inv.traffic
#print axioms Fresh.Interval.Rigid.Pair.cubic
#print axioms Fresh.Interval.Rigid.Pair.Direct.kernel
#print axioms Fresh.Interval.Rigid.Pair.Direct.exact
#print axioms Fresh.Interval.Rigid.Pair.incompatible
#print axioms Fresh.Interval.Rigid.Pair.leaf
#print axioms Fresh.Interval.Rigid.Pair.Shallow.short
#print axioms Fresh.Interval.Rigid.Pair.Kernel.shallow
#print axioms Fresh.Interval.Rigid.Pair.Together.up
#print axioms Fresh.Interval.Rigid.Pair.Together.rigid
#print axioms Fresh.Interval.Rigid.Pair.Together.lock
#print axioms Fresh.Interval.Rigid.Pair.Together.down
#print axioms Fresh.Interval.Rigid.Pair.within
#print axioms Fresh.Interval.Rigid.Pair.index_sub
#print axioms Fresh.Interval.Rigid.Pair.index_kept
#print axioms Fresh.Interval.Rigid.Pair.index_ends
#print axioms Fresh.Interval.Rigid.Pair.index_kernel
#print axioms Fresh.Interval.Rigid.Pair.Kernel.cover
#print axioms Fresh.Interval.Rigid.Pair.Kernel.close
#print axioms Fresh.Interval.Rigid.Pair.Kernel.rounds
#print axioms Fresh.Interval.Rigid.Pair.prepare_eq
#print axioms Fresh.Interval.Rigid.Pair.prepare_some
#print axioms Fresh.Interval.Rigid.Pair.agreement
#print axioms Fresh.Interval.Rigid.Pair.ready
#print axioms Fresh.Interval.Rigid.Pair.witness_eq
#print axioms Fresh.Interval.Rigid.Pair.decode_eq
#print axioms Fresh.Interval.Rigid.Pair.reindex
#print axioms Fresh.Interval.Rigid.Pair.node_count
#print axioms Fresh.Interval.Rigid.Pair.table_bound
#print axioms Fresh.Interval.Rigid.Pair.root_built
#print axioms Fresh.Interval.Rigid.Pair.frame_correct
#print axioms Fresh.Interval.Rigid.Pair.depth_pick
#print axioms Fresh.Interval.Rigid.Pair.depth_decode
#print axioms Fresh.Interval.Rigid.Pair.inspect_correct
#print axioms Fresh.Interval.Rigid.Pair.path_exact
#print axioms Fresh.Interval.Rigid.Pair.log_cost
#print axioms Fresh.Interval.Rigid.Pair.path_cost
#print axioms Fresh.Interval.Rigid.Pair.copies_sat
#print axioms Fresh.Interval.Rigid.Pair.forced_tree
#print axioms Fresh.Interval.Rigid.Pair.copies_size
#print axioms Fresh.Interval.Rigid.Pair.forced_leaves
#print axioms Fresh.Interval.Center.feasible_eq
#print axioms Fresh.Interval.Scc.Exports.feasible_eq
#print axioms Fresh.Interval.Scc.Exports.feasible_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.available_feasible

namespace Fresh.Interval.Rigid.Memo.Tests
open Fresh.Refine

private def x := I.hole 0
private def y := I.hole 1
private def cell := I.field "cell"
private def inv : Labels := fun k => k == "cell"
private def plain : Labels := fun _ => false
private def selfLoop : Constraints := [(x,cell x)]
private def wide : Constraints := [(cell x,x)]
private def mixed : Constraints := [(x,.arr (.atom .int) (cell y)),
  (x,.arr (.atom .bool) (cell (.atom .int)))]
private def assignmentAt (v : Labels) (cs : Constraints) (i : Nat) :=
  (solve v cs).map (· i)

#guard (scan plain (graph selfLoop)).values.isNone
#guard (scan inv (graph selfLoop)).values.isNone
#guard (solve plain selfLoop).isNone
#guard assignmentAt plain wide 0 = some .any
#guard assignmentAt inv [(x,.arr x .any)] 0 = some (.arr .any .any)
#guard (run inv (nodes mixed) mixed).rounds = 2
#guard assignmentAt inv mixed 1 = some (.atom .int)
#guard assignmentAt plain mixed 1 = some .any
#guard (solve inv ((.atom .bool,y)::mixed)).isNone
#guard (infer plain ((.atom .bool,y)::mixed)).isSome

private def diamond (depth : Nat) (last : I) : Constraints :=
  (List.range depth).flatMap (fun i =>
    let a := I.hole i
    let b := I.hole (i+1)
    [(a,.arr b b),(.arr b b,a)]) ++ [(.hole depth,last)]

private def firstRoot (v : Labels) (last : I) :=
  let g := graph (diamond 12 last)
  let r := visit v g [] {} (start g x)
  (r.value.isSome,r.store.visits,r.store.table.length)

#guard firstRoot plain (.atom .int) = (true,25,12)
#guard firstRoot plain (cell (.hole 12)) = (false,14,13)
#guard firstRoot inv (cell (.hole 12)) = (false,14,13)

-- All three invariant parameters must share one type. The first
-- witness can still be refined by a subsequent constraint.
private def modes : Center.Declarations := fun _ => .invariant
private def shared : Center.System :=
  [.within 0 [] [.app "cell" (.var 1),.app "cell" (.var 2),.app "cell" (.var 3)],
   .le (.atom .int) (.var 2)]

#guard ((Center.solve modes shared).map (· 1)) = some .any
#guard ((Center.solve modes shared.reverse).map (· 3)) = some .any
#guard ((Center.infer modes shared).bind fun table =>
  (Center.extend modes table [.le (.var 3) (.atom .int)]).map (· 1)) = some (.atom .int)
#guard (Center.infer modes shared).any fun table =>
  (Center.extend modes table [.le (.var 1) (.atom .str)]).isNone
#guard match infer inv mixed, Rigid.infer inv mixed with
  | some a, some b => a.all (b.contains ·) && b.all (a.contains ·)
  | _, _ => false

end Fresh.Interval.Rigid.Memo.Tests

#print axioms Fresh.Interval.Rigid.add_in
#print axioms Fresh.Interval.Rigid.stable_exact
#print axioms Fresh.Interval.Rigid.Memo.expand
#print axioms Fresh.Interval.Rigid.Memo.Full.unique
#print axioms Fresh.Interval.Rigid.Memo.Full.fresh
#print axioms Fresh.Interval.Rigid.Memo.Full.descend
#print axioms Fresh.Interval.Rigid.Memo.Full.walk_eq
#print axioms Fresh.Interval.Rigid.Memo.complete
#print axioms Fresh.Interval.Rigid.Memo.Store.Sound.remember
#print axioms Fresh.Interval.Rigid.Memo.Store.Sound.hit
#print axioms Fresh.Interval.Rigid.Memo.success
#print axioms Fresh.Interval.Rigid.Memo.collect_ok
#print axioms Fresh.Interval.Rigid.Memo.pending
#print axioms Fresh.Interval.Rigid.Memo.finished
#print axioms Fresh.Interval.Rigid.Memo.candidate
#print axioms Fresh.Interval.Rigid.Memo.valid
#print axioms Fresh.Interval.Rigid.Memo.round_exact
#print axioms Fresh.Interval.Rigid.Memo.finish
#print axioms Fresh.Interval.Rigid.Memo.complete_checked
#print axioms Fresh.Interval.Rigid.Memo.sound_checked
#print axioms Fresh.Interval.Rigid.Memo.solve_sound
#print axioms Fresh.Interval.Rigid.Memo.solve_exact
#print axioms Fresh.Interval.Rigid.Memo.rejection
#print axioms Fresh.Interval.Rigid.Memo.table_exact
#print axioms Fresh.Interval.Rigid.Memo.principal
#print axioms Fresh.Interval.Rigid.Memo.visit
#print axioms Fresh.Interval.Rigid.Memo.scan
#print axioms Fresh.Interval.Rigid.Memo.run
#print axioms Fresh.Interval.count_subset
#print axioms Fresh.Interval.nodes_nodup
#print axioms Fresh.Interval.Graph.space_size
#print axioms Fresh.Interval.Graph.hi_length
#print axioms Fresh.Interval.Rigid.Memo.Recorded.push
#print axioms Fresh.Interval.Rigid.Memo.Recorded.pop
#print axioms Fresh.Interval.Rigid.Memo.visit_cost
#print axioms Fresh.Interval.Rigid.Memo.collect_cost
#print axioms Fresh.Interval.Rigid.Memo.scan_bound
#print axioms Fresh.Interval.Rigid.Memo.Bound.charge_scan
#print axioms Fresh.Interval.Rigid.Memo.run_bound
#print axioms Fresh.Interval.Rigid.Memo.bound
#print axioms Fresh.Interval.Rigid.Built.forces
#print axioms Fresh.Interval.Rigid.Memo.Final.root
#print axioms Fresh.Interval.Rigid.Memo.Ready.tags
#print axioms Fresh.Interval.Rigid.Memo.Ready.field_step
#print axioms Fresh.Interval.Rigid.Memo.Ready.fixed_edges
#print axioms Fresh.Interval.Rigid.Memo.Ready.arr_step
#print axioms Fresh.Interval.Rigid.Memo.covers
#print axioms Fresh.Interval.Rigid.Memo.Extends.span
#print axioms Fresh.Interval.Rigid.Memo.Extends.step
#print axioms Fresh.Interval.Rigid.Memo.Full.covered
#print axioms Fresh.Interval.Rigid.Memo.Final.contains
#print axioms Fresh.Interval.Rigid.Memo.reference_kept
#print axioms Fresh.Interval.Rigid.Memo.memo_kept
#print axioms Fresh.Interval.Rigid.Memo.reference_least
#print axioms Fresh.Interval.Rigid.Memo.memo_least
#print axioms Fresh.Interval.Rigid.Memo.agreement
#print axioms Fresh.Interval.Rigid.Memo.transport
#print axioms Fresh.Interval.Rigid.Memo.same_candidate
#print axioms Fresh.Interval.Rigid.Memo.reference_candidate
#print axioms Fresh.Interval.Rigid.Memo.memo_candidate
#print axioms Fresh.Interval.Rigid.Memo.witness_eq
#print axioms Fresh.Interval.Rigid.Memo.solve_eq
#print axioms Fresh.Interval.Rigid.Memo.infer_exact
#print axioms Fresh.Interval.Rigid.Memo.as_reference
#print axioms Fresh.Interval.Rigid.Memo.within_exact
#print axioms Fresh.Interval.Rigid.Memo.add_exact
#print axioms Fresh.Interval.Center.solve_reference
#print axioms Fresh.Interval.Center.extend_reference

#print axioms Fresh.Interval.Center.encode_mono
#print axioms Fresh.Interval.Center.decode_mono
#print axioms Fresh.Interval.Center.encode_exact
#print axioms Fresh.Interval.Center.refl
#print axioms Fresh.Interval.Center.trans
#print axioms Fresh.Interval.Center.antisymm
#print axioms Fresh.Interval.Center.conservative
#print axioms Fresh.Interval.Center.merge_exact
#print axioms Fresh.Interval.Center.share_exact
#print axioms Fresh.Interval.Center.invariant_merge
#print axioms Fresh.Interval.Center.cross
#print axioms Fresh.Interval.Center.point
#print axioms Fresh.Interval.Center.expand_exact
#print axioms Fresh.Interval.Center.compile_exact
#print axioms Fresh.Interval.Center.decode_sound
#print axioms Fresh.Interval.Center.solve_sound
#print axioms Fresh.Interval.Center.solve_exact
#print axioms Fresh.Interval.Center.rejection
#print axioms Fresh.Interval.Center.infer_exact
#print axioms Fresh.Interval.Center.table_exact
#print axioms Fresh.Interval.Center.principal
#print axioms Fresh.Interval.Center.intervals_exact
#print axioms Fresh.Interval.Center.add_exact
#print axioms Fresh.Interval.Center.extend_sound
#print axioms Fresh.Interval.Center.extend_exact
#print axioms Fresh.Interval.Center.app_between
#print axioms Fresh.Interval.Center.arr_between
#print axioms Fresh.Interval.Center.view_exact
#print axioms Fresh.Interval.Center.views_exact
#print axioms Fresh.Interval.Center.reify_lower
#print axioms Fresh.Interval.Center.endpoints_exact
#print axioms Fresh.Interval.Center.bounds_exact
#print axioms Fresh.Interval.Center.inferBounds_exact
#print axioms Fresh.Interval.Center.inferBounds_rejection

namespace Fresh.Interval.LetPoly.Tests
open Named (Term)

private def modes : Center.Declarations
  | "list" => .invariant
  | "sink" => .contravariant
  | _ => .covariant
private def int : Term := .atom .int
private def str : Term := .atom .str
private def listT (x : Term) : Term := .app "list" x
private def boxT (x : Term) : Term := .app "box" x
private def sink (x : Term) : Term := .app "sink" x
private def idFn : Expr := .lam (.var 0)
private def want (t : Term) : Center.System := [.le (.var 0) t]

#guard (infer modes [] (.var 0)).isNone
#guard (infer modes [] (.bind (.var 0) (.lit .int))).isNone
#guard (infer modes [] (.bind (.lam (.app (.lit .int) (.var 0))) (.lit .str))).isNone
#guard (infer modes [] (.bind (.app (.lit .int) (.lit .int)) (.lit .str))).isNone
#guard (solve modes [] (.bind idFn (.lit .str)) (want str)).isSome
-- Self-application admits any → any as the parameter type.
#guard (solve modes [] (.lam (.app (.var 0) (.var 0))) []).isSome
#guard match infer modes [] idFn with
  | some p =>
    (query modes p (want (.arr int int))).isSome &&
    (query modes p (want (.arr str str))).isSome &&
    (query modes p (want (.arr (listT int) (listT .any)))).isNone
  | none => false

-- let f = rhs in consume (f a) (f b)
private def consume (a b : Term) : Formula := term (.arr a (.arr b (.atom .bool)))
private def twice (rhs : Expr) : Expr :=
  .bind rhs (.app (.app (.var 1) (.app (.var 0) (.var 2))) (.app (.var 0) (.var 3)))
private def lists : Bindings :=
  [consume (listT int) (listT str),term (listT int),term (listT str)]

#guard (solve modes lists (twice idFn) (want (.atom .bool))).isSome
#guard (solve modes lists (twice (.app idFn idFn)) []).isNone
#guard (solve modes lists (twice (.lam (.app (.app idFn idFn) (.var 0)))) []).isSome

-- An alias of a value keeps its polymorphism. A lambda parameter,
-- even when rebound by a value let, keeps one type.
#guard (solve modes lists (.bind idFn (.var 0)) (want (.arr (listT int) (listT int)))).isSome
private def aliasBody : Expr :=
  .bind (.var 0) (.app (.app (.var 2) (.app (.var 0) (.var 3))) (.app (.var 0) (.var 4)))
#guard (solve modes lists (.bind idFn aliasBody) []).isSome
#guard (solve modes lists (.bind (.app idFn idFn) aliasBody) []).isNone
#guard (solve modes lists (.lam aliasBody) []).isNone

private def sameLists : Demands :=
  [want (.arr (listT int) (listT int)),want (.arr (listT str) (listT str))]
#guard (checkLet modes [] idFn sameLists).isSome
#guard (checkLet modes [] (.app idFn idFn) sameLists).isNone
#guard (checkLet modes [] (.app idFn idFn) [want (.arr int .any),want (.arr str .any)]).isSome
#guard (checkLet modes [] (.var 0) []).isNone
#guard (checkLet modes [] (.app (.lit .str) idFn) []).isNone
#guard (checkLet modes [] idFn []).isSome

-- β occurs only in a lower endpoint. For each use separately, the
-- environment can solve β ≤ int or β ≤ str. There is no common β.
private def bounded (caps : List Nat) : Formula :=
  signature caps (listT (.var 0))
    [.same 0 1,.within 1 [boxT (.var 7)] [boxT .any]]
private def needInt := want (listT (boxT int))
private def needStr := want (listT (boxT str))
#guard (checkLet modes [bounded []] (.var 0) [needInt,needStr]).isSome
#guard match prepare modes [bounded [7]] (.var 0) with
  | some s => (checkUses modes s [needInt]).isSome && (checkUses modes s [needStr]).isSome &&
    (checkUses modes s [needInt,needStr]).isNone
  | none => false
#guard match solve modes [bounded [7]] (.var 0) needInt with
  | some answer => match answer.env 7,answer.ty with
    | .atom .int,.app "list" (.app "box" (.atom .int)) => true
    | _,_ => false
  | none => false
#guard match infer modes [bounded [7]] (.var 0) with
  | some p => (query modes p (.le str (.var 8) :: needInt)).isNone &&
    (query modes p (.le int (.var 8) :: needInt)).isSome
  | none => false

-- Check the RHS even if the body does not refer to it, with the
-- same outer assignment as the body and the subsequent request.
private def requiresInt := signature [7] .any [.within 7 [int] [int]]
private def ignoreRhs : Expr := .bind (.var 0) (.lit .bool)
#guard (solve modes [requiresInt] ignoreRhs [.within 8 [int] [int]]).isSome
#guard (solve modes [requiresInt] ignoreRhs [.within 8 [str] [str]]).isNone
#guard (checkLet modes [requiresInt] (.var 0) [[.within 8 [str] [str]]]).isNone

-- The two instances may vary the parameter but keep the same
-- external center, even below two constructors and a function type.
private def constantFn : Expr := .lam (.var 1)
private def captured : Bindings := [term (listT (sink (.var 17)))]
private def callAs (a b : Term) := want (.arr a (listT (sink b)))
#guard (checkLet modes captured constantFn [callAs int int,callAs str int]).isSome
#guard (checkLet modes captured constantFn [callAs int int,callAs str str]).isNone
#guard (checkLet modes captured constantFn [callAs int .any,callAs str int]).isNone
#guard (checkLet modes [term (sink int)] (.var 0) [want (sink .any)]).isNone
#guard (checkLet modes [term (sink .any)] (.var 0) [want (sink int)]).isSome
#guard (checkLet modes [term (listT (boxT int))] (.var 0) [want (listT (boxT .any))]).isNone

end Fresh.Interval.LetPoly.Tests

#print axioms Fresh.Interval.LetPoly.rename_exact
#print axioms Fresh.Interval.LetPoly.move_exact
#print axioms Fresh.Interval.LetPoly.weave_outer
#print axioms Fresh.Interval.LetPoly.weave_inner
#print axioms Fresh.Interval.LetPoly.slots
#print axioms Fresh.Interval.LetPoly.unpack
#print axioms Fresh.Interval.LetPoly.Formula.free_exact
#print axioms Fresh.Interval.LetPoly.Formula.pull_exact
#print axioms Fresh.Interval.LetPoly.Formula.both_exact
#print axioms Fresh.Interval.LetPoly.Formula.hide_exact
#print axioms Fresh.Interval.LetPoly.weaken
#print axioms Fresh.Interval.LetPoly.value_let
#print axioms Fresh.Interval.LetPoly.computed_let
#print axioms Fresh.Interval.LetPoly.shift_exact
#print axioms Fresh.Interval.LetPoly.enter_exact
#print axioms Fresh.Interval.LetPoly.term_exact
#print axioms Fresh.Interval.LetPoly.signature_exact
#print axioms Fresh.Interval.LetPoly.atTerm_exact
#print axioms Fresh.Interval.LetPoly.reject_exact
#print axioms Fresh.Interval.LetPoly.publish_exact
#print axioms Fresh.Interval.LetPoly.generalize_exact
#print axioms Fresh.Interval.LetPoly.generalize_rejection
#print axioms Fresh.Interval.LetPoly.save_exact
#print axioms Fresh.Interval.LetPoly.use_exact
#print axioms Fresh.Interval.LetPoly.lookup_exact
#print axioms Fresh.Interval.LetPoly.lambda_exact
#print axioms Fresh.Interval.LetPoly.applyFn_exact
#print axioms Fresh.Interval.LetPoly.valueLet_exact
#print axioms Fresh.Interval.LetPoly.monoLet_exact
#print axioms Fresh.Interval.LetPoly.generate_exact
#print axioms Fresh.Interval.LetPoly.read_exact
#print axioms Fresh.Interval.LetPoly.split_sat
#print axioms Fresh.Interval.LetPoly.infer_exact
#print axioms Fresh.Interval.LetPoly.rejection
#print axioms Fresh.Interval.LetPoly.principal
#print axioms Fresh.Interval.LetPoly.intervals
#print axioms Fresh.Interval.LetPoly.solve_sound
#print axioms Fresh.Interval.LetPoly.solve_exact
#print axioms Fresh.Interval.LetPoly.solve_rejection
#print axioms Fresh.Interval.LetPoly.query_sound
#print axioms Fresh.Interval.LetPoly.query_exact
#print axioms Fresh.Interval.LetPoly.batch_exact
#print axioms Fresh.Interval.LetPoly.uses_sound
#print axioms Fresh.Interval.LetPoly.uses_exact
#print axioms Fresh.Interval.LetPoly.checkLet_sound
#print axioms Fresh.Interval.LetPoly.checkLet_exact
#print axioms Fresh.Interval.LetPoly.context_exact
#print axioms Fresh.Interval.LetPoly.source_principal
#print axioms Fresh.Interval.LetPoly.source_rejection
#print axioms Fresh.Interval.LetPoly.source_solve
#print axioms Fresh.Interval.LetPoly.source_let
#print axioms Fresh.Interval.LetPoly.identity
#print axioms Fresh.Interval.LetPoly.constant

namespace Fresh.Interval.Method.Tests
open Named (Term)

def modes : Center.Declarations
  | "list" => .invariant
  | "sink" => .contravariant
  | _ => .covariant

def int : Term := .atom .int
def str : Term := .atom .str
def listT (a : Term) : Term := .app "list" a
def boxT (a : Term) : Term := .app "box" a

-- The consumer comes first. The return of wrap supplies the head for get.
-- The return of get also depends on the original caller via the copy edge.
def get : Site := ⟨0,2,"get"⟩
def wrap : Site := ⟨2,1,"wrap"⟩
def loop : Block := {
  variance := modes
  base := [.within 1 [boxT (.var 10)] [],.within 3 [listT (.var 10)] [],.same 4 10]
  copies := [(4,0)]
  sites := [get,wrap]
  members := [⟨"box","wrap",3⟩,⟨"list","get",4⟩]
  payload := fun _ => .var 10
}
def middle := (2,3) :: loop.ordinary
def complete := (0,4) :: middle
def fn : Binding := ⟨0,.var 10,[]⟩
#guard !Block.sees (loop.round loop.ordinary) 2 "list"
#guard loop.nextEdges loop.ordinary == [(2,3)]
#guard Block.sees (loop.round middle) 2 "list"
#guard !Components.same middle 0 4
#guard (loop.exportAt middle fn).isNone
#guard Components.same loop.dependencies 0 4
#guard loop.canClose complete
#guard loop.settle loop.ordinary == complete
#guard loop.pending complete == []
#guard !loop.canClose ((0,4) :: loop.ordinary)
#guard match loop.exportAt complete fn with
  | some x => Block.links x.plan == [(0,4),(2,3)]
  | none => false
#guard ({loop with sites := [wrap,get]} : Block).canClose complete
#guard ({loop with base := []} : Block).pick wrap == none

-- Both calls share the saved plan. Only the captured version shares its argument.
def ctx : List LetPoly.Entry := [.fixed (.arr int (.arr str (.atom .bool)))]
def calls : LetPoly.Expr :=
  .app (.app (.var 1) (.app (.var 0) (.lit .int))) (.app (.var 0) (.lit .str))
#guard (loop.inferLet fn ctx calls).isSome
#guard (loop.inferLet {fn with captured := [10]} ctx calls).isNone
#guard match loop.infer fn with
  | some x => (x.check modes ctx calls [.within 0 [] [.atom .bool]]).isSome
  | none => false

-- One terminal dot. An upper bound alone leaves the receiver unknown.
def size : Member := ⟨"list","size",2⟩
def query (cs : Center.System) (roles : List Nat) (ms : List Member := [size]) : Query := {
  group := ⟨modes,.within 2 [int] [int] :: cs,[],[],ms,fun _ => .var 10⟩
  receiver := ⟨1,.var 1,[]⟩
  caller := 0
  key := "size"
  scope := ⟨fun _ => roles,fun _ _ => .str⟩
}
def knownList : Center.System := [.within 1 [listT int] [listT int]]
def deferred := query [.le (.var 1) (listT (.var 10))] [7,7]
#guard deferred.select == some (.role 7 .str)
#guard (query [] []).select == some (.field "size")
#guard (query [] [7,8]).select == none
#guard (query knownList [7,8]).select == some (.member size)
#guard (query knownList [7] [size,size]).freeze.isSome
#guard (query knownList [7] [size,{size with target := 3}]).select == none
#guard (query [.le (boxT (listT int)) (.var 1)] []).select == none
#guard (query [.le (listT (.var 1)) (listT (listT int))] []).select == some (.member size)
#guard (query [.le (.app "sink" (.var 1)) (.app "sink" (listT int))] []).select ==
  some (.member size)
-- The common predecessor must agree with both invariant upper bounds.
#guard (query [.within 8 [] [listT (.var 1),listT (listT int)]] []).select == some (.member size)
def bad : Query :=
  let q := query knownList [7]
  {q with group := {q.group with payload := fun _ => str}}
#guard bad.select == some (.member size)
#guard bad.freeze.isNone

def receiver : Named.Value := .app "list" (.atom .int)
def useAtList (q : Query) (ids : List Nat) (u : Named.Value) : Option Answer :=
  let ev : Evidence := ⟨fun i _ => if i = 7 then ids else [],fun _ _ => some (.atom .bool)⟩
  q.freeze.bind fun x => x.run modes ev (fun _ => .any) receiver u

-- A list has its own size, but specializing a role never changes the choice.
#guard match useAtList deferred [42,42] receiver with
  | some ⟨.atom .str,some 42⟩ => true
  | _ => false
#guard (useAtList deferred [] receiver).isNone
#guard (useAtList deferred [42,43] receiver).isNone
#guard (useAtList deferred [42] (.atom .int)).isNone
#guard match useAtList (query knownList [7]) [] (.atom .int) with
  | some ⟨.atom .int,none⟩ => true
  | _ => false

#guard match useAtList (query [] []) [42] receiver with
  | some ⟨.atom .bool,none⟩ => true
  | _ => false

-- Exact specialization must preserve captured centers inside the bounds.
def capped : Query := {deferred with receiver := {deferred.receiver with captured := [10]}}
def withCapture (cap : Named.Value) : Bool :=
  let ev : Evidence := ⟨fun _ _ => [42],fun _ _ => none⟩
  (capped.freeze.bind fun x => x.run modes ev (fun _ => cap) receiver receiver).isSome
#guard withCapture (.atom .int)
#guard !withCapture (.atom .str)

end Fresh.Interval.Method.Tests

#print axioms Fresh.Interval.Rigid.decreases
#print axioms Fresh.Interval.LetPoly.specialize_exact
#print axioms Fresh.Interval.LetPoly.admits_exact
#print axioms Fresh.Interval.Policy.nodes_mono
#print axioms Fresh.Interval.Policy.nodes_append
#print axioms Fresh.Interval.Policy.nodes_sat
#print axioms Fresh.Interval.Policy.close_sat
#print axioms Fresh.Interval.Policy.least_sat
#print axioms Fresh.Interval.Policy.fixed
#print axioms Fresh.Interval.Policy.least
#print axioms Fresh.Interval.Method.Block.sees_exact
#print axioms Fresh.Interval.Method.Block.possible_exact
#print axioms Fresh.Interval.Method.Block.agreements_exact
#print axioms Fresh.Interval.Method.Block.emit_mono
#print axioms Fresh.Interval.Method.Block.emit_bounded
#print axioms Fresh.Interval.Method.Block.closed
#print axioms Fresh.Interval.Method.Block.least
#print axioms Fresh.Interval.Method.Block.head_exact
#print axioms Fresh.Interval.Method.Block.candidates_exact
#print axioms Fresh.Interval.Method.Block.pick_exact
#print axioms Fresh.Interval.Method.Block.route_exact
#print axioms Fresh.Interval.Method.Block.ready_exact
#print axioms Fresh.Interval.Method.Block.Ready.chosen
#print axioms Fresh.Interval.Method.Block.resolved
#print axioms Fresh.Interval.Method.Block.initial_exact
#print axioms Fresh.Interval.Method.Block.obligations_exact
#print axioms Fresh.Interval.Method.Block.problem_exact
#print axioms Fresh.Interval.Method.Block.discovery_sound
#print axioms Fresh.Interval.Method.Block.lower_sound
#print axioms Fresh.Interval.Method.Block.fixed_member
#print axioms Fresh.Interval.Method.Block.dependencies_exact
#print axioms Fresh.Interval.Method.Block.gated_exact
#print axioms Fresh.Interval.Method.Block.gated_sub
#print axioms Fresh.Interval.Method.Block.gated_mono
#print axioms Fresh.Interval.Method.Block.round_sound
#print axioms Fresh.Interval.Method.Block.round_mono
#print axioms Fresh.Interval.Method.Block.round_complete
#print axioms Fresh.Interval.Method.Block.possible_fixed
#print axioms Fresh.Interval.Method.Block.routes_fixed
#print axioms Fresh.Interval.Method.Block.next_sound
#print axioms Fresh.Interval.Method.Block.canClose_exact
#print axioms Fresh.Interval.Method.Block.stays_ready
#print axioms Fresh.Interval.Method.Block.at_eq
#print axioms Fresh.Interval.Method.Block.stable_export
#print axioms Fresh.Interval.Method.Block.export_ready
#print axioms Fresh.Interval.Method.Block.export_data
#print axioms Fresh.Interval.Method.Block.raw_exact
#print axioms Fresh.Interval.Method.Block.export_exact
#print axioms Fresh.Interval.Method.Block.principal_at
#print axioms Fresh.Interval.Method.Block.principal
#print axioms Fresh.Interval.Method.Block.accepted
#print axioms Fresh.Interval.Method.Block.rejection
#print axioms Fresh.Interval.Method.Block.frozen
#print axioms Fresh.Interval.Method.Block.paths
#print axioms Fresh.Interval.Method.Block.component_exact
#print axioms Fresh.Interval.Method.Block.installed
#print axioms Fresh.Interval.Method.Block.waiting
#print axioms Fresh.Interval.Method.Block.method_cycle
#print axioms Fresh.Interval.Method.Block.component_fixed
#print axioms Fresh.Interval.Method.Block.pending_exact
#print axioms Fresh.Interval.Method.Block.step_decreases
#print axioms Fresh.Interval.Method.Block.settled
#print axioms Fresh.Interval.Method.Block.Schedule.bounds
#print axioms Fresh.Interval.Method.Block.Schedule.complete
#print axioms Fresh.Interval.Method.Block.Schedule.components
#print axioms Fresh.Interval.Method.Block.Schedule.result
#print axioms Fresh.Interval.Method.Block.settle_exact
#print axioms Fresh.Interval.Method.Block.body_exact
#print axioms Fresh.Interval.Method.Block.let_principal
#print axioms Fresh.Interval.Method.Block.let_rejection
#print axioms Fresh.Interval.Method.Block.check_sound
#print axioms Fresh.Interval.Method.Block.check_exact
#print axioms Fresh.Interval.Method.Query.unknown_exact
#print axioms Fresh.Interval.Method.Query.no_member
#print axioms Fresh.Interval.Method.Query.select_exact
#print axioms Fresh.Interval.Method.Query.freeze_exact
#print axioms Fresh.Interval.Method.Query.principal
#print axioms Fresh.Interval.Method.Evidence.resolve_exact
#print axioms Fresh.Interval.Method.Frozen.run_exact
#print axioms Fresh.Interval.Method.Frozen.missing_impl
#print axioms Fresh.Interval.Method.Query.terminal_exact
#print axioms Fresh.Interval.Method.Query.member_installed

namespace Fresh.Interval.Scc.Tests
open Named (Term)
def modes : Center.Declarations
  | "list" => .invariant
  | _ => .covariant
def int : Term := .atom .int
def str : Term := .atom .str
def listT (a : Term) : Term := .app "list" a

-- SCC {0,1} exports the identity. SCC {2} calls it at two types.
-- Declaration order is deliberately unrelated to dependency order.
def poly : Program := {
  variance := modes
  names := [2,0,1]
  captured := []
  arg := fun _ => .var 10
  bounds := fun i => if i = 0 then [.same 0 10] else []
  calls := [⟨0,1,.var 10,.var 0⟩,⟨1,0,.var 10,.var 1⟩,
            ⟨2,0,int,int⟩,⟨2,1,str,str⟩,⟨2,0,.var 10,.var 2⟩]
}
def recUse := {poly with calls := ⟨1,2,.var 10,.var 1⟩ :: poly.calls}
#guard poly.schedule.map Frame.ids == [[2],[0,1]]
#guard poly.infer.isSome
#guard (poly.solve [(2,.arr int int),(2,.arr str str)]).isSome
#guard (poly.solve [(2,.arr int str)]).isNone
#guard ({poly with captured := [10]} : Program).infer.isNone
#guard recUse.schedule.length == 1
#guard recUse.infer.isNone
#guard ({poly with calls := ⟨2,7,int,int⟩ :: poly.calls} : Program).infer.isNone
#guard (poly.solve [(7,.any)]).isNone

-- Independent components must agree on shared constraints even with no uses.
def siblings : Program := {
  variance := modes
  names := [0,1]
  captured := [9]
  arg := fun _ => .any
  bounds := fun i => [.le (listT (.var 9)) (listT (if i = 0 then int else str))]
  calls := []
}
#guard siblings.infer.isNone
#guard ({siblings with captured := []} : Program).infer.isSome
#guard ({siblings with names := []} : Program).infer.isSome
#guard ({siblings with names := [0],bounds := fun _ => [.le int str]} : Program).infer.isNone

end Fresh.Interval.Scc.Tests

namespace Fresh.Interval.Scc.Demo
open _root_.Fresh.Interval.Scc.Tests (modes int str listT)

-- main(x) = make(x).get. The get body calls main again.
-- The client 3 calls main twice, at int and str respectively.
def get : Dot := ⟨⟨0,1,"get"⟩,.var 10,.var 11⟩
def linked : Group := {
  variance := modes
  names := [3,0,2,1]
  captured := []
  param := fun i => if i = 2 then .method "list" "get" (.var 10) else .plain (.var 10)
  bounds := fun i => match i with
    | 1 => [.le (listT (.var 10)) (.var 1)]
    | 2 => [.same 2 10]
    | _ => []
  calls := [⟨2,0,.var 10⟩,⟨3,0,int⟩,⟨3,0,str⟩]
  dots := [get]
}

#guard !Components.same linked.block.ordinary 0 2
#guard (linked.inferAt linked.block.ordinary).isNone
#guard match linked.resolve with
  | some plan => (linked.program plan).schedule.map Frame.ids == [[3],[0,2],[1]]
  | none => false
#guard linked.infer.isSome
#guard (linked.solve [(0,.arr int int),(0,.arr str str)]).isSome
#guard (linked.solve [(0,.arr int str)]).isNone

-- One client body uses two independent instances. The two arrows are
-- checked against the same external capture assignment.
def twice : LetPoly.Expr :=
  .bind (.app (.var 1) (.lit .int)) (.app (.var 2) (.lit .str))
#guard (linked.inferBody twice).isSome
#guard (linked.inferBody (.var 4)).isNone

-- An imported method, instead of a recursive method. Two applications
-- of make and get have separate intermediate centers and payloads.
def wide : Group := {linked with
  names := [0,2,1]
  calls := []
  dots := [⟨get.site,int,.var 11⟩,⟨get.site,str,.var 12⟩]}
-- Bare int and str arguments admit a common input any.
#guard ({wide with captured := [10]} : Group).infer.isSome

-- Invariant inputs pin the parameter of make to int and str respectively.
def separate : Group := {wide with
  param := fun i => if i = 1 then .plain (listT (.var 10)) else wide.param i
  dots := [⟨get.site,listT int,.var 11⟩,⟨get.site,listT str,.var 12⟩]}
#guard match separate.resolve with
  | some plan => (separate.program plan).schedule.length == 3
  | none => false
#guard separate.infer.isSome
#guard ({separate with captured := [10]} : Group).infer.isNone
#guard ({separate with dots := [⟨get.site,listT int,.var 11⟩,⟨get.site,listT str,.var 11⟩]} : Group).infer.isNone

-- A producer with only an upper bound cannot borrow a lower bound
-- from an unrelated component whose private center has the same number.
def unknown : Group := {linked with bounds := fun i => match i with
  | 1 => [.le (.var 1) (listT int)]
  | 3 => [.le (listT int) (.var 1)]
  | _ => []}
#guard unknown.resolve.isNone
#guard unknown.infer.isNone
#guard ({linked with names := [0,1,2,3,4], param := fun i =>
  if i = 4 then .method "list" "get" int else linked.param i} : Group).resolve.isNone

end Fresh.Interval.Scc.Demo

#print axioms Fresh.Interval.Scc.Program.closed_exact
#print axioms Fresh.Interval.Scc.Program.members_exact
#print axioms Fresh.Interval.Scc.Program.self
#print axioms Fresh.Interval.Scc.Program.same_members
#print axioms Fresh.Interval.Scc.Program.same_rank
#print axioms Fresh.Interval.Scc.Program.earlier
#print axioms Fresh.Interval.Scc.Program.ordered
#print axioms Fresh.Interval.Scc.Program.declared
#print axioms Fresh.Interval.Scc.Program.captured_eq
#print axioms Fresh.Interval.Scc.Program.higher
#print axioms Fresh.Interval.Scc.project_exact
#print axioms Fresh.Interval.Scc.conjoin_exact
#print axioms Fresh.Interval.Scc.demand_exact
#print axioms Fresh.Interval.Scc.Program.exact_instance
#print axioms Fresh.Interval.Scc.Program.call_exact
#print axioms Fresh.Interval.Scc.Program.build_exact
#print axioms Fresh.Interval.Scc.Program.frame_exact
#print axioms Fresh.Interval.Scc.Program.Built.exact
#print axioms Fresh.Interval.Scc.Program.Built.whole
#print axioms Fresh.Interval.Scc.Program.Built.once
#print axioms Fresh.Interval.Scc.Program.scheduled
#print axioms Fresh.Interval.Scc.Program.schedule_once
#print axioms Fresh.Interval.Scc.Program.read_exact
#print axioms Fresh.Interval.Scc.Exports.sound
#print axioms Fresh.Interval.Scc.Exports.solve_exact
#print axioms Fresh.Interval.Scc.Program.required_exact
#print axioms Fresh.Interval.Scc.Program.infer_exact
#print axioms Fresh.Interval.Scc.Program.rejection
#print axioms Fresh.Interval.Scc.Program.instance_exact
#print axioms Fresh.Interval.Scc.Program.query_exact
#print axioms Fresh.Interval.Scc.Program.principal
#print axioms Fresh.Interval.Scc.Program.solve_sound
#print axioms Fresh.Interval.Scc.Program.solve_exact
#print axioms Fresh.Interval.Scc.Group.heads_exact
#print axioms Fresh.Interval.Scc.Group.pickAll_exact
#print axioms Fresh.Interval.Scc.Group.Selected.sites
#print axioms Fresh.Interval.Scc.Group.Selected.chosen
#print axioms Fresh.Interval.Scc.Group.Selected.ready
#print axioms Fresh.Interval.Scc.Group.Selected.owner
#print axioms Fresh.Interval.Scc.Group.resolveAt_exact
#print axioms Fresh.Interval.Scc.Group.resolve_exact
#print axioms Fresh.Interval.Scc.Group.Selected.cover
#print axioms Fresh.Interval.Scc.Group.Selected.graph
#print axioms Fresh.Interval.Scc.Group.Selected.paths
#print axioms Fresh.Interval.Scc.Group.components
#print axioms Fresh.Interval.Scc.Group.inferAt_exact
#print axioms Fresh.Interval.Scc.Group.infer_exact
#print axioms Fresh.Interval.Scc.Group.stable
#print axioms Fresh.Interval.Scc.Group.principal_at
#print axioms Fresh.Interval.Scc.Group.principal
#print axioms Fresh.Interval.Scc.Group.rejection
#print axioms Fresh.Interval.Scc.Group.solve_sound
#print axioms Fresh.Interval.Scc.Group.solve_exact
#print axioms Fresh.Interval.Scc.Program.arguments
#print axioms Fresh.Interval.Scc.Group.Selected.receiver
#print axioms Fresh.Interval.Scc.Group.frozen
#print axioms Fresh.Interval.Scc.Program.body_exact
#print axioms Fresh.Interval.Scc.Group.body_principal
#print axioms Fresh.Interval.Scc.Group.body_rejection

namespace Fresh.Interval.Scc.Online.Tests
open Named (Term)
def int : Term := .atom .int
def str : Term := .atom .str
def listT (a : Term) : Term := .app "list" a
def boxT (a : Term) : Term := .app "box" a
def wrap : Dot := ⟨⟨0,1,"wrap"⟩,listT int,.var 10⟩
def get : Dot := ⟨⟨3,0,"get"⟩,.any,.var 11⟩

def chain : Group := {
  variance := fun _ => .invariant
  names := [3,0,1,2,4]
  captured := []
  param := fun
    | 1 => .plain (.var 9)
    | 2 => .method "list" "wrap" (.var 9)
    | 4 => .method "box" "get" (.var 9)
    | _ => .plain .any
  bounds := fun
    | 1 => [.same 1 9]
    | 2 => [.le (boxT (.var 9)) (.var 2)]
    | 4 => [.same 4 9]
    | _ => []
  calls := [⟨4,3,.any⟩]
  dots := [get,wrap]
}
def initial := stage chain []
def startCache := initial.warm chain.dots []
def first := scan (pick initial chain.dots chain.registry startCache) chain.dots
def middle := stage chain first.chosen
def midCache := middle.warm first.pending startCache
def second := scan (pick middle first.pending chain.registry midCache) first.pending
def lastStage := stage chain (first.chosen ++ second.chosen)

-- Direct head propagation does not see through a polymorphic identity.
#guard chain.resolve.isNone
#guard (fetch startCache 1).isSome
#guard (fetch startCache 2).isSome
#guard (fetch startCache 0).isNone
#guard (fetch startCache 3).isNone
#guard (fetch startCache 4).isNone
#guard first.chosen.map (·.2.target) == [2]
#guard first.pending.map (·.site.caller) == [3]
#guard (fetch midCache 0).isSome
#guard (fetch midCache 4).isNone
#guard second.chosen.map (·.2.target) == [4]
#guard second.pending.isEmpty
#guard !Components.same middle.graph 3 4
#guard Components.same lastStage.graph 3 4
#guard match infer chain with
  | some x => x.plan.map (·.2.target) == [2,4]
  | none => false
#guard (solve chain [(3,.arr .any int)]).isSome
#guard (solve chain [(3,.arr .any str)]).isNone

-- Two calls to the same producer, from the same declaration and with
-- the same name, need different members. They are distinguished by
-- occurrence, not by the (caller, producer, name) triple.
def sizeList : Dot := ⟨⟨0,1,"size"⟩,listT int,.var 10⟩
def sizeBox : Dot := ⟨sizeList.site,boxT str,.var 11⟩
def pair : Group := {chain with
  names := [0,1,2,4]
  param := fun
    | 1 => .plain (.var 9)
    | 2 => .method "list" "size" (.var 9)
    | 4 => .method "box" "size" (.var 9)
    | _ => .plain .any
  bounds := fun i => if i = 1 then [.same 1 9] else [.within i [int] [int]]
  calls := []
  dots := [sizeList,sizeBox]}
#guard match infer pair with
  | some x => x.plan.map (·.2.target) == [2,4]
  | none => false
#guard match infer {pair with dots := [sizeBox,sizeList]} with
  | some x => x.plan.map (·.2.target) == [4,2]
  | none => false
#guard (infer {pair with captured := [9]}).isNone
#guard (infer {pair with dots := [sizeList,{sizeBox with receiver := .var 10}]}).isNone
#guard (inferBody pair (.app (.var 0) (.lit .int))).isSome
#guard (inferBody pair (.var 4)).isNone

-- An explicit lower bound in the caller supplies the missing head.
-- An upper bound alone does not authorize dispatch.
def viaArg (bs : Center.System) : Group := {pair with
  dots := [{sizeList with arg := .var 8}]
  bounds := fun i => if i = 0 then bs else pair.bounds i}
#guard (infer (viaArg [.le (listT int) (.var 8)])).isSome
#guard (infer (viaArg [.le (.var 8) (listT int)])).isNone
#guard (infer (viaArg [])).isNone
def ambiguous : Group := {pair with
  names := [0,1,2,3,4]
  param := fun i => if i = 3 then .method "list" "size" int else pair.param i}
#guard (infer ambiguous).isNone
#guard (infer {pair with names := [0,2,4]}).isNone
#guard (infer {pair with dots := [],bounds := fun _ => [.le int str]}).isNone
#guard (infer {pair with names := [],dots := []}).isSome

def opening (g : Group) :=
  let p := stage g []
  scan (pick p g.dots g.registry (p.warm g.dots [])) g.dots

#guard (opening (viaArg [])).chosen.isEmpty
#guard (opening (viaArg [.le (.var 8) (listT int)])).chosen.isEmpty
#guard (opening ambiguous).pending.map (·.site.caller) == [0]
-- Selection is by head. A payload mismatch then fails validation.
def badPayload : Group := {pair with
  dots := [sizeList]
  param := fun i => if i = 2 then .method "list" "size" str else pair.param i}
#guard (opening badPayload).chosen.map (·.2.target) == [2]
#guard (infer badPayload).isNone

-- Before resolving size, the producer already calls its caller.
-- No table exists for this mutually recursive pair at probe time.
def localCycle : Group := {pair with
  dots := [sizeList]
  calls := [⟨1,0,.any⟩]
  bounds := fun i => if i = 1 then [.le (listT int) (.var 1)] else []}
#guard (fetch ((stage localCycle []).warm localCycle.dots []) 1).isNone
#guard (opening localCycle).chosen.map (·.2.target) == [2]

end Fresh.Interval.Scc.Online.Tests

#print axioms Fresh.Interval.Scc.Group.registered
#print axioms Fresh.Interval.Scc.Group.receiver_of_method
#print axioms Fresh.Interval.Scc.known_cons
#print axioms Fresh.Interval.Scc.Program.Built.origin
#print axioms Fresh.Interval.Scc.Program.Built.unique
#print axioms Fresh.Interval.Scc.Program.Built.declared
#print axioms Fresh.Interval.Scc.Program.Built.edge
#print axioms Fresh.Interval.Scc.Program.Built.canonical
#print axioms Fresh.Interval.Scc.Program.subgraph
#print axioms Fresh.Interval.Scc.Program.Built.path
#print axioms Fresh.Interval.Scc.Program.Built.members_fixed
#print axioms Fresh.Interval.Scc.Program.Built.extend
#print axioms Fresh.Interval.Scc.Program.safe_exact
#print axioms Fresh.Interval.Scc.Program.Safe.down
#print axioms Fresh.Interval.Scc.Program.Ready.exact
#print axioms Fresh.Interval.Scc.Program.warm_exact
#print axioms Fresh.Interval.Scc.Program.visible_exact
#print axioms Fresh.Interval.Scc.Program.Ready.same_view
#print axioms Fresh.Interval.Scc.Program.Ready.call
#print axioms Fresh.Interval.Scc.Program.view_exact
#print axioms Fresh.Interval.Scc.Program.receiver_exact
#print axioms Fresh.Interval.Scc.Program.head_sound
#print axioms Fresh.Interval.Scc.Online.pick_exact
#print axioms Fresh.Interval.Scc.Online.Choice.sound
#print axioms Fresh.Interval.Scc.Online.scan_count
#print axioms Fresh.Interval.Scc.Online.progress
#print axioms Fresh.Interval.Scc.Online.scan_exact
#print axioms Fresh.Interval.Scc.Online.Round.partition
#print axioms Fresh.Interval.Scc.Online.Round.selected
#print axioms Fresh.Interval.Scc.Online.Round.waiting
#print axioms Fresh.Interval.Scc.Program.Ready.publish
#print axioms Fresh.Interval.Scc.Program.Ready.finish
#print axioms Fresh.Interval.Scc.Online.append_stage
#print axioms Fresh.Interval.Scc.Online.Round.fresh
#print axioms Fresh.Interval.Scc.Online.Round.clean
#print axioms Fresh.Interval.Scc.Online.Round.advance
#print axioms Fresh.Interval.Scc.Online.Round.owner
#print axioms Fresh.Interval.Scc.Online.run_sound
#print axioms Fresh.Interval.Scc.Online.run_complete
#print axioms Fresh.Interval.Scc.Online.infer_exact
#print axioms Fresh.Interval.Scc.Online.Resolves.closed
#print axioms Fresh.Interval.Scc.Online.Resolves.extension
#print axioms Fresh.Interval.Scc.Online.Resolves.sites
#print axioms Fresh.Interval.Scc.Online.Resolves.unique
#print axioms Fresh.Interval.Scc.Online.Resolves.owner
#print axioms Fresh.Interval.Scc.Online.Resolves.calls
#print axioms Fresh.Interval.Scc.Online.Resolves.unchanged
#print axioms Fresh.Interval.Scc.Online.Resolves.paths
#print axioms Fresh.Interval.Scc.Online.Resolves.inside
#print axioms Fresh.Interval.Scc.Online.Resolves.typing
#print axioms Fresh.Interval.Scc.Online.Resolves.instance_eq
#print axioms Fresh.Interval.Scc.Online.Resolves.valid
#print axioms Fresh.Interval.Scc.Online.Resolves.meets
#print axioms Fresh.Interval.Scc.Online.Resolves.body
#print axioms Fresh.Interval.Scc.Program.Built.preserve
#print axioms Fresh.Interval.Scc.Program.Ready.preview
#print axioms Fresh.Interval.Scc.Online.Choice.future
#print axioms Fresh.Interval.Scc.Online.Resolves.receiver
#print axioms Fresh.Interval.Scc.Online.frozen
#print axioms Fresh.Interval.Scc.Online.Resolves.accept
#print axioms Fresh.Interval.Scc.Online.rejection
#print axioms Fresh.Interval.Scc.Online.instance_exact
#print axioms Fresh.Interval.Scc.Online.query_exact
#print axioms Fresh.Interval.Scc.Online.principal
#print axioms Fresh.Interval.Scc.Online.solve_sound
#print axioms Fresh.Interval.Scc.Online.solve_exact
#print axioms Fresh.Interval.Scc.Online.body_exact
#print axioms Fresh.Interval.Scc.Online.body_principal
#print axioms Fresh.Interval.Scc.Online.body_rejection

namespace Fresh.Interval.Scc.Constrained.Tests
open Named (Term Value)
open Online.Tests (int str boxT)

def scope (ids : List Nat) : Scopes := fun _ =>
  ⟨fun k => if k = "size" then ids else [],fun _ _ => .int⟩
def roles := scope [7,7]
def fields := scope []
def ambiguous := scope [7,8]

def dot : Dot := ⟨⟨0,1,"size"⟩,.var 8,.var 8⟩
-- f(x) = id(x).size, with a box.size also in the registry.
def group : Group := {
  variance := fun _ => .invariant
  names := [0,1,2]
  captured := []
  param := fun
    | 1 => .plain (.var 9)
    | 2 => .method "box" "size" (.var 9)
    | _ => .plain (.var 8)
  bounds := fun
    | 1 => [.same 1 9]
    | 2 => [.within 2 [str] [str]]
    | _ => []
  calls := []
  dots := [dot]
}

def box : Value := .app "box" (.atom .int)
def table (impls : List Nat) (field : Option Value) : Catalog :=
  .plain [box] ⟨fun i _ => if i = 7 then impls else [],fun _ k => if k = "size" then field else none⟩
def good := table [3,3] none
def collision := table [] (some (.atom .int))
def empty : Catalog := .plain [] ⟨fun _ _ => [],fun _ _ => none⟩
def req (i : Nat) (cat : Catalog) (out : Term := int) : Request := ⟨i,.arr (boxT int) out,cat⟩
def acts (g : Group) (sc : Scopes) :=
  (infer g sc).map fun x => x.selection.guards.map Guard.action
def targets (g : Group) (sc : Scopes) :=
  (infer g sc).map fun x => x.selection.plan.map (·.2.target)

#guard (Online.infer group).isNone
#guard acts group roles == some [.role 7 .int]
#guard acts group fields == some [.field "size"]
#guard (infer group ambiguous).isNone
#guard (solve group roles []).isSome
#guard (solve group roles [req 0 good]).isSome
#guard (solve group roles [req 0 good str]).isNone
#guard (solve group roles [req 0 collision]).isNone
#guard (solve group roles [req 0 (table [3,4] (some (.atom .int)))]).isNone
#guard (solve group fields [req 0 collision]).isSome
#guard (solve group fields [req 0 collision str]).isNone
#guard (solve group fields [req 0 good]).isNone
#guard (solve group fields [req 0 (table [] (some (.atom .str))) str]).isSome
#guard (solve group roles [req 1 empty (boxT int)]).isSome
#guard (solve group roles [req 5 good]).isNone
#guard (solve group roles [req 0 good,req 0 collision]).isNone
#guard match infer group roles with
  | some x =>
    let ty := Named.Tree.arr box (.atom .int)
    (x.get 0).admits x.variance good (fun _ => .any) ty &&
      !(x.get 0).admits x.variance collision (fun _ => .any) ty
  | none => false

-- Known receiver, ambiguous nominal providers, and ordinary online rounds.
def direct : Group := {group with dots := [{dot with arg := boxT int,receiver := .var 10}]}
#guard targets direct ambiguous == some [2]
#guard (solve direct roles [req 0 empty str]).isSome
#guard (infer {direct with names := [0,1]} fields).isNone
#guard acts {direct with names := [0,1]} roles == some [.role 7 .int]
#guard (infer Online.Tests.ambiguous roles).isNone
#guard targets Online.Tests.chain roles == some [2,4]
#guard (infer {group with names := [0,2]} roles).isNone
#guard (infer {group with bounds := fun i =>
  if i = 2 then [.le int str] else group.bounds i} roles).isNone
#guard (infer {group with bounds := fun i =>
  if i = 0 then [.le (.var 0) str] else group.bounds i} roles).isNone
#guard acts {group with dots := [dot,dot]} roles == some [.role 7 .int,.role 7 .int]

-- The first dot in source order has to wait for the second one.
-- After the field constraint is frozen, 0 exports a box lower bound.
def cascade : Group := {group with
  names := [3,0,1,2]
  bounds := fun i => if i = 0 then [.le (boxT int) (.var 0)] else group.bounds i
  dots := [⟨⟨3,0,"size"⟩,.var 8,.var 10⟩,{dot with site := ⟨0,1,"payload"⟩}]}
def payload : Catalog := .plain [box] ⟨fun _ _ => [],fun _ k => if k = "payload" then some box else none⟩
#guard acts cascade roles == some [.field "payload"]
#guard targets cascade roles == some [2]
#guard (solve cascade roles [req 3 payload str]).isSome
#guard (solve cascade roles [req 3 good str]).isNone

-- The selected method creates a cycle. Its specialization must also
-- discharge the role constraint belonging to the other member.
def cycle : Group := {group with
  bounds := fun i => if i = 1 then group.bounds 1 else []
  dots := dot :: direct.dots
  calls := [⟨2,0,.var 8⟩]}
#guard targets cycle roles == some [2]
#guard acts cycle roles == some [.role 7 .int]
#guard (solve cycle roles [req 2 good]).isSome
#guard (solve cycle roles [req 2 collision]).isNone

-- Two independent uses of one scheme share only the captured centers.
def both : Catalog := .plain [.atom .int,.atom .str] ⟨fun i u =>
  if i = 7 then match u with
    | .atom .int => [11]
    | .atom .str => [12]
    | _ => []
  else [],fun _ _ => none⟩
def atInt : Request := ⟨0,.arr int int,both⟩
def atStr : Request := ⟨0,.arr str int,both⟩
#guard (solve group roles [atInt,atStr]).isSome
#guard (solve {group with captured := [8]} roles [atInt,atStr]).isNone
#guard (solve {group with captured := [8]} roles [atInt,atInt]).isSome

-- let f = size in let _ = f(1) in f("s")
def twice : LetPoly.Expr :=
  .bind (.var 0) (.bind (.app (.var 0) (.lit .int)) (.app (.var 1) (.lit .str)))
def onceOnly : Catalog := {both with receivers := [.atom .int]}
#guard (inferBody group roles both twice).isSome
#guard (inferBody group roles onceOnly twice).isNone
#guard (inferBody group roles empty (.lit .int)).isSome
#guard (inferBody group roles empty (.app (.var 0) (.lit .int))).isNone
#guard (inferBody group roles both (.var 4)).isNone

end Fresh.Interval.Scc.Constrained.Tests

#print axioms Fresh.Interval.LetPoly.eval_literal
#print axioms Fresh.Interval.Method.Block.unknown_exact
#print axioms Fresh.Interval.Method.Block.no_member
#print axioms Fresh.Interval.Method.Block.select_exact
#print axioms Fresh.Interval.Scc.Program.shorter
#print axioms Fresh.Interval.Scc.Program.owner_of_call
#print axioms Fresh.Interval.Scc.Constrained.defer_exact
#print axioms Fresh.Interval.Scc.Constrained.collect_exact
#print axioms Fresh.Interval.Scc.Constrained.Fallback.fixed
#print axioms Fresh.Interval.Scc.Constrained.front_exact
#print axioms Fresh.Interval.Scc.Constrained.front_dependency
#print axioms Fresh.Interval.Scc.Constrained.split_sites
#print axioms Fresh.Interval.Scc.Constrained.rest_lt
#print axioms Fresh.Interval.Scc.Constrained.next_exact
#print axioms Fresh.Interval.Scc.Constrained.Move.progress
#print axioms Fresh.Interval.Scc.Program.Built.rebound
#print axioms Fresh.Interval.Scc.Constrained.Move.advance
#print axioms Fresh.Interval.Scc.Constrained.select_exact
#print axioms Fresh.Interval.Scc.Constrained.Resolves.unique
#print axioms Fresh.Interval.Scc.Constrained.Resolves.closed
#print axioms Fresh.Interval.Scc.Constrained.Resolves.preserve
#print axioms Fresh.Interval.Scc.Constrained.Resolves.unchanged
#print axioms Fresh.Interval.Scc.Constrained.Move.partition
#print axioms Fresh.Interval.Scc.Constrained.Resolves.partition
#print axioms Fresh.Interval.Scc.Constrained.Resolves.sites
#print axioms Fresh.Interval.Scc.Constrained.Resolves.origin
#print axioms Fresh.Interval.Scc.Constrained.Resolves.registered
#print axioms Fresh.Interval.Scc.Constrained.plain
#print axioms Fresh.Interval.Scc.Constrained.Resolves.nominal
#print axioms Fresh.Interval.Scc.Constrained.Family.one
#print axioms Fresh.Interval.Scc.Constrained.Family.both_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.all_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.use_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.solve_sound
#print axioms Fresh.Interval.Scc.Constrained.Family.solve_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.branch_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.choices_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.role_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.field_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.admits_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.base_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.guard_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.both_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.all_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.use_exact
#print axioms Fresh.Interval.Scc.Constrained.Scheme.export_exact
#print axioms Fresh.Interval.Scc.Constrained.higher
#print axioms Fresh.Interval.Scc.Constrained.forget
#print axioms Fresh.Interval.Scc.Constrained.abstract_exact
#print axioms Fresh.Interval.Scc.Constrained.call_exact
#print axioms Fresh.Interval.Scc.Constrained.body_exact
#print axioms Fresh.Interval.Scc.Constrained.assemble_exact
#print axioms Fresh.Interval.Scc.Constrained.absent
#print axioms Fresh.Interval.Scc.Constrained.scheme_exact
#print axioms Fresh.Interval.Scc.Constrained.Resolves.accept
#print axioms Fresh.Interval.Scc.Constrained.infer_exact
#print axioms Fresh.Interval.Scc.Constrained.rejection
#print axioms Fresh.Interval.Scc.Constrained.instance_exact
#print axioms Fresh.Interval.Scc.Constrained.erasure
#print axioms Fresh.Interval.Scc.Constrained.admits_exact
#print axioms Fresh.Interval.Scc.Constrained.query_exact
#print axioms Fresh.Interval.Scc.Constrained.principal
#print axioms Fresh.Interval.Scc.Constrained.solve_sound
#print axioms Fresh.Interval.Scc.Constrained.solve_exact
#print axioms Fresh.Interval.Scc.Constrained.solve_rejection
#print axioms Fresh.Interval.Scc.Constrained.Family.enter_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.var_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.generate_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.generalize_exact
#print axioms Fresh.Interval.Scc.Constrained.Family.witness
#print axioms Fresh.Interval.Scc.Constrained.expression_exact
#print axioms Fresh.Interval.Scc.Constrained.body_principal
#print axioms Fresh.Interval.Scc.Constrained.body_rejection
#print axioms Fresh.Interval.Scc.Constrained.Resolves.receiver
#print axioms Fresh.Interval.Scc.Constrained.frozen
#print axioms Fresh.Interval.Scc.Constrained.missing_impl

namespace Fresh.Interval.Scc.Constrained.ResultTests
open Named (Term Value)
def int : Term := .atom .int
def str : Term := .atom .str
def box (a : Term) : Term := .app "box" a
def wrap : Dot := ⟨⟨0,1,"wrap"⟩,.var 8,.var 8⟩
def get : Dot := ⟨⟨3,0,"get"⟩,.var 8,.var 10⟩
def chain : Group := {
  variance := fun _ => .invariant
  names := [3,0,1,2]
  captured := []
  param := fun
    | 1 => .plain (.var 9)
    | 2 => .method "box" "get" (.var 9)
    | _ => .plain (.var 8)
  bounds := fun
    | 1 => [.same 1 9]
    | 2 => [.same 2 9]
    | _ => []
  calls := []
  dots := [get,wrap]
}
def roles (r : Result) : Scopes := fun _ =>
  ⟨fun k => if k = "wrap" then [5] else [8,9],fun _ _ => r⟩
def inputs : Catalog := .plain [.atom .int,.atom .str]
  ⟨fun i _ => if i = 5 then [21,21] else [],fun _ _ => none⟩
def withOutput (value : Value) : Catalog := {
  receivers := inputs.receivers
  evidence := inputs.evidence
  output := fun i _ j k => if i = 5 && j = 21 && k = 4 then some value else none}
def demandAt (name : Nat) (output : Term) (cat : Catalog := inputs) : Request :=
  ⟨name,.arr int output,cat⟩
def wrapSelf : Result := .app "box" .self
def wrapItem : Result := .app "box" (.assoc 4)
def targets (g : Group) (r : Result) :=
  (infer g (roles r)).map fun x => x.selection.plan.map (·.2.target)

-- The head comes from a role signature. Before it arrives, get would
-- be ambiguous. The payload must reach the selected method as well.
#guard targets chain wrapSelf == some [2]
#guard (solve chain (roles wrapSelf) [demandAt 3 int]).isSome
#guard (solve chain (roles wrapSelf) [demandAt 3 str]).isNone
#guard (solve chain (roles wrapSelf) [demandAt 3 int,⟨3,.arr str str,inputs⟩]).isSome
#guard (solve chain (roles wrapSelf) [demandAt 0 (box str)]).isNone
#guard (infer chain (roles .self)).isNone

-- The receiver is now internal to a recursive component. The lower
-- bound has to be propagated before freezing the other site.
def cycle : Group := {chain with
  calls := [⟨0,3,.var 8⟩]
  bounds := fun i => if i = 2 then [.le (box (.var 9)) (.var 2)] else chain.bounds i}
#guard targets cycle wrapSelf == some [2]
#guard targets {cycle with dots := [wrap,get]} wrapSelf == some [2]
#guard (solve cycle (roles wrapSelf) [demandAt 3 (box int)]).isSome
#guard (solve cycle (roles wrapSelf) [demandAt 3 (box str)]).isNone

-- Method selection sees box before the associated item is known.
def strings := withOutput (.atom .str)
def ints := withOutput (.atom .int)
#guard targets chain wrapItem == some [2]
#guard (solve chain (roles wrapItem) [demandAt 3 str strings,demandAt 3 int ints]).isSome
#guard (solve chain (roles wrapItem) [demandAt 3 int strings]).isNone
#guard (solve chain (roles wrapItem) [demandAt 3 int]).isNone
#guard (solve chain (roles wrapItem) []).isSome
def ambiguous : Catalog := {receivers := strings.receivers, output := strings.output, evidence := ⟨fun _ _ => [21,22],fun _ _ => none⟩}
#guard (solve chain (roles wrapItem) [demandAt 3 str ambiguous]).isNone

-- Repeated parameters agree within one use, and can differ across uses.
def one : Group := {chain with names := [0,1],dots := [wrap],captured := [15]}
def identityResult : Result := .app "box" (.arr (.param 0) (.param 0))
#guard (solve one (roles identityResult)
  [demandAt 0 (box (.arr int int)),demandAt 0 (box (.arr str str))]).isSome
#guard (solve one (roles identityResult) [demandAt 0 (box (.arr int str))]).isNone
#guard (solve one (roles (.app "box" (.arr (.param 0) (.param 1))))
  [demandAt 0 (box (.arr int str))]).isSome
#guard (solve one (roles (.app "box" (.arr (.param 4) (.assoc 4))))
  [demandAt 0 (box (.arr int str)) strings]).isSome
#guard (solve one (roles (.app "box" (.arr (.assoc 4) (.assoc 4))))
  [demandAt 0 (box (.arr int str)) strings]).isNone
#guard match select {one with dots := [wrap,wrap]} (roles identityResult) with
  | some s => s.guards.map Guard.start == [16,18]
  | none => false

#guard targets cycle wrapItem == some [2]
#guard (solve cycle (roles wrapItem) [demandAt 3 (box str) strings]).isSome
#guard (solve cycle (roles wrapItem) [demandAt 3 (box str) ints]).isNone

-- One symbolic row covers every list payload. Exported item types
-- are still tied to the payload, including below invariant boxes.
def lists : Unary := {
  names := ["list"]
  visible := fun _ i => if i = 5 then [31] else []
  output := fun _ _ j k => if j = 31 && k = 4 then some (.var 0) else none
  field := fun _ k => if k = "wrap" then some (box (.var 0)) else none
}
def listT (x : Term) : Term := .app "list" x
def fromList (input output : Term) : Request :=
  ⟨3,.arr (listT input) output,lists.catalog⟩
#guard lists.catalog.receivers.isEmpty
#guard (solve chain (roles wrapItem) [fromList int int,fromList str str]).isSome
#guard (solve chain (roles wrapItem) [fromList int str]).isNone
#guard (solve chain (roles wrapItem) [fromList (box (listT str)) (box (listT str))]).isSome
#guard (solve chain (roles wrapItem) [demandAt 3 int lists.catalog]).isNone
#guard (solve one (fun _ => ⟨fun _ => [],fun _ _ => .int⟩)
  [⟨0,.arr (listT int) (box int),lists.catalog⟩]).isSome
#guard (solve one (fun _ => ⟨fun _ => [],fun _ _ => .int⟩)
  [⟨0,.arr (listT int) (box str),lists.catalog⟩]).isNone
def overlap : Unary := {lists with visible := fun _ _ => [31,32]}
#guard (solve chain (roles wrapItem) [⟨3,.arr (listT int) int,overlap.catalog⟩]).isNone
def repeated : Unary := {lists with output := fun _ _ _ _ => some (.arr (.var 0) (.var 0))}
#guard (solve chain (roles wrapItem)
  [⟨3,.arr (listT str) (.arr str str),repeated.catalog⟩]).isSome
#guard (solve chain (roles wrapItem)
  [⟨3,.arr (listT str) (.arr int str),repeated.catalog⟩]).isNone

-- Sharing at definition time. The first method constrains item to
-- int, the second to str. Both constraints are inside invariant box.
def first : Dot := {wrap with site := ⟨0,1,"first"⟩}
def last : Dot := {wrap with site := ⟨0,1,"last"⟩}
def paired (second : Dot) : Group := {one with
  dots := [first,second]
  bounds := fun i => if i = 0 then [.le (.var 0) (box (.arr int str))] else one.bounds i}
def related (same : Bool) : Scopes := fun _ =>
  ⟨fun k => if same || k = "first" then [5] else [6],
    fun _ k => .app "box" (if k = "first" then .arr (.assoc 4) (.param 0)
      else .arr (.param 0) (.assoc 4))⟩
def conflict := paired last
#guard match select conflict (related true) with
  | some s => (s.raw conflict).infer.isSome && (s.program conflict).infer.isNone
  | none => false
#guard (infer conflict (related true)).isNone
#guard (infer {conflict with dots := [last,first]} (related true)).isNone
#guard (infer conflict (related false)).isSome
#guard (infer (paired {last with arg := .var 11, receiver := .var 11}) (related true)).isSome
def separate : Group := {chain with
  names := [0,3,1]
  bounds := fun i => if i = 0 then [.le (.var 0) (box int)]
    else if i = 3 then [.le (.var 3) (box str)] else chain.bounds i
  dots := [wrap,{wrap with site := ⟨3,1,"wrap"⟩}]}
#guard (infer separate (roles wrapItem)).isSome

-- Two consecutive rounds of role-result propagation.
def twice : Group := {chain with
  names := [6,5] ++ chain.names
  dots := [⟨⟨6,5,"get"⟩,.var 8,.var 11⟩,⟨⟨5,3,"wrap"⟩,.var 8,.var 12⟩,get,wrap]}
#guard targets twice wrapSelf == some [2,2]
#guard (solve twice (roles wrapSelf) [demandAt 6 int {inputs with receivers := [.atom .int]}]).isSome

-- Let-bound access to the cascaded method on two different inputs.
def twiceBody : LetPoly.Expr :=
  .bind (.var 0) (.bind (.app (.var 0) (.lit .int)) (.app (.var 1) (.lit .str)))
#guard match inferBody chain (roles wrapSelf) inputs twiceBody with
  | none => false
  | some results =>
    let check := fun b => results.any fun p =>
      LetPoly.admits p chain.variance (fun _ => .any) (.atom b)
    check .str && !check .int

end Fresh.Interval.Scc.Constrained.ResultTests

namespace Fresh.Interval.Where.Tests
open Named (Value Term)
open Scc.Constrained.ResultTests (chain cycle roles wrapItem listT int str twiceBody)

def base : Rule := {head := ⟨5,[int]⟩,outputs := [(4,.atom .int)]}
def step : Rule := {
  head := ⟨5,[listT (.var 0)]⟩
  needs := [⟨5,[.var 0]⟩]
  outputs := [(4,.var (.child 0 4))]}
def lists (ids : List Nat) : Registry :=
  ⟨ids,fun i => if i = 0 then step else base⟩
def nested : Value := .app "list" (.app "list" (.atom .int))
def query : Goal := ⟨5,[nested]⟩

#guard (lists [0,1]).check
#guard match (lists [0,1,0]).resolve query with
  | some (.node 0 [(4,.atom .int)] [.node 0 _ [.node 1 _ []]]) => true
  | _ => false
#guard ((lists [0]).resolve query).isNone
#guard ((lists [0,1,2]).resolve query).isNone
#guard ((lists [0,1]).resolve ⟨5,[.app "list" (.atom .str)]⟩).isNone
#guard ((lists [0,1]).resolve ⟨5,[Prefix.Program.tower 3]⟩).isNone

-- Two distinct heads match. Even a missing child cannot break the tie.
def overlap : Registry := ⟨[0,1,2],fun
  | 0 => step
  | 1 => base
  | _ => {step with needs := [⟨9,[]⟩],outputs := [(4,.atom .str)]}⟩
#guard overlap.check && (overlap.pick query).isNone && (overlap.resolve query).isNone

def anyPair : Pattern := ⟨3,[.arr (.var 0) (.var 1),.var 0]⟩
#guard anyPair.accepts ⟨3,[.arr nested .any,nested]⟩
#guard !(anyPair.accepts ⟨3,[.arr nested .any,.any]⟩)
#guard !(anyPair.accepts ⟨3,[.arr nested .any]⟩)
#guard !(anyPair.accepts ⟨4,[.arr nested .any,nested]⟩)
#guard !smaller ⟨1,[.var 0,.var 0]⟩ ⟨1,[listT (listT (.var 0))]⟩
#guard !smaller ⟨1,[.var 0]⟩ ⟨2,[.var 0]⟩
#guard !({step with outputs := [(4,.var (.input 1))]} : Rule).check
#guard !({step with outputs := [(4,.var (.child 1 4))]} : Rule).check
#guard !({step with outputs := [(4,.any),(4,.any)]} : Rule).check

-- Both siblings must resolve. Their associated results must agree.
def pair (left right : Nat) : Rule := {
  head := ⟨6,[.var 3,.var 2]⟩
  needs := [⟨left,[.var 3]⟩,⟨right,[.var 2]⟩]
  outputs := [(7,.app "box" (.arr (.var (.input 3)) (.var (.child 1 4))))]
  equations := [(.var (.child 0 4),.var (.child 1 4))]}
def siblings (a b : Nat) (out : Output) : Registry := ⟨[0,1,2],fun
  | 0 => pair a b
  | 1 => base
  | _ => {head := ⟨8,[int]⟩,outputs := [(4,out)]}⟩
def two : Goal := ⟨6,[.atom .int,.atom .int]⟩
#guard ((siblings 5 8 (.atom .int)).resolve two).bind (Dictionary.answer 7) ==
  some (.app "box" (.arr (.atom .int) (.atom .int)))
#guard ((siblings 8 5 (.atom .int)).resolve two).isSome
#guard ((siblings 8 5 (.atom .str)).resolve two).isNone
#guard ((siblings 5 8 (.atom .str)).resolve two).isNone
#guard ((siblings 5 9 (.atom .int)).resolve two).isNone
#guard ((Registry.mk [1] fun _ => {head := ⟨8,[]⟩}).resolve ⟨8,[]⟩).isSome

-- Only the root receiver belongs to the finite domain. The child list
-- and int are resolved in the same scope without extending this domain.
def world (r : Registry) : World := {registry := r,receivers := [nested]}
def demand (w : World) (out : Term) : Demand := ⟨3,.arr (listT (listT int)) out,w⟩
def good := world (lists [0,1])
#guard (solve chain (roles wrapItem) [demand good int]).isSome
#guard (solve chain (roles wrapItem) [demand good str]).isNone
#guard (solve chain (roles wrapItem) [demand (world overlap) int]).isNone
#guard (solve chain (roles wrapItem) [demand good int,demand (world (lists [0])) int]).isNone
#guard (solve cycle (roles wrapItem) [demand good (.app "box" int)]).isSome
#guard (solve cycle (roles wrapItem) [demand good (.app "box" str)]).isNone

def literals : World := {
  registry := ⟨[1,2],fun i => if i = 1 then base else
    {head := ⟨5,[str]⟩,outputs := [(4,.atom .str)]}⟩
  receivers := [.atom .int,.atom .str]}
#guard match inferBody chain (roles wrapItem) literals twiceBody with
  | none => false
  | some xs =>
    let accepts := fun b => xs.any fun x =>
      LetPoly.admits x chain.variance (fun _ => .any) (.atom b)
    accepts .str && !accepts .int

-- Stack diagnostics analyze expansions before the declaration check.
open Prefix.Program (grow tower)
#guard grow.loops 0 (tower 1)
#guard !grow.registry.check
#guard (grow.witness (.atom .str)) == some ⟨0,[.app "F" (.atom .str)]⟩
#guard !(grow.loops 0 (tower 0)) && !(grow.loops 1 (tower 1))
#guard (inferBody chain (roles wrapItem) (world grow.registry) (.lit .int)).isNone
def pop : Prefix.Program :=
  ⟨[0,0],fun _ => {frame := (0,"F"),needs := [⟨0,[]⟩]}⟩
#guard pop.registry.check && !(pop.loops 0 (tower 32))
#guard (pop.witness .any).isNone

-- The first child ends immediately. In the second child, G must
-- consume its constructor and return to role 0 to expose F again.
def via (ids : List Nat) (returns : List Stack.Goal) : Prefix.Program := ⟨ids,fun
  | 0 => {frame := (0,"F"),needs := [⟨3,[]⟩,⟨1,["G","F"]⟩]}
  | _ => {frame := (1,"G"),needs := returns}⟩
#guard (via [0,1] [⟨0,[]⟩]).loops 0 (tower 1)
#guard !(via [0,1] [⟨1,[]⟩]).loops 0 (tower 1)
#guard !(via [0,1] []).loops 0 (tower 1)
#guard !(via [0] [⟨0,[]⟩]).loops 0 (tower 1)
#guard !(via [0,1,2] [⟨0,[]⟩]).loops 0 (tower 1)
#guard !(via [0,1] []).registry.check && ((via [0,1] []).witness .any).isNone
#guard ((via [0,1] [⟨0,[]⟩]).witness .any).isSome

end Fresh.Interval.Where.Tests

#print axioms Fresh.Interval.Scc.Constrained.Direct.checks_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.Compatible.links
#print axioms Fresh.Interval.Scc.Constrained.Direct.read_compatible
#print axioms Fresh.Interval.Scc.Constrained.Catalog.rows_exact
#print axioms Fresh.Interval.Scc.Constrained.Catalog.agrees
#print axioms Fresh.Interval.Scc.Constrained.Unary.row_exact
#print axioms Fresh.Interval.Scc.Constrained.Unary.covers
#print axioms Fresh.Interval.Scc.Constrained.Direct.at_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.instance_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.valid_exact
#print axioms Fresh.Interval.Scc.Constrained.local_eval
#print axioms Fresh.Interval.Scc.Constrained.ambient_eval
#print axioms Fresh.Interval.Scc.Constrained.Guard.equations_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.discharge_exact
#print axioms Fresh.Interval.Scc.Constrained.lt_after
#print axioms Fresh.Interval.Scc.Constrained.Result.lower_exact
#print axioms Fresh.Interval.Scc.Constrained.Result.param_range
#print axioms Fresh.Interval.Scc.Constrained.Result.assoc_range
#print axioms Fresh.Interval.Scc.Constrained.Result.separate
#print axioms Fresh.Interval.Scc.Constrained.Result.congr
#print axioms Fresh.Interval.Scc.Constrained.vars_exact
#print axioms Fresh.Interval.Scc.Constrained.Guard.coherent
#print axioms Fresh.Interval.Scc.Constrained.Guard.links_sound
#print axioms Fresh.Interval.Scc.Constrained.links_sound
#print axioms Fresh.Interval.Scc.Constrained.sharing_at
#print axioms Fresh.Interval.Scc.Constrained.sharing_exact
#print axioms Fresh.Interval.Scc.Constrained.raw_exact
#print axioms Fresh.Interval.Scc.Constrained.Layout.append
#print axioms Fresh.Interval.Scc.Constrained.Layout.lower
#print axioms Fresh.Interval.Scc.Constrained.Layout.disjoint
#print axioms Fresh.Interval.Scc.Constrained.Resolves.allocate
#print axioms Fresh.Interval.Scc.Constrained.Resolves.fresh
#print axioms Fresh.Interval.Scc.Constrained.Resolves.receiver_slots
#print axioms Fresh.Interval.Scc.Constrained.Result.realize
#print axioms Fresh.Interval.Scc.Constrained.Resolves.independent
#print axioms Fresh.Interval.Scc.Constrained.Direct.meets_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.rejection
#print axioms Fresh.Interval.Scc.Constrained.Direct.offers
#print axioms Fresh.Interval.Scc.Constrained.Direct.principal
#print axioms Fresh.Interval.Scc.Constrained.Direct.solve_sound
#print axioms Fresh.Interval.Scc.Constrained.Direct.solve_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.solve_rejection
#print axioms Fresh.Interval.Scc.Constrained.Direct.typable_exact
#print axioms Fresh.Interval.Scc.Constrained.Direct.body_principal
#print axioms Fresh.Interval.Scc.Constrained.Direct.body_rejection
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.capture
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.named
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.ty
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.dot
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.call
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.bounds
#print axioms Fresh.Interval.Scc.Constrained.Direct.captured
#print axioms Fresh.Interval.Scc.Constrained.Direct.Agree.checks
#print axioms Fresh.Interval.Scc.Constrained.Direct.read_matches
#print axioms Fresh.Interval.Scc.Constrained.Direct.place
#print axioms Fresh.Interval.Scc.Constrained.forced_exact
#print axioms Fresh.Interval.Scc.Constrained.forced_stable
#print axioms Fresh.Interval.Scc.Constrained.settling_subset

#print axioms Fresh.Interval.Where.Stack.Within.mono
#print axioms Fresh.Interval.Where.Stack.Within.shorten
#print axioms Fresh.Interval.Where.Stack.Within.split
#print axioms Fresh.Interval.Where.Stack.uniform
#print axioms Fresh.Interval.Where.Stack.Ends.step
#print axioms Fresh.Interval.Where.Stack.Ends.append
#print axioms Fresh.Interval.Where.Stack.Within.tight
#print axioms Fresh.Interval.Where.Stack.gather_exact
#print axioms Fresh.Interval.Where.Stack.walk_cons
#print axioms Fresh.Interval.Where.Stack.visit_sound
#print axioms Fresh.Interval.Where.Stack.visit_complete
#print axioms Fresh.Interval.Where.Stack.single_exact
#print axioms Fresh.Interval.Where.Stack.table_sound
#print axioms Fresh.Interval.Where.Stack.table_complete
#print axioms Fresh.Interval.Where.Stack.run_exact
#print axioms Fresh.Interval.Where.Stack.done_exact
#print axioms Fresh.Interval.Where.Stack.stops
#print axioms Fresh.Interval.Where.Stack.follow_exact
#print axioms Fresh.Interval.Where.Stack.trace_step
#print axioms Fresh.Interval.Where.Stack.Done.finite
#print axioms Fresh.Interval.Where.Stack.loops_exact
#print axioms Fresh.Interval.Where.Stack.dichotomy
#print axioms Fresh.Interval.Where.smaller_exact
#print axioms Fresh.Interval.Where.Smaller.captured
#print axioms Fresh.Interval.Where.nodes_eval
#print axioms Fresh.Interval.Where.mass_apply
#print axioms Fresh.Interval.Where.excess_le
#print axioms Fresh.Interval.Where.Smaller.decreases
#print axioms Fresh.Interval.Where.universal
#print axioms Fresh.Interval.Where.gather_exact
#print axioms Fresh.Interval.Where.collect_exact
#print axioms Fresh.Interval.Where.lookup_exact
#print axioms Fresh.Interval.Where.Pattern.recover
#print axioms Fresh.Interval.Where.Pattern.agree
#print axioms Fresh.Interval.Where.Pattern.canonical
#print axioms Fresh.Interval.Where.Pattern.accepts_exact
#print axioms Fresh.Interval.Where.read_agree
#print axioms Fresh.Interval.Where.Rule.check_exact
#print axioms Fresh.Interval.Where.Rule.children_agree
#print axioms Fresh.Interval.Where.Rule.produce_agree
#print axioms Fresh.Interval.Where.Rule.decreases
#print axioms Fresh.Interval.Where.Registry.check_exact
#print axioms Fresh.Interval.Where.Registry.pick_exact
#print axioms Fresh.Interval.Where.Registry.Edge.decreases
#print axioms Fresh.Interval.Where.Registry.terminates
#print axioms Fresh.Interval.Where.Registry.children_exact
#print axioms Fresh.Interval.Where.Registry.search_exact
#print axioms Fresh.Interval.Where.Registry.resolve_exact
#print axioms Fresh.Interval.Where.Registry.unique
#print axioms Fresh.Interval.Where.Registry.failure
#print axioms Fresh.Interval.Where.Prefix.Program.candidate
#print axioms Fresh.Interval.Where.Prefix.Program.selected
#print axioms Fresh.Interval.Where.Prefix.Program.rules_exact
#print axioms Fresh.Interval.Where.Prefix.Program.eval_wrap
#print axioms Fresh.Interval.Where.Prefix.Program.children
#print axioms Fresh.Interval.Where.Prefix.Program.edge
#print axioms Fresh.Interval.Where.Prefix.wrap_tags
#print axioms Fresh.Interval.Where.Prefix.tags_wrap
#print axioms Fresh.Interval.Where.Prefix.wrap_append
#print axioms Fresh.Interval.Where.Prefix.Program.encode_edge
#print axioms Fresh.Interval.Where.Prefix.Program.embed_edge
#print axioms Fresh.Interval.Where.Prefix.Program.loops_exact
#print axioms Fresh.Interval.Where.Prefix.Program.checked
#print axioms Fresh.Interval.Where.Prefix.Program.growth
#print axioms Fresh.Interval.Where.Stack.all_done
#print axioms Fresh.Interval.Where.Stack.badHead_exact
#print axioms Fresh.Interval.Where.Prefix.Program.witness_sound
#print axioms Fresh.Interval.Where.Prefix.Program.witness_exact
#print axioms Fresh.Interval.Where.World.covers
#print axioms Fresh.Interval.Where.World.provides_exact
#print axioms Fresh.Interval.Where.World.checks_exact
#print axioms Fresh.Interval.Where.World.at_exact
#print axioms Fresh.Interval.Where.World.instance_exact
#print axioms Fresh.Interval.Where.check_exact
#print axioms Fresh.Interval.Where.meets_exact
#print axioms Fresh.Interval.Where.principal
#print axioms Fresh.Interval.Where.solve_sound
#print axioms Fresh.Interval.Where.solve_exact
#print axioms Fresh.Interval.Where.solve_rejection
#print axioms Fresh.Interval.Where.body_principal
#print axioms Fresh.Interval.Where.body_rejection

namespace Fresh.Interval.Universal.Tests
open Named (Value Term)
def variance : Center.Declarations := fun
  | "box" => .invariant
  | "neg" => .contravariant
  | _ => .covariant

-- Ordinary satisfiability need not imply validity for a rigid argument.
def chooseInt : Center.System := [.within 3 [.atom .int] [.atom .int]]
#guard (solve variance chooseInt []).isSome
#guard (solve variance chooseInt [3]).isNone
#guard (solve variance [.same 0 1] [0,1]).isNone
#guard (solve variance [.same 0 1] [1,1]).isSome
#guard (solve variance [.le (.var 0) .any] [0]).isSome
#guard (solve variance [.le .any (.var 0)] [0]).isNone
#guard (solve variance [.le (.app "neg" .any) (.app "neg" (.var 0))] [0]).isSome
#guard (solve variance [.le (.app "box" (.var 0)) (.app "box" .any)] [0]).isNone
#guard (solve variance [.le (.var 0) (.app "" .any)] [0]).isNone
#guard (solve variance [.le (.var 0) (.app "XXX" .any)] [0]).isNone
#guard (solve variance [.same 2 2] [2]).isSome

def wrap (a : Term) : Term := .app "箱" (.arr (.var 0) a)
def remember : Center.System := [.within 1 [wrap (.var 0)] [wrap (.var 0)]]
#guard match solve variance remember [0] with
  | none => false
  | some witness =>
    let x : Value := .app "XXXXXXXXXXXX" (.atom .str)
    specialize remember witness (fun _ => x) 1 == .app "箱" (.arr x x)

def identity : LetPoly.Expr := .lam (.var 0)
def constant : LetPoly.Expr := .lam (.lit .int)
def ident (a : Term) : Term := .arr a a
#guard verifies variance [] identity (ident (.var 0))
#guard verifies variance [] constant (ident (.atom .int))
#guard !verifies variance [] constant (ident (.var 0))
#guard !verifies variance [] identity (.arr (.var 0) (.var 1))
#guard verifies variance [.var 3] (.lam (.var 1)) (.arr (.var 5) (.var 3))
#guard !verifies variance [.var 3] (.lam (.var 1)) (ident (.var 5))
#guard verifies variance [] (.bind identity (.var 0)) (ident (.var 0))

end Fresh.Interval.Universal.Tests

namespace Fresh.Interval.Impl.Tests
open Universal.Tests (identity constant variance)

def ident : Method := ⟨1,.arr (.var (.input 0)) (.var (.input 0)),none⟩
def role : Role := {arity := 1, methods := [ident]}
def generic : Where.Rule := {head := ⟨3,[.var 0]⟩}
def program (bs : Bodies) (r : Role := role) : Program :=
  ⟨fun _ => r,⟨[0],fun _ => generic⟩,fun _ => bs⟩
def good := program [(1,identity)]
def bad := program [(1,constant)]
#guard good.accepts variance
#guard (good.resolve variance ⟨3,[.atom .str]⟩).isSome
#guard (bad.registry.resolve ⟨3,[.atom .int]⟩).isSome
#guard !bad.accepts variance && (bad.resolve variance ⟨3,[.atom .int]⟩).isNone
#guard !(program []).accepts variance
#guard !(program [(1,identity),(1,identity)]).accepts variance
#guard !(program [(1,identity),(2,identity)]).accepts variance
#guard !(program [(1,identity)] {role with arity := 2}).accepts variance
#guard !(program [(1,identity)] {role with keys := [9]}).accepts variance
#guard !(program [(1,identity)] {role with methods := [ident,ident]}).accepts variance
def badInput : Role := {role with methods := [{ident with ty := .var (.input 1)}]}
def badOutput : Role := {role with methods := [{ident with ty := .var (.assoc 5)}]}
#guard !(program [(1,identity)] badInput).accepts variance
#guard !(program [(1,identity)] badOutput).accepts variance
def defaults : Role := {role with methods := [{ident with fallback := some identity}]}
#guard (program [] defaults).accepts variance
#guard !(program [(1,constant)] defaults).accepts variance

-- extract : a -> item. For int -> a, call the child method on f 1.
-- The method environment contains self and then the child's method.
def extract : Method := ⟨4,.arr (.var (.input 0)) (.var (.assoc 7)),none⟩
def collection : Role := {arity := 1,keys := [7],methods := [extract]}
def leaf : Where.Rule := {head := ⟨5,[.atom .int]⟩,outputs := [(7,.atom .int)]}
def step : Where.Rule := {
  head := ⟨5,[.arr (.atom .int) (.var 0)]⟩
  needs := [⟨5,[.var 0]⟩]
  outputs := [(7,.var (.child 0 7))]}
def child : LetPoly.Expr := .lam (.app (.var 2) (.app (.var 0) (.lit .int)))
def recursive (e : LetPoly.Expr) (r : Where.Rule := step) : Program := {
  roles := fun _ => collection
  registry := ⟨[0,1],fun i => if i = 0 then leaf else r⟩
  bodies := fun i => [(4,if i = 0 then identity else e)]}
def nested : Where.Goal := ⟨5,[.arr (.atom .int) (.arr (.atom .int) (.atom .int))]⟩
#guard (recursive child).accepts variance
#guard ((recursive child).resolve variance nested).bind (Where.Dictionary.answer 7) == some (.atom .int)
#guard !(recursive constant).accepts variance
#guard !(recursive (.lam (.app (.var 0) (.lit .int)))).accepts variance
#guard !(recursive child {step with outputs := [(7,.var (.child 0 8))]}).accepts variance
#guard !(recursive child {step with outputs := [(7,.var (.child 0 7)),(8,.any)]}).accepts variance
#guard !(recursive child {step with outputs := []}).accepts variance
#guard !(recursive child {step with needs := [step.head]}).accepts variance

-- Only the equality between two child outputs licenses forwarding
-- the second method result in place of the first.
def shared (eqs : Unify.Equations Where.Source) : Program := {
  roles := fun _ => collection
  registry := ⟨[0,1,2],fun
    | 0 => leaf
    | 1 => {step with needs := [⟨5,[.var 0]⟩,⟨6,[.var 0]⟩],equations := eqs}
    | _ => {leaf with head := ⟨6,[.atom .int]⟩}⟩
  bodies := fun i => [(4,if i = 1 then .lam (.app (.var 3) (.app (.var 0) (.lit .int))) else identity)]}
def link : Unify.Equations Where.Source := [(.var (.child 0 7),.var (.child 1 7))]
#guard !(shared []).accepts variance
#guard (shared link).accepts variance
#guard ((shared link).resolve variance ⟨5,[.arr (.atom .int) (.atom .int)]⟩).isSome
#guard ((shared (link ++ [(.var (.child 1 7),.atom .str)])).resolve variance
  ⟨5,[.arr (.atom .int) (.atom .int)]⟩).isNone

end Fresh.Interval.Impl.Tests

namespace Fresh.Interval.Unify.Tests
open Universal (subst)
open Named (Term)
def linked : Equations Nat :=
  [(.arr (.var 0) (.var 1),.arr (.app "F" (.var 2)) (.var 2)),(.atom .int,.var 1)]
#guard match unify linked with
  | none => false
  | some f => subst f (.var 0) == .app "F" (.atom .int) && subst f (.var 1) == .atom .int
#guard (unify ([(.var 0,.var 0)] : Equations Nat)).isSome
#guard (unify ([(.var 0,.app "F" (.var 0))] : Equations Nat)).isNone
#guard (unify ([(.var 0,.var 1),(.var 1,.arr .any (.var 0))] : Equations Nat)).isNone
#guard (unify ([(.app "A" .any,.app "B" .any)] : Equations Nat)).isNone
#guard (unify ([(.atom .int,.any)] : Equations Nat)).isNone
#guard (unify ([(.atom .int,.atom .str)] : Equations Nat)).isNone
#guard (unify ([(.var 0,.var 1),(.var 1,.var 0)] : Equations Nat)).isSome

end Fresh.Interval.Unify.Tests

namespace Fresh.Interval.RankTwo.Tests
open Universal.Tests (identity constant variance ident)

def field : Field := ⟨ident (.var 0),identity⟩
def poly : Record := ⟨[],[],[field]⟩
def fixedArg : Record := {poly with params := [0]}
def ints : Named.Env := fun _ => .atom .int
def strings : Named.Env := fun _ => .atom .str
def twice : LetPoly.Expr :=
  .bind (.app (.var 0) (.lit .int)) (.app (.var 1) (.lit .str))
#guard generic variance poly
#guard admits variance poly ints twice (.atom .str)
#guard !admits variance poly ints twice (.atom .int)
#guard genericUse variance poly twice (.atom .str)
#guard !genericUse variance poly twice (.atom .int)
#guard !admits variance fixedArg ints twice (.atom .str)
#guard admits variance fixedArg ints (.app (.var 0) (.lit .int)) (.atom .int)
#guard !admits variance fixedArg strings (.app (.var 0) (.lit .int)) .any

def onlyInt : Record := {poly with fields := [{field with rhs := constant}]}
#guard !generic variance onlyInt
#guard !check variance onlyInt ints
#guard check variance {onlyInt with params := [0]} ints
#guard !check variance {onlyInt with params := [0]} strings
#guard (infer variance onlyInt ints (.lit .int)).isNone

-- The same numeral may refer to an outer variable and to a fresh field
-- variable. Capturing an outer value cannot implement arbitrary a -> a.
def capture : Record := ⟨[],[.var 0],[⟨ident (.var 0),.lam (.var 1)⟩]⟩
#guard !generic variance capture
#guard !check variance capture ints
#guard generic variance {capture with params := [0]}
def both : Record :=
  ⟨[1],[.var 1],[field,⟨.arr (.var 0) (.var 1),.lam (.var 1)⟩]⟩
#guard generic variance both
#guard genericUse variance both (.app (.var 1) (.lit .int)) (.var 1)
#guard !genericUse variance both (.app (.var 1) (.lit .int)) (.atom .int)
#guard !generic variance {both with fields := both.fields ++ onlyInt.fields}

end Fresh.Interval.RankTwo.Tests

#print axioms Fresh.Interval.Universal.fresh_size
#print axioms Fresh.Interval.Universal.replace_rigid
#print axioms Fresh.Interval.Universal.replace_mono
#print axioms Fresh.Interval.Universal.replace_eval
#print axioms Fresh.Interval.Universal.edges_exact
#print axioms Fresh.Interval.Universal.transport
#print axioms Fresh.Interval.Universal.instantiate
#print axioms Fresh.Interval.Universal.freeze_exact
#print axioms Fresh.Interval.Universal.solve_sound
#print axioms Fresh.Interval.Universal.solve_exact
#print axioms Fresh.Interval.Universal.rejection
#print axioms Fresh.Interval.Universal.counterexample
#print axioms Fresh.Interval.Universal.formula_exact
#print axioms Fresh.Interval.Universal.obligation_exact
#print axioms Fresh.Interval.Universal.accepts_exact
#print axioms Fresh.Interval.Universal.fixed_context
#print axioms Fresh.Interval.Universal.verifies_exact
#print axioms Fresh.Interval.Universal.compose
#print axioms Fresh.Interval.Universal.subst_eval
#print axioms Fresh.Interval.Universal.depends
#print axioms Fresh.Interval.Universal.number_exact
#print axioms Fresh.Interval.Universal.named_exact
#print axioms Fresh.Interval.Unify.Explains.and
#print axioms Fresh.Interval.Unify.variable_exact
#print axioms Fresh.Interval.Unify.compare_exact
#print axioms Fresh.Interval.Unify.scan_exact
#print axioms Fresh.Interval.Unify.occurrence
#print axioms Fresh.Interval.Unify.shorter
#print axioms Fresh.Interval.Unify.replace_fixed
#print axioms Fresh.Interval.Unify.replace_scope
#print axioms Fresh.Interval.Unify.reduce_scope
#print axioms Fresh.Interval.Unify.reduce_exact
#print axioms Fresh.Interval.Unify.support_exact
#print axioms Fresh.Interval.Unify.go_exact
#print axioms Fresh.Interval.Unify.unify_exact
#print axioms Fresh.Interval.Unify.principal
#print axioms Fresh.Interval.Unify.rejection
#print axioms Fresh.Interval.Unify.under_exact
#print axioms Fresh.Interval.Impl.Role.declared_exact
#print axioms Fresh.Interval.Impl.fits_exact
#print axioms Fresh.Interval.Impl.available_exact
#print axioms Fresh.Interval.Impl.layout_exact
#print axioms Fresh.Interval.Impl.check_exact
#print axioms Fresh.Interval.Impl.Generic.implements
#print axioms Fresh.Interval.Impl.read_exact
#print axioms Fresh.Interval.Impl.equations_exact
#print axioms Fresh.Interval.Impl.produce_exact
#print axioms Fresh.Interval.Impl.lookup_map
#print axioms Fresh.Interval.Impl.outputs_total
#print axioms Fresh.Interval.Impl.lift_exact
#print axioms Fresh.Interval.Impl.head_exact
#print axioms Fresh.Interval.Impl.methods_exact
#print axioms Fresh.Interval.Impl.premise_exact
#print axioms Fresh.Interval.Impl.premises_exact
#print axioms Fresh.Interval.Impl.context_exact
#print axioms Fresh.Interval.Impl.specialize
#print axioms Fresh.Interval.Impl.Program.accepts_exact
#print axioms Fresh.Interval.Impl.Program.certify
#print axioms Fresh.Interval.Impl.Program.Certified.ports
#print axioms Fresh.Interval.Impl.Program.resolve_exact
#print axioms Fresh.Interval.Impl.Program.resolve_sound
#print axioms Fresh.Interval.Impl.Program.certified_exact
#print axioms Fresh.Interval.Impl.Program.rejection
#print axioms Fresh.Interval.Impl.Program.terminates
#print axioms Fresh.Interval.Impl.result_exact
#print axioms Fresh.Interval.Impl.Program.provides
#print axioms Fresh.Interval.Impl.Program.hasBody
#print axioms Fresh.Interval.Impl.Program.dispatch
#print axioms Fresh.Interval.Impl.Program.attached_exact
#print axioms Fresh.Interval.Impl.Program.Projection.check_exact
#print axioms Fresh.Interval.Impl.Program.Projection.read
#print axioms Fresh.Interval.RankTwo.fixed
#print axioms Fresh.Interval.RankTwo.recover
#print axioms Fresh.Interval.RankTwo.separate
#print axioms Fresh.Interval.RankTwo.outer_inputs
#print axioms Fresh.Interval.RankTwo.generic_exact
#print axioms Fresh.Interval.RankTwo.close_exact
#print axioms Fresh.Interval.RankTwo.inputs_exact
#print axioms Fresh.Interval.RankTwo.check_exact
#print axioms Fresh.Interval.RankTwo.specialize
#print axioms Fresh.Interval.RankTwo.context_exact
#print axioms Fresh.Interval.RankTwo.projection
#print axioms Fresh.Interval.RankTwo.scheme_exact
#print axioms Fresh.Interval.RankTwo.schemes
#print axioms Fresh.Interval.RankTwo.principal
#print axioms Fresh.Interval.RankTwo.rejection
#print axioms Fresh.Interval.RankTwo.admits_exact
#print axioms Fresh.Interval.RankTwo.genericUse_exact


namespace Fresh.Effect.Tests

def sub : Key := ⟨1,0⟩
def other : Key := ⟨sub.parent,1⟩
def otherAct : Key := ⟨2,0⟩
def yes : Nat → Bool := fun _ => true
def answer : Trace n Nat → Option Nat
  | .ret v => some v
  | .ask .. => none

-- Direct pipe and higher-order demand, including the two sub handlers of §5.4.
#guard answer (Expr.escape false sub .hidden 0 1 2).run == some 0
#guard answer (Expr.escape true sub .hidden 0 1 2).run == some 0
#guard answer (Expr.escape true sub (.only [otherAct.parent]) 0 1 2).run == some 0
#guard answer (Expr.escape false sub (.only [sub.parent]) 0 1 2).run == some 2
#guard answer (Expr.escape true sub .glob 0 1 2).run == some 2

def ping : Mark 1 := raw sub
def outward : Mark 1 := raw other
def q : Zone 1 := enter root 0 .hidden
def protectedPing := move root q ping
def debtPing := move q root ping
#guard protectedPing.weight 0 == 1
#guard (move root q protectedPing).weight 0 == 2
#guard debtPing.weight 0 == -1
#guard decide (debtPing ≠ ping)
#guard decide (move root q debtPing = ping)
#guard decide (move root (descend root [(0,.hidden),(0,.glob)]) ping = protectedPing)

-- Only a total unguarded arm subtracts the targeted occurrence.
def events := [ping,protectedPing,debtPing,outward,raw otherAct]
#guard decide (remaining events ping .total = events.tail)
#guard decide (remaining events ping (.partialArm yes) = events)
#guard (checkArm .hidden sub events .total).isNone
#guard (checkArm (.only [otherAct.parent]) sub events .total).isNone
#guard (checkArm (.only [sub.parent]) other ([] : Events 1) .total).isSome

def plain : Offer 1 := ⟨none,[]⟩
def pureInput : Offer 1 := ⟨some [],[]⟩
def requested : Demand 1 := ⟨[ping],[ping]⟩
#guard plain.check requested
#guard !pureInput.check requested
#guard !plain.check ⟨[ping],[]⟩
#guard !(Offer.mk none [outward]).check requested
#guard (Offer.mk none [outward]).check (demandFor [outward] [ping])
#guard !(plain.across root q).check ⟨[ping],[protectedPing]⟩

-- The argument is forced once per activation even for a constant function.
def action : Trace 1 Nat := .ask ping 7 .ret
def strictResult := plain.pipe (Q := Nat) requested action (fun _ => .ret 4)
#guard (match strictResult with
  | some (.ask o 7 k) => decide (o = ping) && answer (k 9) == some 4
  | _ => false)

-- A real consumer may discard the same suspension without forcing it.
def discard : Offer 1 := ⟨some [ping],[]⟩
#guard (discard.pipe (Q := Nat) ⟨[ping],[]⟩ action (fun _ => .ret 4)).bind answer == some 4
#guard (plain.pass (P := Nat) (Q := Nat) requested (fun _ => Trace.ret 6)
  (fun x => .ret x)).bind answer == some 6

-- Shared interval constraints and effect demands must both hold.
def useId : Site.Use 1 := ⟨plain,.var 0,.var 0,requested,.atom .int,.atom .int⟩
def variance : Interval.Center.Declarations := fun _ => .covariant
#guard (Site.solve variance [] [useId]).isSome
#guard (Site.solve variance [] [useId,{useId with domain := .atom .str}]).isNone
#guard (Site.solve variance [] [{useId with expected := ⟨[ping],[]⟩}]).isNone
#guard Site.generic variance [] [{useId with domain := .var 1, result := .var 1}] [1]
#guard !Site.generic variance [] [useId] [0]

-- The same operation arrives from both sides of a cast.
def collision (mask : Permission) (test : Nat → Bool) : Expr [] .atom 1 :=
  Expr.probe (.fn (.ask sub 9)) (.ask sub 7) (.var .here) mask sub test

#guard answer (collision .hidden yes).run == some 7
#guard (match (collision .hidden (· == 9)).run with
  | .ask o 7 k => decide (o = debtPing) &&
    (match k 5 with
     | .ask u 9 _ => decide (u = ping)
     | _ => false)
  | _ => false)
#guard (match (collision .glob (· == 9)).run with
  | .ask o 7 k => decide (o = ping) && answer (k 5) == some 9
  | _ => false)

-- A pair hides a latent callback. A nested glob cannot remove its outer protection.
def stored : Expr [] .atom 2 :=
  .handle sub yes
    (.bind (.pair (.lit 0) (.fn (a := .atom) (.ask sub 42)))
      (.region .hidden (.region .glob
        (.handle sub yes (.pipe (.lit 3) (.snd (.var .here))) (.lit 99)))))
    (.var .here)
#guard answer stored.run == some 42

-- A callback supplied on the inside travels backwards through an
-- imported function. Its request bypasses the imported handler.
def backwards : Expr [] .atom 1 :=
  .bind (.fn (a := .plain .atom .atom)
    (.handle sub yes (.pipe (.lit 3) (.var .here)) (.lit 99)))
    (.region .hidden (.handle sub yes
      (.pipe (.fn (.ask sub 7)) (.var .here)) (.var .here)))
#guard answer backwards.run == some 7

-- Shallow hit, forwarding on payload miss, and two resumptions.
def twice : Trace 1 Nat := .ask ping 1 (fun _ => .ask ping 2 .ret)
#guard (match twice.handle ping yes .ret (fun _ k => k 0) with
  | .ask o 2 k => decide (o = ping) && answer (k 8) == some 8
  | _ => false)
#guard (match twice.handle ping (· == 2) .ret (fun x _ => .ret (10+x)) with
  | .ask o 1 k => decide (o = ping) && answer (k 3) == some 12
  | _ => false)
#guard answer (action.handle ping yes .ret
  (fun _ k => (k 1).bind fun x => (k 2).bind fun y => .ret (x+y))) == some 3

-- Both constructing and running the callback emit sub. The local
-- request stays raw, then resumption reveals the protected request.
def producer : Expr [] (.plain .atom .atom) 0 :=
  .bind (.ask sub 3) (.fn (.send sub (.var .here)))

#guard (match producer.imported .hidden with
  | .ask o 3 k => decide (o = protectedPing) &&
    (match k 0 with
     | .ret f =>
       (match (Offer.mk none [protectedPing]).pipe (Q := Nat)
                (demandFor [protectedPing] [ping]) action f with
        | some (.ask u 7 r) => decide (u = ping) &&
          (match r 12 with
           | .ask v 12 _ => decide (v = protectedPing)
           | _ => false)
        | _ => false)
     | _ => false)
  | _ => false)

end Fresh.Effect.Tests

#print axioms Fresh.Effect.Mark.ext
#print axioms Fresh.Effect.move_self
#print axioms Fresh.Effect.move_comp
#print axioms Fresh.Effect.roundtrip
#print axioms Fresh.Effect.move_injective
#print axioms Fresh.Effect.relative
#print axioms Fresh.Effect.dispatch_iff
#print axioms Fresh.Effect.shift
#print axioms Fresh.Effect.debt
#print axioms Fresh.Effect.permitted
#print axioms Fresh.Effect.denied
#print axioms Fresh.Effect.visible_exact
#print axioms Fresh.Effect.Trace.bind_ret
#print axioms Fresh.Effect.Trace.assoc
#print axioms Fresh.Effect.Trace.map_bind
#print axioms Fresh.Effect.Trace.map_id
#print axioms Fresh.Effect.Trace.map_comp
#print axioms Fresh.Effect.Trace.map_handle
#print axioms Fresh.Effect.Trace.Fits.mono
#print axioms Fresh.Effect.Trace.Fits.bind
#print axioms Fresh.Effect.carry_comp
#print axioms Fresh.Effect.carry_self
#print axioms Fresh.Effect.cross_comp
#print axioms Fresh.Effect.cross_self
#print axioms Fresh.Effect.cross_back
#print axioms Fresh.Effect.carry_back
#print axioms Fresh.Effect.force_cross
#print axioms Fresh.Effect.force_ask
#print axioms Fresh.Effect.omitted_exact
#print axioms Fresh.Effect.action_exact
#print axioms Fresh.Effect.post_force_not_omitted
#print axioms Fresh.Effect.Handles.weaken
#print axioms Fresh.Effect.force_valid
#print axioms Fresh.Effect.cast_sound
#print axioms Fresh.Effect.universal_cast
#print axioms Fresh.Effect.strict_semantics
#print axioms Fresh.Effect.force_identity
#print axioms Fresh.Effect.included_exact
#print axioms Fresh.Effect.Offer.check_exact
#print axioms Fresh.Effect.Offer.insert_exact
#print axioms Fresh.Effect.Offer.sound
#print axioms Fresh.Effect.Offer.pass_exact
#print axioms Fresh.Effect.Offer.pass_sound
#print axioms Fresh.Effect.Offer.pipe_sound
#print axioms Fresh.Effect.Offer.ordinary_pipe
#print axioms Fresh.Effect.Site.compile_exact
#print axioms Fresh.Effect.Site.solve_sound
#print axioms Fresh.Effect.Site.solve_exact
#print axioms Fresh.Effect.Site.generic_exact
#print axioms Fresh.Effect.Env.put_across
#print axioms Fresh.Effect.Env.compose
#print axioms Fresh.Effect.separate
#print axioms Fresh.Effect.fresh
#print axioms Fresh.Effect.Distinct.leftPart
#print axioms Fresh.Effect.Distinct.rightPart
#print axioms Fresh.Effect.Distinct.inside
#print axioms Fresh.Effect.allocated
#print axioms Fresh.Effect.cross_bind
#print axioms Fresh.Effect.plain_app
#print axioms Fresh.Effect.consumer_app
#print axioms Fresh.Effect.Expr.correct
#print axioms Fresh.Effect.Expr.closed
#print axioms Fresh.Effect.descends
#print axioms Fresh.Effect.exposed_exact
#print axioms Fresh.Effect.capture_exact
#print axioms Fresh.Effect.apart
#print axioms Fresh.Effect.Trace.skip
#print axioms Fresh.Effect.Trace.bypass
#print axioms Fresh.Effect.Trace.split_force
#print axioms Fresh.Effect.Home.put
#print axioms Fresh.Effect.Home.value
#print axioms Fresh.Effect.Trace.Fits.same
#print axioms Fresh.Effect.Trace.Fits.handleSame
#print axioms Fresh.Effect.Outside.l
#print axioms Fresh.Effect.Outside.r
#print axioms Fresh.Effect.Outside.inside
#print axioms Fresh.Effect.Based.apart
#print axioms Fresh.Effect.Expr.local_origin
#print axioms Fresh.Effect.Expr.caller
#print axioms Fresh.Effect.Trace.bind_congr
#print axioms Fresh.Effect.Expr.probe_exact
#print axioms Fresh.Effect.Expr.probe_closed
#print axioms Fresh.Effect.remaining_exact
#print axioms Fresh.Effect.checkArm_exact
#print axioms Fresh.Effect.protected_remains
#print axioms Fresh.Effect.Trace.Fits.handle_bound
#print axioms Fresh.Effect.least_output
#print axioms Fresh.Effect.pipe_inferred
#print axioms Fresh.Effect.Site.solved_insert
#print axioms Fresh.Effect.Site.admissible_exact
#print axioms Fresh.Effect.Site.semantic_exact
#print axioms Fresh.Effect.moved_exact
#print axioms Fresh.Effect.included_moved
#print axioms Fresh.Effect.check_across
#print axioms Fresh.Effect.insert_across
#print axioms Fresh.Effect.Trace.Fits.cross_iff
#print axioms Fresh.Effect.imported_bound
#print axioms Fresh.Effect.Expr.escape_exact
#print axioms Fresh.Effect.Expr.imported_origin
#print axioms Fresh.Effect.Expr.adapter_isolation

namespace Fresh.Effect.OpenTests

def leftKey : Request := ⟨7,[.var 0],1⟩
def rightKey : Request := ⟨7,[.var 1],1⟩
def sibling : Request := ⟨7,[.var 0],2⟩
def outside : Request := ⟨8,[.var 0],1⟩

def both : Source [] .atom := .send rightKey (.send leftKey (.lit 5))
def together : Source [] .atom := .handle leftKey.key .total both (.var .here)
def ids (e : Source [] .atom) :=
  e.lower.map fun p => p.rows.events.parents

def putGet : Signature := fun k _ => ⟨k.op == 1,k.op == 2⟩
def echo : Signature := fun _ _ => ⟨true,true⟩

-- Two variables, one family slot. The two puts supply a | b.
-- The get adds the upper requirement a, without equating a with b.
#guard (both.lower.map fun p => p.rows.support) == some [7]
#guard (both.lower.map fun p => (p.rows.slot 7).map Occurrence.args) ==
  some [[.var 0],[.var 1]]
#guard ((Source.send sibling both).lower.map fun p =>
  p.rows.parameter putGet 7 0 (fun _ => 0) (fun _ => true)) ==
  some ⟨[.var 0,.var 1],[.var 0]⟩
#guard (together.lower.map fun p => p.rows.arms.map (fun a => a.parameter putGet 0)) ==
  some [⟨[.var 0,.var 1],[]⟩]
#guard ids together == some []
#guard ids (.handle leftKey.key .total (.send sibling both) (.var .here)) == some [7]
#guard ids (.handle leftKey.key (.partialArm fun _ => true) both (.lit 1)) == some [7]

def v : Interval.Center.Declarations := fun _ => .covariant
def fixed : Interval.Center.System :=
  [.within 0 [.atom .int] [.atom .int],.within 1 [.atom .str] [.atom .str]]
def need (d : Use) : Contracts := fun _ => [(0,d)]

#guard (together.check echo (fun _ => []) v fixed).isSome
#guard (together.check echo (need (.accept .any)) v fixed).isSome
#guard (together.check echo (need (.accept (.atom .int))) v fixed).isNone
#guard (together.check echo (need (.resume (.atom .int))) v fixed).isNone
#guard (together.check echo (need .forward) v fixed).isNone
#guard (together.check echo (need .forward) v [.same 0 1]).isSome

-- The callback is strict. The callee expects an action consumer.
-- Both the cast and the fresh boundary are inferred by lowering.
def callback : Source [] (.plain .atom .atom) :=
  .fn .omitted (.send leftKey (.var .here))
def invoke (ann : Input) : Source [] (.plain (.handler .atom .atom) .atom) :=
  .fn ann (.handle rightKey.key .total
    (.app (.var .here) (.lit 4))
    (.lit 99))
def testCall (ann : Input) : Source [] .atom :=
  .handle leftKey.key .total (.app (invoke ann) callback) (.var .here)

def result (e : Source [] .atom) := e.lower.bind fun p =>
  match p.execute with
  | .ret x => some (x : Nat)
  | _ => none

#guard ((testCall .omitted).lower.map fun p => p.sites) == some 1
#guard result (testCall .omitted) == some 4
#guard result (testCall (.listed [8])) == some 4
#guard result (testCall (.listed [7])) == some 99
#guard result (testCall .wildcard) == some 99
#guard ids (testCall .omitted) == some []
#guard ((testCall .omitted).lower.map fun p =>
  p.rows.arms.map (fun a => (a.parameter putGet 0).lower)) == some [[.var 0],[]]
#guard ((testCall .wildcard).lower.map fun p =>
  p.rows.arms.map (fun a => (a.parameter putGet 0).lower)) == some [[],[.var 0]]

def ignoreArg : Source [] (.plain .atom .atom) := .fn .omitted (.lit 2)
def suspended : Source [] (.handler .atom .atom) := .consumer .wildcard (.lit 2)
#guard ids (.app ignoreArg both) == some [7]
#guard ids (.app suspended both) == some []
#guard ids (.app (.snd (.pair (.lit 0) callback)) (.lit 3)) == some [7]
#guard ids (.app (.lit 2) (.lit 3)) == none
#guard ids (.handle leftKey.key .total both
  (.app (.var (.next .here)) (.lit 1))) == some [7]

-- T3 sees facts acquired via another member, but leaves tails open.
def start : Block.Definition := ⟨0,[.call 1],some [7]⟩
def back : Block.Definition := ⟨1,[.term both,.tail 5,.call 0],none⟩
def bad : Block.Definition := { back with body := [.term (.send outside both),.call 0] }
#guard (Block.finish [start,back]).isSome
#guard (Block.finish [back,start]).isSome
#guard (Block.finish [start,bad]).isNone
#guard (Block.finish [bad,start]).isNone
#guard (Block.finish [start,back]).any fun (_,facts) =>
  decide (8 ∈ Block.specialize facts 0 (fun _ => [8]))
#guard (Block.finish [⟨0,[.term together],some []⟩]).isSome

private def lookupRun (p name : Nat) :=
  if name = 4 ∧ (p = 7 ∨ p = 8) then some 92 else none

private def runDot : Dot.Site :=
  ⟨4,none,⟨[],fun _ _ => none⟩,lookupRun⟩

private def knownDot := {runDot with receiver := some []}
private def rolesDot (rs : List Nat) : Dot.Site :=
  {runDot with roles := ⟨rs,fun r _ => some (r+100)⟩}

#guard runDot.inferred both = some (.unique (.effect 7 92))
#guard runDot.inferred (.send sibling both) = some (.unique (.effect 7 92))
#guard runDot.inferred (.send outside both) = some .ambiguous
#guard runDot.inferred together = some (.unique .requireField)
#guard knownDot.inferred together = some .missing
#guard knownDot.inferred (.handle leftKey.key (.partialArm fun _ => true) both (.lit 1)) =
  some (.unique (.effect 7 92))
#guard runDot.inferred (.handle leftKey.key .total (.send sibling both) (.var .here)) =
  some (.unique (.effect 7 92))
#guard runDot.resolve [7,8] = runDot.resolve [8,7,8]
#guard runDot.resolve [7,7] = .unique (.effect 7 92)
#guard (rolesDot [5,5]).resolve [7,8] = .unique (.role 5 105)
#guard (rolesDot [5,6]).resolve [7] = .ambiguous
#guard ({rolesDot [5,6] with receiver := some [.field]} : Dot.Site).resolve [7,8] =
  .unique (.direct .field)
#guard ({rolesDot [5] with receiver := some [.member 1 9,.field]} : Dot.Site).resolve [7] =
  .ambiguous

private def imported := (Groups.one (home 1) outside).merge (Groups.one (home 1) leftKey)
#guard runDot.resolve (Dot.parents imported ((home 1).entered 0 (.only [7]))) =
  .unique (.effect 7 92)
#guard runDot.resolve (Dot.parents imported ((home 1).entered 0 .hidden)) =
  .unique .requireField
#guard runDot.resolve (Dot.parents imported ((home 1).entered 0 .glob)) = .ambiguous

#guard (Block.finish [start,back]).map (fun (_,facts) =>
  runDot.resolve (Dot.Site.known facts 0)) = some (.unique (.effect 7 92))
#guard (Block.finish [back,start]).map (fun (_,facts) =>
  runDot.resolve (Dot.Site.known facts 0)) = some (.unique (.effect 7 92))

private def runBody (ann : Input) (d : Nat) : Option Dot.Site.Body :=
  if d = 92 then some ⟨.handler .atom .atom,.consumer ann
    (.handle leftKey.key .total (.var .here) (.lit 99))⟩ else none

private def runMethod (ann : Input) (e : Source [] .atom) :=
  (runDot.call (runBody ann) e .atom).bind fun p =>
    match p.execute with
    | .ret x => some (x : Nat)
    | _ => none

#guard runMethod .wildcard both = some 99
#guard runMethod .omitted both = none
#guard (runDot.call (runBody .wildcard) (.send outside both) .atom).isNone
#guard (runDot.call (runBody .wildcard) together .atom).isNone
#guard (runDot.call (fun _ => none) both .atom).isNone

end Fresh.Effect.OpenTests

#print axioms Yulang.Methods.select_ambiguous_iff
#print axioms Fresh.Effect.Dot.parents_exact
#print axioms Fresh.Effect.Dot.distinct
#print axioms Fresh.Effect.Dot.merged
#print axioms Fresh.Effect.Dot.after_arm
#print axioms Fresh.Effect.Dot.at_home
#print axioms Fresh.Effect.Dot.hidden_parent
#print axioms Fresh.Effect.Dot.Site.choices_exact
#print axioms Fresh.Effect.Dot.Site.resolve_exact
#print axioms Fresh.Effect.Dot.Site.congr
#print axioms Fresh.Effect.Dot.Site.row_exact
#print axioms Fresh.Effect.Dot.Site.inferred_exact
#print axioms Fresh.Effect.Dot.Site.known_exact
#print axioms Fresh.Effect.Dot.Site.finish_exact
#print axioms Fresh.Effect.Dot.Site.reordered
#print axioms Fresh.Effect.Dot.Site.declaration_exact
#print axioms Fresh.Effect.Dot.Site.call_exact
#print axioms Fresh.Effect.Dot.Site.execution
#print axioms Fresh.Effect.Dot.work_bound
#print axioms Fresh.Effect.Dot.Feedback.answer_exact
#print axioms Fresh.Effect.Dot.Feedback.probe_exact
#print axioms Fresh.Effect.Dot.Feedback.Lookup.unique
#print axioms Fresh.Effect.Dot.Feedback.partition
#print axioms Fresh.Effect.Dot.Feedback.progress
#print axioms Fresh.Effect.Dot.Feedback.run_sound
#print axioms Fresh.Effect.Dot.Feedback.run_exact
#print axioms Fresh.Effect.Dot.Feedback.Resolves.sites
#print axioms Fresh.Effect.Dot.Feedback.Resolves.bound
#print axioms Fresh.Effect.Dot.Feedback.Resolves.terminal
#print axioms Fresh.Effect.Dot.Feedback.Resolves.reordered
#print axioms Fresh.Effect.Dot.Feedback.reordered
#print axioms Fresh.Effect.Dot.Feedback.Resolves.history
#print axioms Fresh.Effect.Dot.Feedback.Resolves.visible
#print axioms Fresh.Effect.Dot.Feedback.no_bootstrap
#print axioms Fresh.Effect.Dot.Feedback.Resolves.unchanged
#print axioms Fresh.Effect.Dot.Feedback.publish_exact
#print axioms Fresh.Effect.Dot.Feedback.principal
#print axioms Fresh.Effect.Dot.Feedback.solve_sound
#print axioms Fresh.Effect.Dot.Feedback.solve_exact

namespace Fresh.Effect.Dot.Feedback.Examples
open Block (Member)

private def methods (p i : Nat) : Option Nat :=
  [((7,4),2),((8,4),3),((8,5),4)].lookup (p,i)

private def watch (producer name : Nat) : Watch :=
  ⟨0,producer,.atom .int,9,⟨name,none,⟨[],fun _ _ => none⟩,methods⟩⟩

private def loop (hs : List Block.Head) (ann : Option (List Nat) := none) : List Member :=
  [⟨0,[],[1],ann⟩,⟨1,hs,[0],none⟩,⟨2,[.known 8],[0],none⟩,
   ⟨3,[],[],none⟩,⟨4,[],[],none⟩]

private def one := [watch 1 4]
private def both := one ++ [watch 1 5]
private def seed := loop [.known 7]
private def plan := (run seed both).plan

#guard plan.map Prod.snd == [(7,2),(8,4)]
#guard (run seed both).rounds == 2
#guard (run seed both.reverse).plan.map Prod.snd == [(7,2),(8,4)]
#guard (run (loop [.known 7,.known 8]) one).plan.isEmpty
#guard (run (loop [.tail 7]) one).plan.isEmpty
#guard (run (loop []) one).plan.isEmpty
#guard !(Block.validate (rows (loop [.known 7] (some [7])) plan))
#guard Block.validate (rows (loop [.known 7] (some [7,8])) plan)
#guard match answer (Block.snapshot (rows seed plan)) (watch 1 4) with
  | .ambiguous => true
  | _ => false

private def base (bad : Bool) : Interval.Scc.Program :=
  ⟨fun _ => .covariant,[0,1,2,3,4],[],fun i =>
    if bad && i == 2 then .atom .bool else .atom .int,
    fun i => if i = 1 then [.le (.atom .int) (.var 1)] else [],
    [⟨2,0,.atom .int,.var 2⟩]⟩

#guard (stage (base false) one []).members 0 == [0]
#guard (stage (base false) one (run seed one).plan).members 0 == [0,2]
#guard (publish (base false) seed one).isSome
#guard (publish (base true) seed one).isNone
#guard (publish (base false) (loop []) one).isNone

end Fresh.Effect.Dot.Feedback.Examples

#print axioms Fresh.Effect.Permission.by_parent
#print axioms Fresh.Effect.Events.unique
#print axioms Fresh.Effect.Events.parent_iff
#print axioms Fresh.Effect.Events.bucket_iff
#print axioms Fresh.Effect.Events.grouped_exact
#print axioms Fresh.Effect.Events.after_arm
#print axioms Fresh.Effect.Events.sibling_survives
#print axioms Fresh.Effect.Place.zone_entered
#print axioms Fresh.Effect.Groups.together
#print axioms Fresh.Effect.Groups.empty_none
#print axioms Fresh.Effect.Groups.one_exact
#print axioms Fresh.Effect.Groups.merge_exact
#print axioms Fresh.Effect.Groups.events_exact
#print axioms Fresh.Effect.Groups.capture_exact
#print axioms Fresh.Effect.Groups.subtract_exact
#print axioms Fresh.Effect.Groups.handled_all
#print axioms Fresh.Effect.Parameter.receive_union
#print axioms Fresh.Effect.Parameter.resume_intersection
#print axioms Fresh.Effect.Parameter.receive_upper
#print axioms Fresh.Effect.Parameter.forward_exact
#print axioms Fresh.Effect.Groups.parameter_merge
#print axioms Fresh.Effect.Groups.arm_exact
#print axioms Fresh.Effect.Groups.captured_parameter
#print axioms Fresh.Effect.Comparison.safe
#print axioms Fresh.Effect.Comparison.independent
#print axioms Fresh.Effect.Comparison.echo
#print axioms Fresh.Effect.Comparison.strict
#print axioms Fresh.Effect.Comparison.no_mixed_store
#print axioms Fresh.Effect.Use.generate_exact
#print axioms Fresh.Effect.Contracts.exact_constraints
#print axioms Fresh.Effect.Contracts.solve_sound
#print axioms Fresh.Effect.Contracts.solve_exact
#print axioms Fresh.Effect.Models.combine_ok
#print axioms Fresh.Effect.Bounds.seq
#print axioms Fresh.Effect.force_bound
#print axioms Fresh.Effect.Bounds.handle
#print axioms Fresh.Effect.Related.put
#print axioms Fresh.Effect.Related.value
#print axioms Fresh.Effect.Source.apply_exact
#print axioms Fresh.Effect.Source.lower_exact
#print axioms Fresh.Effect.Plan.inferred
#print axioms Fresh.Effect.Plan.concrete
#print axioms Fresh.Effect.Plan.absent
#print axioms Fresh.Effect.Source.inferred
#print axioms Fresh.Effect.Source.check_exact
#print axioms Fresh.Effect.Source.checked_execution
#print axioms Fresh.Effect.Block.supported
#print axioms Fresh.Effect.Block.snapshot_model
#print axioms Fresh.Effect.Block.snapshot_exact
#print axioms Fresh.Effect.Block.forced_congr
#print axioms Fresh.Effect.Block.read_exact
#print axioms Fresh.Effect.Block.validate_exact
#print axioms Fresh.Effect.Block.order_independent
#print axioms Fresh.Effect.Block.specialize_exact
#print axioms Fresh.Effect.Block.instantiate_exact
#print axioms Fresh.Effect.Block.later_tail
#print axioms Fresh.Effect.Block.visible_exact
#print axioms Fresh.Effect.Block.collect_exact
#print axioms Fresh.Effect.Block.describe_exact
#print axioms Fresh.Effect.Block.finish_exact
#print axioms Fresh.Effect.Block.execution_visible

namespace Fresh.Effect.StateTests
open Fresh.Interval.Named (Term)

def state : Cell := ⟨7,1,2,by decide,0⟩
def put {Γ : List Shape} (t : Term) : Source Γ .atom := .send ⟨7,[t],1⟩ (.lit 0)
def get {Γ : List Shape} (t : Term) : Source Γ .atom := .send ⟨7,[t],2⟩ (.lit 0)
def action (a c : Term) : Source [] .atom := .bind (put a) (get c)
def int : Term := .atom .int
def str : Term := .atom .str
def v : Interval.Center.Declarations := fun _ => .covariant

def view (e : Source [] .atom) :=
  (state.prepare e [] [10]).map fun q => q.bounds.endpoints q.center

#guard view (put (.var 0)) == some ⟨[.var 0,.var 11],[.var 11]⟩
#guard view (get (.var 0)) == some ⟨[.var 11],[.var 11,.var 0]⟩
#guard view (action (.var 0) (.var 1)) == some ⟨[.var 0,.var 11],[.var 11,.var 1]⟩
#guard view (action int int) == some ⟨[int,.var 11],[.var 11,int]⟩
#guard (state.prepare (.send ⟨8,[.var 12],1⟩ (put int)) [] []).any (fun q =>
  q.center > 12 && q.bounds == Parameter.put int)
#guard (state.prepare (get (.app "box" (.var 6))) [.within 9 [] []] []).any
  (fun q => q.center > 9)

def fits (e : Source [] .atom) :=
  (state.prepare e [] []).any fun q => (q.infer v).isSome

#guard fits (action int .any)
#guard !fits (action .any int)
#guard !fits (action int str)
#guard fits (.bind (put int) (put str))

-- A late read narrows the original table instead of inspecting a
-- single previously chosen witness.
def lateRead (t : Term) :=
  (state.prepare (put int) [] []).any fun q =>
    (q.infer v).any fun out => (Interval.Center.extend v out [.within q.center [] [t]]).isSome

#guard lateRead int
#guard lateRead .any
#guard !lateRead str

def handleBoth (x : Source [] .atom) : Source [] .atom :=
  .handle state.read .total (.handle state.write .total x (.lit 0)) (.lit 1)

-- Explicit shared-storage demand versus two arms that discard input.
#guard ((handleBoth (action int str)).check state.modes (fun _ => []) v []).isSome
#guard ((handleBoth (action int str)).check state.modes (fun _ => [(0,.store 3)]) v []).isNone
#guard ((handleBoth (action int .any)).check state.modes (fun _ => [(0,.store 3)]) v []).isSome

-- A local write returned with a negative weight is outside this
-- handler's position, even though its parent and operation match.
def below (ann : Input) : Source [] .atom :=
  .app (Source.consumer (a := .atom) ann (put str)) (.lit 0)
#guard fits (.bind (below .omitted) (get int))
#guard !fits (.bind (below .wildcard) (get int))

end Fresh.Effect.StateTests

#print axioms Fresh.Effect.Parameter.stores_exact
#print axioms Fresh.Effect.Parameter.endpoints_exact
#print axioms Fresh.Effect.Parameter.put_exact
#print axioms Fresh.Effect.Parameter.get_exact
#print axioms Fresh.Effect.Parameter.merge_stores
#print axioms Fresh.Effect.Parameter.state_interval
#print axioms Fresh.Effect.Parameter.same_endpoint
#print axioms Fresh.Effect.Parameter.stored_forward
#print axioms Fresh.Effect.Groups.shared_center
#print axioms Fresh.Effect.Cell.sides
#print axioms Fresh.Effect.Cell.interval_exact
#print axioms Fresh.Effect.Cell.combine
#print axioms Fresh.Effect.Cell.cross
#print axioms Fresh.Effect.Cell.clauses_exact
#print axioms Fresh.Effect.Cell.arms_exact
#print axioms Fresh.Effect.StateProblem.fresh
#print axioms Fresh.Effect.StateProblem.system_exact
#print axioms Fresh.Effect.StateProblem.allocate_exact
#print axioms Fresh.Effect.StateProblem.principal
#print axioms Fresh.Effect.StateProblem.extend_exact
#print axioms Fresh.Effect.StateProblem.one_each
#print axioms Fresh.Effect.Cell.fresh_for_row
#print axioms Fresh.Effect.Cell.problem_exact
#print axioms Fresh.Effect.Cell.prepared

namespace Fresh.Effect.HandlerTests
open Fresh.Interval.Named (Term)

def writer : LoopArm := ⟨⟨7,11⟩,.bind (.input .payload) (.localVar 0),.input .unit⟩
def reader : LoopArm := ⟨⟨7,3⟩,.input .current,
  .bind (.input .current) (.bind (.input .payload) (.localVar 1))⟩
def loop : StateHandler := ⟨reader,writer⟩
def ids (h : StateHandler) := h.infer.map fun s => (s.parent,s.put,s.get,s.index)

#guard ids loop == some (7,11,3,0)
#guard ids ⟨writer,reader⟩ == ids loop
#guard (ids ⟨{writer with key := ⟨8,11⟩},reader⟩).isNone
#guard (ids ⟨{writer with key := reader.key},reader⟩).isNone
#guard (ids ⟨{writer with next := .input .current},reader⟩).isNone
#guard (ids ⟨writer,{reader with reply := .input .payload}⟩).isNone
#guard (ids ⟨writer,{writer with key := reader.key}⟩).isNone

def int : Term := .atom .int
def str : Term := .atom .str
def kind (x : Nat) : Base := if x = 5 then .str else .int
def v : Interval.Center.Declarations := fun _ => .covariant
def accepts (xs : StateAction) (initial := 1) :=
  (xs.prepare kind 0 loop initial [] []).any fun q => (q.infer v).isSome

#guard accepts (.get int .done)
#guard !accepts (.get int .done) 5
#guard accepts (.put 5 (.put 2 (.get .any .done)))
#guard !accepts (.put 5 (.put 2 (.get int .done)))
#guard accepts (.put 5 (.get str .done)) 5
#guard !accepts (.get str (.put 5 .done))
#guard accepts (.put 5 (.get (.var 0) .done))
#guard ((StateAction.get (.var 10) (.put 5 (.get int .done))).prepare kind 0 loop 1 [] []).any
  fun q => q.center > 10 && q.bounds == ⟨[int,str],[.var 10,int]⟩

def visible (k : Request) : Source [] .atom := .send k (.lit 1)
#guard (loop.prepare (visible ⟨7,[],11⟩) int [] []).isNone
#guard (loop.prepare (visible ⟨7,[int,str],3⟩) int [] []).isNone
#guard (loop.prepare (visible ⟨7,[],4⟩) (.var 8) [] []).any
  fun q => q.center > 8 && q.bounds == Parameter.put (.var 8)
#guard (loop.prepare (visible ⟨9,[],11⟩) int [] []).isSome

-- The actual compiled source returns all four answers and the last value.
def program : StateAction := .get int (.put 2 (.put 4 (.get int .done)))
def observed : Option (Nat × Nat × Nat × Nat × Nat) := do
  let s ← loop.infer
  let p ← (program.source s kind 0).lower
  match loop.run (home _) 0 p.execute 1 with
  | .ret ((a,b,c,d,_),last) => some (a,b,c,d,last)
  | .ask .. => none

#guard accepts program
#guard observed == some (1,0,0,4,4)

-- Both keys are handled inside. The outer loop sees no update.
def nested : Option (Nat × Nat × Nat) := do
  let p ← (Source.bind (visible ⟨7,[int],11⟩)
    (Source.send ⟨7,[int],3⟩ (.lit 0))).lower
  let inner := loop.run (home _) 0 p.execute 4
  match loop.run (home _) 0 inner 9 with
  | .ret ((value,inside),outside) => some (value,inside,outside)
  | .ask .. => none

#guard nested == some (1,1,9)

-- The two resumptions of an external request see the same snapshot.
def suspended (o : Mark 1) : Trace 1 Nat :=
  .ask (raw writer.key) 4 fun _ => .ask o 5 fun reply =>
    if reply = 0 then .ask (raw reader.key) 0 .ret
    else .ask (raw writer.key) reply fun _ => .ask (raw reader.key) 0 .ret

def branch (o : Mark 1) (answer : Nat) :=
  match loop.run (home 1) 0 (suspended o) 1 with
  | .ask other x k =>
    match k answer with
    | .ret (read,last) =>
      decide (other = o) && x == 5 && read == last && read == (if answer = 0 then 4 else answer)
    | _ => false
  | _ => false

#guard branch (raw ⟨7,4⟩) 0
#guard branch (raw ⟨8,11⟩) 9
#guard branch ⟨writer.key,fun _ => -1⟩ 0
#guard branch ⟨reader.key,fun _ => 1⟩ 8

end Fresh.Effect.HandlerTests

#print axioms Fresh.Effect.Argument.symbolic
#print axioms Fresh.Effect.LoopArm.flow_exact
#print axioms Fresh.Effect.StateHandler.infer_exact
#print axioms Fresh.Effect.StateHandler.dispatch_exact
#print axioms Fresh.Effect.StateHandler.write
#print axioms Fresh.Effect.StateHandler.read
#print axioms Fresh.Effect.StateHandler.pass
#print axioms Fresh.Effect.StateHandler.overwrite
#print axioms Fresh.Effect.StateHandler.residual
#print axioms Fresh.Effect.StateHandler.outside
#print axioms Fresh.Effect.Cell.unary_exact
#print axioms Fresh.Effect.Cell.initialized_exact
#print axioms Fresh.Effect.StateHandler.prepare_exact
#print axioms Fresh.Effect.StateHandler.checked
#print axioms Fresh.Effect.StateHandler.preserves
#print axioms Fresh.Effect.StateAction.lower
#print axioms Fresh.Effect.StateAction.fits
#print axioms Fresh.Effect.StateAction.unary
#print axioms Fresh.Effect.StateAction.execute
#print axioms Fresh.Effect.StateAction.valid
#print axioms Fresh.Effect.StateAction.prepare_exact
#print axioms Fresh.Effect.StateAction.principal
#print axioms Fresh.Effect.StateAction.checked

namespace Fresh.Effect.PayloadTests
open Fresh.Interval.Named (Term)
open Payload (Inputs)

def writer : LoopArm := ⟨⟨7,1⟩,.input .payload,.input .unit⟩
def reader : LoopArm := ⟨⟨7,2⟩,.input .current,.input .current⟩
def state : StateHandler := ⟨reader,writer⟩
def kind (x : Nat) : Base := if x = 5 then .str else .int
def config : Inputs := ⟨state,kind,0,1,[],[]⟩
def v : Interval.Center.Declarations := fun _ => .covariant
def int : Term := .atom .int
def str : Term := .atom .str
def get {Γ} (t : Term) : Source Γ .atom := .send ⟨7,[t],2⟩ (.lit 0)
def put {Γ} (t : Term) (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[t],1⟩ x
def accepts (x : Source [] .atom) (i := config) := (x.inferState i v).isSome
def types (x : Source [] .atom) : Option (List Term) := (x.inferState config v).map (·.result)
def observe (x : Source [] .atom) (i := config) : Option (Nat × Nat) := do
  let _ ← x.inferState i v
  let p ← x.lower
  match i.loop.run (home _) i.unit p.execute i.initial with
  | .ret pair => some pair
  | .ask .. => none

-- Same request annotation and row, different actual payloads.
#guard accepts (put int (.lit 2))
#guard !accepts (put int (.lit 5))
#guard accepts (put str (.lit 5))
#guard !accepts (put str (.lit 2))
#guard !accepts (put int (put int (.lit 2)))
#guard !accepts (.send ⟨7,[int],2⟩ (.lit 2))
#guard types (put int (.lit 2)) == some [.app "()" .any]
#guard !accepts (get str)
#guard accepts (get str) {config with initial := 5}
#guard !accepts (.send ⟨7,[],1⟩ (.lit 2))
#guard !accepts (get int) {config with loop := ⟨reader,reader⟩}

def choose {Γ} : Source Γ .atom := .branch (· == 1) (get int) (.lit 2) (.lit 5)
def update : Source [] .atom :=
  .bind (get int) (.bind (put int (.branch (· == 1) (.var .here) (.lit 2) (.lit 4))) (get int))

#guard types choose == some [int,str]
#guard !accepts (put int choose)
#guard accepts (put .any (.branch (· == 1) (.lit 1) (.lit 2) (.lit 5)))
#guard observe update == some (2,2)
#guard !accepts (.app (.lit 1) (.lit 2))
#guard observe update {config with initial := 3} == some (4,4)
#guard !accepts (.bind (get .any) (put int (.var .here)))
#guard !accepts (.bind (get int) (put str (.var .here)))
#guard accepts (.bind (get (.var 7)) (put int (.var .here)))
#guard !accepts (.bind (get (.var 7)) (put int (.var .here))) {config with base := [.le str (.var 7)]}

-- A write inferred from a variable is constrained by the actual
-- payload. The shared center and this argument are separate names.
def late (bound : Term) :=
  ((put (.var 8) (.lit 2)).inferState config v).any fun ans =>
    ans.center > 8 && (Interval.Center.extend v ans.table [.le (.var 8) bound]).isSome

#guard late int
#guard late .any
#guard !late str

-- Higher-order specialization, closures chosen by a branch, and
-- automatic coercion of a strict function to a consumer.
def store : Source [] (.plain .atom .atom) := .fn .omitted (put int (.var .here))
def callTwice : Source [] (.plain (.plain .atom .atom) .atom) :=
  .fn .wildcard (.bind (.app (.var .here) (.lit 2) : Source _ .atom)
    (.app (.var (.next .here)) (.lit 3)))
def forceArg : Source [] (.plain (.handler .atom .atom) .atom) :=
  .fn .wildcard (.app (.var .here) (get int))
def selected : Source [] (.plain .atom .atom) :=
  .branch (· == 0) (.lit 0) store (.fn .omitted (put str (.var .here)))

#guard observe (.app callTwice store) == some (0,3)
#guard !accepts (.app selected (.lit 2))
#guard observe (.app forceArg store) == some (0,1)
#guard !accepts (.app forceArg (Source.fn (a := .atom) .omitted (put str (.var .here))))
#guard observe (put int (.fst (.pair (get int) (.lit 5)))) == some (0,1)
#guard !accepts (put int (.snd (.pair (get int) (.lit 5))))

-- At a protected position an equal key has an unconstrained answer.
def under (ann : Input) : Source [] .atom :=
  .app (Source.consumer (a := .atom) ann (get int)) (.lit 0)

#guard types (under .omitted) == some [.any]
#guard types (under .wildcard) == some [int]
#guard !accepts (put int (under .omitted))
#guard accepts (put int (under (.listed [7])))

-- A non-state arm actually uses its captured continuation twice.
-- The first resumption writes 4. The second reads the updated state.
def flip : Key := ⟨9,0⟩
def fork (arg : Nat) : Source [] .atom :=
  .bind (.send ⟨9,[],0⟩ (.lit 0))
    (.branch (· == 1) (.var .here) (put int (.lit arg)) (get int))
def twice : Source [.atom,.plain .atom .atom] .atom :=
  .bind (.app (.var (.next .here)) (.lit 1) : Source _ .atom)
    (.app (.var (.next (.next .here))) (.lit 2))
def replay (arg : Nat) : Source [] .atom := .handle flip .total (fork arg) twice

#guard observe (replay 4) == some (4,4)
#guard !accepts (replay 5)
#guard types (replay 4) == some [.app "()" .any,int,.app "()" .any,int]
#guard !accepts (.handle flip .total (fork 4) (put int (.var .here)))
#guard accepts (fork 4)
#guard !accepts (put int (.send ⟨9,[],0⟩ (.lit 0)))
#guard !accepts (.handle reader.key .total (get int) (.lit 2))
#guard (get (.var 12)).inferState config v |>.any (fun ans => ans.center > 12)

end Fresh.Effect.PayloadTests

#print axioms Fresh.Effect.Plan.branch_bound
#print axioms Fresh.Effect.Cell.Client.mono
#print axioms Fresh.Effect.Cell.Client.left
#print axioms Fresh.Effect.Cell.Client.right
#print axioms Fresh.Effect.Cell.Client.bind
#print axioms Fresh.Effect.Cell.Client.handle
#print axioms Fresh.Effect.Payload.token_eval
#print axioms Fresh.Effect.Payload.token_unit
#print axioms Fresh.Effect.Payload.Match.put
#print axioms Fresh.Effect.Payload.both_exact
#print axioms Fresh.Effect.Payload.same_one
#print axioms Fresh.Effect.Payload.Agrees.pure
#print axioms Fresh.Effect.Payload.Agrees.seq
#print axioms Fresh.Effect.Payload.same_union
#print axioms Fresh.Effect.Payload.Agrees.both
#print axioms Fresh.Effect.Payload.require_exact
#print axioms Fresh.Effect.Payload.request_exact
#print axioms Fresh.Effect.Payload.caught_exact
#print axioms Fresh.Effect.Payload.Match.arm
#print axioms Fresh.Effect.Payload.Certified.pure
#print axioms Fresh.Effect.Payload.Tracks.put
#print axioms Fresh.Effect.Payload.Tracks.value
#print axioms Fresh.Effect.Payload.Certified.seq
#print axioms Fresh.Effect.Payload.live_union
#print axioms Fresh.Effect.Payload.Certified.branch
#print axioms Fresh.Effect.Payload.Certified.catchArm
#print axioms Fresh.Effect.Payload.World.reaches
#print axioms Fresh.Effect.Payload.request_sound
#print axioms Fresh.Effect.Payload.live_force
#print axioms Fresh.Effect.Payload.Program.apply_core
#print axioms Fresh.Effect.Source.analyze_core
#print axioms Fresh.Effect.Source.analyze_exact
#print axioms Fresh.Effect.Payload.Job.correspondence
#print axioms Fresh.Effect.Payload.Job.prepare_exact
#print axioms Fresh.Effect.Payload.Job.infer_some
#print axioms Fresh.Effect.Payload.Job.principal
#print axioms Fresh.Effect.Payload.Job.witness
#print axioms Fresh.Effect.Payload.Job.client
#print axioms Fresh.Effect.Payload.Job.typed
#print axioms Fresh.Effect.Payload.Job.safe
#print axioms Fresh.Effect.Source.job_exact
#print axioms Fresh.Effect.Source.state_principal
#print axioms Fresh.Effect.Source.state_witness
#print axioms Fresh.Effect.Source.state_rejection
#print axioms Fresh.Effect.Source.state_safe
#print axioms Fresh.Effect.Source.state_result

namespace Fresh.Effect.EchoTests
open Fresh.Interval.Named (Term)

def k : Key := ⟨7,3⟩
def v : Interval.Center.Declarations := fun _ => .covariant
def idArm : Echo.Arm := .resume .payload
def aliasArm : Echo.Arm :=
  .resume (.bind .payload (.bind (.lit .int) (.var 1)))
def constArm : Echo.Arm := .resume (.bind .payload (.bind (.lit .int) (.var 0)))
def leak : Echo.Arm := .exit .payload

#guard idArm.check && aliasArm.check
#guard !constArm.check
#guard !leak.check
#guard !(Echo.Arm.exit (.lit .int)).check

#guard Interval.RankTwo.generic v idArm.record
#guard Interval.RankTwo.generic v aliasArm.record
#guard !Interval.RankTwo.generic v constArm.record
#guard !Interval.RankTwo.generic v leak.record

def loop : StateHandler :=
  ⟨⟨⟨7,1⟩,.input .payload,.input .unit⟩,⟨⟨7,2⟩,.input .current,.input .current⟩⟩
def kind (i : Nat) : Base := if i = 5 then .str else .int
def cfg : Payload.Inputs := ⟨loop,kind,0,1,[],[]⟩
def int : Term := .atom .int
def str : Term := .atom .str
def echo {Γ} (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[int],3⟩ x
def get {Γ} (t : Term) : Source Γ .atom := .send ⟨7,[t],2⟩ (.lit 0)
def put {Γ} (t : Term) (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[t],1⟩ x

def types (e : Source [] .atom) : Option (List Term) :=
  (e.inferEcho cfg k aliasArm v).map (·.result)
def observe (e : Source [] .atom) : Option (Nat × Nat) := do
  let _ ← e.inferEcho cfg k aliasArm v
  let p ← e.lower
  let action := aliasArm.run (fun _ => 99) id (raw k) p.execute
  match loop.run (home _) 0 action 1 with
  | .ret pair => some pair
  | .ask .. => none

-- The same key, the same family slot, two independent local choices.
def both : Source [] (.pair .atom .atom) := .pair (echo (.lit 2)) (echo (.lit 5))
def pairTypes : Option (List Term × List Term) :=
  (both.inferEcho cfg k aliasArm v).map (·.result)
def pairValues : Option (Nat × Nat) := do
  let p ← both.lower
  match aliasArm.run (fun _ => 99) (fun n => (n,n)) (raw k) p.execute with
  | .ret pair => some pair
  | .ask .. => none

#guard pairTypes == some ([int],[str])
#guard pairValues == some (2,5)
#guard both.lower.any (fun p => p.rows.support == [7] &&
  (p.rows.capture (home _) k).instances == [[int],[int]])
#guard ((echo (.lit 2)).inferEcho cfg k constArm v).isNone
#guard ((echo (.lit 2)).inferEcho cfg k leak v).isNone
#guard ((echo (.lit 2)).inferEcho cfg loop.first.key idArm v).isNone
#guard ((echo (.lit 2)).inferEcho cfg loop.second.key idArm v).isNone

-- A text echo does not widen the state. Storing the text does.
def mixed : Source [] .atom :=
  .bind (echo (.lit 5)) (.bind (put int (echo (.lit 4))) (echo (get int)))
#guard types mixed == some [int]
#guard observe mixed == some (4,4)
#guard (types (put int (echo (.lit 5)))).isNone
#guard (types (.bind (put str (echo (.lit 5))) (get int))).isNone
#guard observe (.bind (put str (echo (.lit 5))) (get .any)) == some (5,5)
#guard (mixed.inferState cfg v).isNone
#guard types (echo (.branch (· == 0) (.lit 1) (.lit 2) (.lit 5))) == some [int,str]

def under (ann : Input) : Source [] .atom :=
  .app (Source.consumer (a := .atom) ann (echo (.lit 5))) (.lit 0)
#guard types (under .omitted) == some [.any]
#guard (observe (under .omitted)).isNone
#guard types (under (.listed [7])) == some [str]
#guard observe (under .wildcard) == some (5,1)
#guard (types (.handle k .total (echo (.lit 2)) (.lit 2))).isNone

-- The operation-local type is independent even under the same
-- higher-order binder and across two resumptions of another request.
def invoke : Source [] (.plain .atom .atom) := .fn .omitted (echo (.var .here))
def twoCalls : Source [] .atom :=
  .bind invoke (.bind (.app (.var .here) (.lit 5) : Source _ .atom)
    (.app (.var (.next .here)) (.lit 3)))
#guard types twoCalls == some [int]
#guard observe twoCalls == some (3,1)

def twice : Source [.atom,.plain .atom .atom] .atom :=
  .bind (.app (.var (.next .here)) (.lit 1) : Source _ .atom)
    (.app (.var (.next (.next .here))) (.lit 2))
def replay : Source [] .atom :=
  .handle ⟨9,0⟩ .total
    (.bind (.send ⟨9,[],0⟩ (.lit 0))
      (.branch (· == 1) (.var .here) (put int (echo (.lit 4))) (echo (get int))))
    twice
#guard observe replay == some (4,4)

end Fresh.Effect.EchoTests

#print axioms Fresh.Effect.Payload.World.separate
#print axioms Fresh.Effect.Payload.Job.afterRelay
#print axioms Fresh.Effect.Echo.Pick.selection
#print axioms Fresh.Effect.Echo.Pick.monotone
#print axioms Fresh.Effect.Echo.Pick.types
#print axioms Fresh.Effect.Echo.Arm.rank_exact
#print axioms Fresh.Effect.Echo.Arm.check_exact
#print axioms Fresh.Effect.Echo.Arm.fast_rank
#print axioms Fresh.Effect.Echo.Arm.project
#print axioms Fresh.Effect.Echo.done
#print axioms Fresh.Effect.Echo.hit
#print axioms Fresh.Effect.Echo.miss
#print axioms Fresh.Effect.Echo.seq
#print axioms Fresh.Effect.Echo.Arm.run_exact
#print axioms Fresh.Effect.Echo.absent
#print axioms Fresh.Effect.Echo.trim
#print axioms Fresh.Effect.Echo.handle
#print axioms Fresh.Effect.Cell.fits_subtract
#print axioms Fresh.Effect.Payload.Job.listening
#print axioms Fresh.Effect.Source.echo_found
#print axioms Fresh.Effect.Source.echo_principal
#print axioms Fresh.Effect.Source.echo_witness
#print axioms Fresh.Effect.Source.echo_rejection
#print axioms Fresh.Effect.Payload.Job.echo_safe
#print axioms Fresh.Effect.Source.echo_instances
#print axioms Fresh.Effect.Source.echo_safe
#print axioms Fresh.Effect.Source.echo_result

namespace Fresh.Effect.TwiceTests
open Fresh.Interval.Named (Term)
open Twice

def k : Key := ⟨7,3⟩
def v : Interval.Center.Declarations := fun _ => .covariant
def loop : StateHandler :=
  ⟨⟨⟨7,1⟩,.input .payload,.input .unit⟩,⟨⟨7,2⟩,.input .current,.input .current⟩⟩
def cfg : Payload.Inputs :=
  ⟨loop,fun n => if n ≥ 5 then .str else .int,0,1,[],[50]⟩
def int : Term := .atom .int
def str : Term := .atom .str
def echo {Γ} (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[int],3⟩ x
def get {Γ} : Source Γ .atom := .send ⟨7,[int],2⟩ (.lit 0)
def put {Γ} (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[int],1⟩ x

#guard Interval.RankTwo.generic v Arm.twice.record
#guard Interval.RankTwo.generic v (Arm.iterate 0).record
#guard !Interval.RankTwo.generic v (Arm.constant .int).record
#guard !Interval.RankTwo.generic v Arm.escape.record

def step {Γ} (i : Nat) : Source Γ EndoShape :=
  .fn .omitted (.branch (· == i) (.var .here) (.lit (i+1)) (.lit (i+2)))

def pair : Batch [] (.pair .atom .atom) :=
  .invoke (step 1) (.invoke (step 5) (.done
    (.pair (.app (.var (.next .here)) (.lit 1)) (.app (.var .here) (.lit 5)))))

def pairTypes : Option (List Term × List Term) :=
  (pair.infer cfg .twice .state v).map (·.result)

def narrow (x y : Term) : Bool :=
  (pair.infer cfg .twice .state v).any fun ans =>
    (Interval.Center.extend v ans.table [.le (.var 51) x,.le (.var 52) y]).isSome

#guard pair.locals cfg == [51,52]
#guard pairTypes == some ([.var 51],[.var 52])
#guard (pair.infer cfg .twice .state v).any (fun ans => ans.center > 52)
#guard narrow int str
#guard !narrow str int
#guard !narrow int int
#guard !narrow str str
#guard (pair.infer cfg .escape .state v).isNone
#guard (pair.infer cfg (.constant .int) .state v).isNone

def observed (m : Nat) : Option (Nat × Nat) := do
  let _ ← pair.infer cfg (.iterate m) .state v
  let s ← pair.resolve
  let target := raw (n := (s.lower m).sites) ⟨7,4⟩
  match Events.loop target m (s.emit m target id root Env.empty) with
  | .ret p => some p
  | _ => none

#guard observed 0 == some (1,5)
#guard observed 1 == some (2,6)
#guard observed 2 == some (3,7)

-- A previous response may become the next request's callback.
def again : Batch [] .atom :=
  .invoke (.fn .omitted (.branch (· == 1) (.var .here) (.lit 2)
    (.branch (· == 2) (.var .here) (.lit 3)
      (.branch (· == 3) (.var .here) (.lit 4) (.lit 1)))))
    (.invoke (.var .here) (.done (.app (.var .here) (.lit 1))))

def outer : Outer := .echo k (.resume .payload)
def observe (b : Batch [] .atom) (o : Outer) (i : Payload.Inputs := cfg) : Option (Nat × Nat) := do
  let _ ← b.infer i .twice o v
  let s ← b.resolve
  let t := o.relay (fun _ => 99) (s.lower 2).execute
  match i.loop.run (home _) i.unit t i.initial with
  | .ret p => some p
  | .ask .. => none

#guard observe again .state == some (1,1)
#guard (again.infer cfg (.constant .int) .state v).isNone
#guard ((again.infer cfg .twice .state v).any fun ans =>
  (Interval.Center.extend v ans.table [.le (.var 52) str]).isNone)

-- Construct once, updating the state to 1. Each invocation updates
-- it again and returns the text via the polymorphic echo.
def make : Source [] EndoShape :=
  .bind (put (.lit 1)) (.fn .omitted
    (.bind (put (.branch (· == 1) get (.lit 2) (.lit 3))) (echo (.var (.next .here)))))
def run : Batch [] .atom := .invoke make (.done (.app (.var .here) (.lit 5)))
def unused : Batch [] .atom := .invoke make (.done get)

#guard observe unused outer {cfg with initial := 4} == some (1,1)
#guard observe run outer == some (5,3)
#guard (observe run .state).isNone
#guard (run.infer cfg .twice outer v).any (fun ans =>
  (Interval.Center.extend v ans.table [.le (.var 51) str,.le (.var ans.center) int]).isSome)
#guard (run.infer cfg .twice (.echo k (.exit .payload)) v).isNone

-- Validate f at its entire declared domain, including unused results.
def wrong : Source [] EndoShape := .endo int (.fn .omitted (.lit 5))
#guard ((Batch.invoke wrong (.done (.lit 1))).infer cfg .twice .state v).isNone
def badWrite : Batch [] .atom :=
  .invoke (.fn .omitted (.lit 5)) (.done (put (.app (.var .here) (.lit 1))))
#guard (badWrite.infer cfg .twice .state v).isNone

def reserved : Batch [] .atom :=
  .invoke (.endo (.var 70) (step 1)) (.done (.send ⟨7,[.var 90],2⟩ (.lit 0)))
#guard reserved.locals cfg == [91]
#guard reserved.locals {cfg with base := [.le (.var 100) int]} == [101]

-- Moving a protected echo through both applications keeps its origin.
def wrapped (ann : Input) : Batch [] .atom :=
  .invoke (.fn .omitted (.app (Source.consumer (a := .atom) ann
    (echo (.var (.next .here)))) (.lit 0))) (.done (.app (.var .here) (.lit 5)))
#guard ((wrapped .omitted).infer cfg .twice outer v).isSome
#guard (observe (wrapped .omitted) outer).isNone
#guard observe (wrapped (.listed [7])) outer == some (5,1)
#guard observe (wrapped .wildcard) outer == some (5,1)

end Fresh.Effect.TwiceTests

#print axioms Fresh.Effect.Payload.restrict_exact
#print axioms Fresh.Effect.Payload.restrict_ground
#print axioms Fresh.Effect.Payload.restrict_sound
#print axioms Fresh.Effect.Twice.Arm.generic_exact
#print axioms Fresh.Effect.Twice.Arm.calls_typed
#print axioms Fresh.Effect.Twice.Arm.iterate_valid
#print axioms Fresh.Effect.Twice.Arm.no_constant
#print axioms Fresh.Effect.Twice.Arm.no_escape
#print axioms Fresh.Effect.Twice.Arm.count_exact
#print axioms Fresh.Effect.Twice.Arm.project
#print axioms Fresh.Effect.Twice.two
#print axioms Fresh.Effect.Twice.power_safe
#print axioms Fresh.Effect.Twice.power_carry
#print axioms Fresh.Effect.Twice.Events.miss
#print axioms Fresh.Effect.Twice.Events.protected_call
#print axioms Fresh.Effect.Twice.Events.handled
#print axioms Fresh.Effect.Twice.Events.twice
#print axioms Fresh.Effect.Twice.lower_chain
#print axioms Fresh.Effect.Twice.lower
#print axioms Fresh.Effect.Twice.sites
#print axioms Fresh.Effect.Twice.chain_run
#print axioms Fresh.Effect.Twice.compose_run
#print axioms Fresh.Effect.Twice.plan_run
#print axioms Fresh.Effect.Twice.eliminate
#print axioms Fresh.Effect.Twice.twice_run
#print axioms Fresh.Effect.Twice.analyze_chain
#print axioms Fresh.Effect.Twice.analyze_response
#print axioms Fresh.Effect.Twice.response_exact
#print axioms Fresh.Effect.Twice.Events.twice_exact
#print axioms Fresh.Effect.Twice.Events.loop_lift
#print axioms Fresh.Effect.Twice.Events.loop_issue
#print axioms Fresh.Effect.Twice.Events.loop_miss
#print axioms Fresh.Effect.Twice.Steps.sites_eq
#print axioms Fresh.Effect.Twice.Steps.correct
#print axioms Fresh.Effect.Twice.Steps.unchanged
#print axioms Fresh.Effect.Twice.Steps.closed
#print axioms Fresh.Effect.Twice.Batch.erase
#print axioms Fresh.Effect.Twice.Batch.slots_ge
#print axioms Fresh.Effect.Twice.Batch.distinct
#print axioms Fresh.Effect.Twice.Batch.fresh
#print axioms Fresh.Effect.Twice.Batch.two_slots
#print axioms Fresh.Effect.Twice.Outer.principal
#print axioms Fresh.Effect.Twice.Outer.job
#print axioms Fresh.Effect.Twice.Batch.found
#print axioms Fresh.Effect.Twice.Batch.principal
#print axioms Fresh.Effect.Twice.Batch.witness
#print axioms Fresh.Effect.Twice.Batch.center_fresh
#print axioms Fresh.Effect.Twice.Batch.hide
#print axioms Fresh.Effect.Twice.Batch.rejection
#print axioms Fresh.Effect.Twice.Outer.safe
#print axioms Fresh.Effect.Twice.Outer.result
#print axioms Fresh.Effect.Twice.Batch.instances
#print axioms Fresh.Effect.Twice.Batch.safe
#print axioms Fresh.Effect.Twice.Batch.result

namespace Fresh.Effect.RouteTests
open ArmScope Route
open Fresh.Interval.Named (Term)

def v : Interval.Center.Declarations := fun _ => .covariant
def int : Term := .atom .int
def str : Term := .atom .str

-- Free names 0 and 1 are local and outer, respectively.
def fn : Term := .arr (.var 0) (.var 0)
def good : Interval.LetPoly.Expr :=
  .bind (.var 1) (.bind (.lam (.app (.var 1) (.var 0))) (.app (.var 2) (.var 0)))
def multi : Interval.LetPoly.Expr :=
  .bind (.app (.var 0) (.var 1)) (.app (.var 1) (.var 2))
def leak : Interval.LetPoly.Expr := .bind (.var 1) (.bind (.var 0) (.var 0))

#guard (Arm.twice good).check v
#guard (Arm.twice multi).check v
#guard !(Arm.twice leak).check v
#guard !(Arm.twice (.app (.var 0) (.lam (.lit .int)))).check v
#guard !(Arm.twice (.var 9)).check v
#guard !(Arm.twice (.lit .int)).check v
#guard (Arm.twice (.lit .int)).checkAt v (fun _ => .atom .int)
#guard !(Arm.twice (.lit .int)).checkAt v (fun _ => .atom .str)

-- Each bad interface admits a body if we only checked it locally.
def hidden : Term := .app "Box" (.arr fn .any)
def alias (i : Nat) : Term := if i = 3 then fn else .var i
#guard !closed [1] (Interval.Universal.subst alias (.app "Box" (.arr (.var 3) .any)))
#guard !closed [1] hidden
#guard closed [1] (.arr (.var 1) (.app "Box" (.var 1)))

def badResult : Arm := ⟨[1],fn,fn,⟨fn,[],.var 1,[]⟩,leak⟩
def badEnv : Arm := ⟨[1],fn,fn,⟨.var 1,[hidden],.var 1,[]⟩,good⟩
def badK : Arm := ⟨[1],fn,fn,⟨int,[],fn,[]⟩,.lit .int⟩
#guard Interval.Universal.verifies v badResult.context leak fn
#guard !badResult.check v
#guard !badEnv.check v
#guard !badK.check v
#guard !badEnv.checkAt v (fun _ => .any)

def world (n) : Payload.World n :=
  ⟨⟨7,1,2,by decide,0⟩,rfl,home _,fun x => if x = 5 then .str else .int,0,none⟩
def opType : Port EndoShape := .plain (.atom (.var 0)) (.atom (.var 0))
def sig : ArmScope.Signature [] .atom :=
  ⟨[1],EndoShape,EndoShape,.atom,opType,opType,.atom int,.nil,.atom int⟩
def env : sig.Setting := { world }
def resume : Source sig.bindings .atom := .app (.var .here) (.var (.next .here))
def outgoing {Γ} (t : Term) : Source Γ .atom := .send ⟨9,[t],1⟩ (.lit 1)
def effect (t : Term) : Source sig.bindings .atom := .bind (outgoing t) (.lit 1)

#guard sig.inspect env resume v
#guard sig.inspect env (.branch (· == 0) (.lit 1) resume (effect (.var 1))) v
#guard sig.inspect env (.bind resume (.app (.var (.next .here)) (.var (.next (.next .here))))) v
#guard !sig.inspect env (.app (.var .here) (.fn (a := .atom) .omitted (.lit 1) : Source _ EndoShape)) v
#guard !sig.inspect env (.lit 5) v
#guard !sig.inspect env (effect hidden) v
#guard !sig.inspect env (.branch (· == 0) (.lit 1) resume (effect fn)) v
#guard sig.inspect env (.handle ⟨9,1⟩ .total (effect fn) (.lit 1)) v
#guard !sig.inspect env (.handle ⟨9,1⟩ (.partialArm (fun _ => true)) (effect fn) (.lit 1)) v

-- A returned function can make a local name visible only later.
def returns : ArmScope.Signature [] EndoShape :=
  ⟨[1],EndoShape,EndoShape,.atom,opType,opType,.atom int,.nil,.plain (.atom int) (.atom int)⟩
def delayed (t : Term) : Source returns.bindings EndoShape :=
  .fn .omitted (.bind (outgoing t) (.var (.next .here)))
#guard returns.inspect {world} (delayed int) v
#guard !returns.inspect {world} (delayed fn) v
#guard !returns.inspect {world} (.var (.next .here)) v

def key : Key := ⟨7,4⟩
def mark : Mark 1 := raw key
def sibling : Mark 1 := raw ⟨7,5⟩
def under (ann : Input) : Mark 1 := origin (enter root 0 ann.permission) key
def outer : Frame 1 Nat := ⟨mark,.reinstall,2⟩
def once : Frame 1 Nat := ⟨mark,.shallow,1⟩
def inner (ann : Input) : Frame 1 Nat := ⟨under ann,.reinstall,0⟩
def loop : StateHandler :=
  ⟨⟨⟨7,1⟩,.input .payload,.input .unit⟩,⟨⟨7,2⟩,.input .current,.input .current⟩⟩
def cfg : Payload.Inputs := ⟨loop,fun n => if n ≥ 5 then .str else .int,0,1,[],[20]⟩

def step {Γ} (i : Nat) : Source Γ EndoShape :=
  .fn .omitted (.branch (· == i) (.var .here) (.lit (i+1)) (.lit (i+2)))
abbrev Pair := Shape.pair .atom .atom
def two (x y : Mark 1) : Flow.Script 1 [] Pair :=
  .invoke x (step 1) (.invoke y (step 5) (.done
    (.pair (.app (.var (.next .here)) (.lit 1)) (.app (.var .here) (.lit 5)))))
def short := Flow.install once (two mark mark)
def targets {a} (d : Flow.Script 1 [] a) (s : Stack 1 Nat) :=
  (d.route s).assigned.map (fun p => p.2.arm)
def values (d : Flow.Script 1 [] Pair) (s : Stack 1 Nat) : Option (Nat × Nat) := do
  let raw ← d.build
  match execute s (raw.emit id root Env.empty) with
  | .ret p => some p
  | _ => none

#guard targets short [] == [1]
#guard (match short.infer [] cfg .state v with
  | .pending d => decide (d.residual = [mark])
  | _ => false)
#guard ((short.route []).fill [outer]).residual.isEmpty
#guard targets short [outer] == [1,2]
#guard values short [outer] == some (2,7)
#guard values (two mark mark) [outer,once] == some (3,7)
#guard values (two mark mark) [inner .omitted,outer] == some (3,7)
#guard values (two mark mark) [inner (.listed [8]),outer] == some (3,7)
#guard values (two mark mark) [inner (.listed [7]),outer] == some (1,5)
#guard values (two mark mark) [inner .wildcard,outer] == some (1,5)
#guard values (two mark (under .omitted)) [inner .omitted,once] == some (2,5)
#guard values (two mark sibling) [⟨sibling,.reinstall,0⟩,once] == some (2,5)
#guard decide (((two mark sibling).route [outer]).residual = [sibling])
#guard (match short.infer [outer] cfg .state v with
  | .solved ans =>
    let result : List Term × List Term := ans.result
    result == ([.var 21],[.var 22]) && ans.center > 22 &&
      (Interval.Center.extend v ans.table [.le (.var 21) int,.le (.var 22) str]).isSome &&
      (Interval.Center.extend v ans.table [.le (.var 21) str]).isNone
  | _ => false)

-- A shallow hit in the left branch cannot consume the right's arm.
def branch (x : Nat) : Flow.Script 1 [] Pair :=
  .install once (.branch (· == 1) (.lit x) (two mark mark)
    (.install (inner .wildcard) (two mark mark)))
#guard targets (branch 1) [outer] == [1,2,0,0]
#guard values (branch 1) [outer] == some (2,7)
#guard values (branch 0) [outer] == some (1,5)
#guard (branch 1).locals cfg == [21,22,23,24]
#guard (match (branch 1).infer [outer] cfg .state v with
  | .solved ans =>
    let result : List Term × List Term := ans.result
    result == ([.var 21,.var 23],[.var 22,.var 24])
  | _ => false)
def bad : Flow.Script 1 [] .atom :=
  .invoke mark (.fn .omitted (.lit 5))
    (.done (.send ⟨7,[int],1⟩ (.app (.var .here) (.lit 1))))
#guard (match bad.infer [] cfg .state v with | .pending _ => true | _ => false)
#guard (match bad.infer [outer] cfg .state v with | .rejected => true | _ => false)

-- Effectful callback. The condition comes from state, and the
-- higher-order operation does not swallow the first-order echo.
def mix : Flow.Script 1 [] .atom :=
  .branch (· == 1) (.send ⟨7,[int],2⟩ (.lit 0))
    (.install outer (.invoke mark
      (.fn .omitted (.bind (.send ⟨7,[int],1⟩ (.lit 3))
        (.send ⟨7,[int],3⟩ (.var (.next .here))))) (.done (.app (.var .here) (.lit 5)))))
    (.done (.lit 5))
def observed : Option (Nat × Nat) := do
  let o := Twice.Outer.echo ⟨7,3⟩ (.resume .payload)
  let .solved _ := mix.infer [] cfg o v | none
  let e ← mix.link [] (mix.start cfg)
  let p ← e.lower
  let action := o.relay (fun _ => 0) p.execute
  match loop.run (home _) 0 action 1 with
  | .ret x => some x
  | _ => none
#guard observed == some (5,3)

def generic : Flow 1 Arm Source [] .atom :=
  .invoke mark (step 1) (.done (.app (.var .here) (.lit 1)))
#guard (generic.inspect [⟨mark,.shallow,Arm.twice good⟩] v).isSome
#guard (generic.inspect [⟨mark,.shallow,Arm.twice good⟩,⟨mark,.shallow,badEnv⟩] v).isNone

def request : Flow 1 Handler Source [] .atom :=
  .invoke mark (step 1) (.done (.app (.var .here) (.lit 1)))
def frame (body : Source sig.bindings .atom) : Frame 1 Handler :=
  ⟨mark,.shallow,⟨[],.atom,sig,env,body⟩⟩
#guard (request.checkBodies [] v).any (fun d => decide (d.residual = [mark]))
#guard (request.checkBodies [frame resume] v).any (fun d => d.residual.isEmpty)
#guard (request.checkBodies [frame (effect hidden)] v).isNone
#guard ((Flow.install (frame resume) request).checkBodies [frame (effect hidden)] v).isNone

-- The second call is still open. Its continuation accepts different
-- external replies without changing the first response.
def supply (g : Twice.Fn 0) : Option (Nat × Nat) :=
  match execute [once] (Twice.Events.invoke mark (fun x => .ret (x+1)) fun f =>
      .invoke mark (fun y => .ret (y+2)) fun h =>
        Twice.Events.lift ((f 1).bind fun x => (h 5).bind fun y => .ret (x,y))) with
  | .invoke o _ k =>
    if o = mark then
      match k g with
      | .ret p => some p
      | _ => none
    else none
  | _ => none
#guard supply (fun _ => .ret 8) == some (2,8)
#guard supply (fun y => .ret y) == some (2,5)

def nested : Path 1 := [(0,.hidden),(0,.glob)]
#guard (pick mark [⟨origin (descend root nested) key,.shallow,1⟩]).isNone
#guard (pick mark [⟨origin (descend root [(0,.only [7]),(0,.glob)]) key,.shallow,1⟩]).isSome

end Fresh.Effect.RouteTests

#print axioms Fresh.Effect.ArmScope.depends_on
#print axioms Fresh.Effect.ArmScope.closed_exact
#print axioms Fresh.Effect.ArmScope.after_subst
#print axioms Fresh.Effect.ArmScope.Interface.check_exact
#print axioms Fresh.Effect.ArmScope.Interface.reject
#print axioms Fresh.Effect.ArmScope.Arm.check_exact
#print axioms Fresh.Effect.ArmScope.Arm.checkAt_exact
#print axioms Fresh.Effect.ArmScope.Arm.specialize
#print axioms Fresh.Effect.ArmScope.Arm.reject_leak
#print axioms Fresh.Effect.ArmScope.Arm.twice_exact
#print axioms Fresh.Effect.ArmScope.Arm.compatible
#print axioms Fresh.Effect.ArmScope.Port.exact
#print axioms Fresh.Effect.ArmScope.Ports.exact
#print axioms Fresh.Effect.ArmScope.arguments_exact
#print axioms Fresh.Effect.ArmScope.Signature.contained_exact
#print axioms Fresh.Effect.ArmScope.Signature.row_stable
#print axioms Fresh.Effect.ArmScope.universal_exact
#print axioms Fresh.Effect.ArmScope.Signature.check_exact
#print axioms Fresh.Effect.ArmScope.Signature.inspect_exact
#print axioms Fresh.Effect.ArmScope.Signature.client
#print axioms Fresh.Effect.Route.pick_exact
#print axioms Fresh.Effect.Route.unique
#print axioms Fresh.Effect.Route.pending
#print axioms Fresh.Effect.Route.before
#print axioms Fresh.Effect.Route.later
#print axioms Fresh.Effect.Route.visible_iff
#print axioms Fresh.Effect.Route.exposed_hit
#print axioms Fresh.Effect.Route.protected_skip
#print axioms Fresh.Effect.Route.First.member
#print axioms Fresh.Effect.Route.check_exact
#print axioms Fresh.Effect.Route.selected
#print axioms Fresh.Effect.Route.map_pick
#print axioms Fresh.Effect.Route.iteration_checked
#print axioms Fresh.Effect.Route.append
#print axioms Fresh.Effect.Route.ret
#print axioms Fresh.Effect.Route.ask
#print axioms Fresh.Effect.Route.forward
#print axioms Fresh.Effect.Route.split
#print axioms Fresh.Effect.Route.capture
#print axioms Fresh.Effect.Route.caught
#print axioms Fresh.Effect.Route.shallow
#print axioms Fresh.Effect.Route.reinstall
#print axioms Fresh.Effect.Route.pure
#print axioms Fresh.Effect.Route.Diagram.stable
#print axioms Fresh.Effect.Route.Diagram.retained
#print axioms Fresh.Effect.Route.Flow.incremental
#print axioms Fresh.Effect.Route.Flow.origin_of
#print axioms Fresh.Effect.Route.Flow.inspect_exact
#print axioms Fresh.Effect.Route.Flow.safe_arms
#print axioms Fresh.Effect.Route.Flow.distinct
#print axioms Fresh.Effect.Route.Flow.fresh
#print axioms Fresh.Effect.Route.Flow.split_names
#print axioms Fresh.Effect.Route.Flow.link_exact
#print axioms Fresh.Effect.Route.Flow.ready
#print axioms Fresh.Effect.Route.Flow.Compiles.size
#print axioms Fresh.Effect.Route.Flow.Expands.compile
#print axioms Fresh.Effect.Route.choose_run
#print axioms Fresh.Effect.Route.issue_run
#print axioms Fresh.Effect.Route.Flow.Compiles.correct
#print axioms Fresh.Effect.Route.Flow.pending_exact
#print axioms Fresh.Effect.Route.Flow.solved
#print axioms Fresh.Effect.Route.Flow.principal
#print axioms Fresh.Effect.Route.Flow.witness
#print axioms Fresh.Effect.Route.Flow.rejection
#print axioms Fresh.Effect.Route.Flow.Compiles.runs
#print axioms Fresh.Effect.Route.Flow.safe
#print axioms Fresh.Effect.Route.Flow.result
#print axioms Fresh.Effect.Route.Flow.center_fresh
#print axioms Fresh.Effect.Route.Flow.hide
#print axioms Fresh.Effect.Route.Handler.check_exact
#print axioms Fresh.Effect.Route.Flow.bodies_exact
#print axioms Fresh.Effect.Route.Flow.captured_body
#print axioms Fresh.Effect.Route.Flow.extend_bodies
#print axioms Fresh.Effect.Route.Covered.mono
#print axioms Fresh.Effect.Route.open_issue
#print axioms Fresh.Effect.Route.open_choice
#print axioms Fresh.Effect.Route.Flow.residual_bound
#print axioms Fresh.Effect.Route.Flow.build_route
#print axioms Fresh.Effect.Route.Flow.pending_safe

namespace Fresh.Effect.ShallowTests
open Shallow
open Fresh.Interval.Named (Term)

def v : Interval.Center.Declarations := fun _ => .covariant
def int : Term := .atom .int
def str : Term := .atom .str
def loop : StateHandler :=
  ⟨⟨⟨7,1⟩,.input .payload,.input .unit⟩,⟨⟨7,2⟩,.input .current,.input .current⟩⟩
def cfg : Payload.Inputs := ⟨loop,fun n => if n ≥ 5 then .str else .int,0,1,[],[20]⟩
def put {Γ} (x : Source Γ .atom) : Source Γ .atom := .send ⟨7,[int],1⟩ x
def get {Γ} : Source Γ .atom := .send ⟨7,[int],2⟩ (.lit 0)
def step {Γ} : Source Γ EndoShape :=
  .fn .omitted (.branch (· == 1) (.var .here) (.lit 2) (.lit 3))
def rest : Source [EndoShape] .atom :=
  .bind (put (.branch (· == 1) get (.lit 2) (.lit 3))) (.app (.var (.next .here)) (.lit 1))
abbrev Body := RequestBody [] .atom .atom
def single : Body := .app (.var .here) (.var (.next .here))
def twice : Body := .bind single (.app (.var (.next .here)) (.var (.next (.next .here))))
def helper : Body :=
  .app (.fn .wildcard (.app (.var .here) (.var (.next (.next .here))) : Source _ .atom) :
    Source _ (.plain (K .atom) .atom)) (.var .here)
def composed : Body :=
  .app (.var .here) (.fn .wildcard (.app (.var (.next (.next .here)))
    (.app (.var (.next (.next .here))) (.var .here) : Source _ .atom)) : Source _ EndoShape)
def wrong : Body := .app (.var .here) (.fn .omitted (.lit 1) : Source _ EndoShape)
def call (b : Body) (result := int) : Invocation := ⟨⟨step,rest,b⟩,int,result,[]⟩
def echo := Twice.Outer.echo ⟨7,3⟩ (.resume .payload)
def observe (x : Invocation) (o := Twice.Outer.state) : Option (Nat × Nat) := do
  let _ ← x.infer cfg o v
  let p ← build x.call
  let t := o.relay (fun _ => 0) (run p id root Env.empty)
  match loop.run (home _) 0 t 1 with
  | .ret z => some z
  | _ => none

#guard (call twice).localId cfg == 21
#guard observe (call (.lit 5) str) == some (5,1)
#guard observe (call single) == some (2,2)
#guard observe (call helper) == some (2,2)
#guard observe (call composed) == some (3,2)
#guard observe (call twice) == some (2,3)
#guard observe (call (.bind single (put (.lit 4))) (.app "()" .any)) == some (0,4)
#guard observe (call (.bind single (.send ⟨7,[int],3⟩ (.lit 4)))) echo == some (4,2)
#guard !(call wrong).check cfg .state v
#guard (call wrong).infer cfg .state v |>.isNone
#guard (call single str).infer cfg .state v |>.isNone

-- Specializing the client alone admits the constant. The arm must
-- also work uniformly at every operation-local type.
#guard Twice.Outer.state.infer ((call wrong).term cfg) ((call wrong).config cfg) v |>.isSome
def badTail : Invocation := ⟨⟨step,.lit 5,single⟩,int,int,[]⟩
#guard badTail.check cfg .state v
#guard badTail.infer cfg .state v |>.isNone
def delayed : Invocation :=
  ⟨⟨.fn .omitted (.bind (put (.lit 4)) (.var (.next .here))),rest,single⟩,int,int,[]⟩
#guard observe delayed == some (1,4)
#guard observe {delayed with call.body := .lit 3} == some (3,1)
def resend : Body :=
  .handle ⟨7,3⟩ .total (.send ⟨7,[int],3⟩ (.lit 1)) (.send ⟨7,[int],3⟩ (.lit 4))
def residual (b : Body) : Option Nat := do
  let x := call b .any
  let _ ← x.infer cfg .state v
  let p ← build x.call
  match loop.run (home _) 0 (run p id root Env.empty) 1 with
  | .ask o x _ => if o = raw ⟨7,3⟩ then some x else none
  | _ => none
#guard residual resend == some 4
#guard (call resend .any).infer cfg echo v |>.isNone

def target : Mark 1 := raw ⟨7,4⟩
def sibling : Mark 1 := raw ⟨7,5⟩
def hidden : Mark 1 := origin (enter root 0 .hidden) ⟨7,4⟩
def inc : Twice.Fn 0 := fun x => .ret (x+1)
def request : Route.Event 0 1 Nat := .invoke target inc fun g => .invoke target g fun _ => .ret 6
def frame (arm : Handler 0 1 Nat) : Layer 0 1 Nat := ⟨target,.shallow,arm⟩
def seen (frames : List (Layer 0 1 Nat)) : Option Nat :=
  match Route.run applyArm frames request with
  | .invoke o f _ => if o = target then
      match f 0 with | .ret x => some x | _ => none
    else none
  | _ => none
#guard seen [frame (many [1] 3),frame (once 1)] == some 3
#guard (match Route.run applyArm [frame (many [1] 3),⟨target,.reinstall,once 1⟩] request with
  | .ret x => x == 6 | _ => false)
#guard seen [frame (once 2)] == some 2
#guard seen [frame (redirect target),frame (once 2)] == some 2
#guard seen [⟨hidden,.shallow,abort 5⟩] == some 1
#guard (match Route.run applyArm [frame (redirect sibling)] request with
  | .invoke o _ _ => decide (o = sibling) | _ => false)
#guard (match Route.run applyArm [frame (abort 5)] request with
  | .ret x => x == 5 | _ => false)
#guard (match Route.run applyArm [frame (notify (raw ⟨7,3⟩) 4 (abort 5))] request with
  | .ask _ 4 k => match k 0 with | .ret x => x == 5 | _ => false
  | _ => false)

-- This extra clause is unreachable for a lifted tail. Changing
-- it must not affect a matched Source call.
def event (x : Invocation) (fallback : Nat) : Option (Nat × Nat) := do
  let _ ← x.infer cfg .state v
  let p ← build x.call
  let escape : Escape (plan p).sites 1 Nat := fun _ _ _ => .ret fallback
  let stack : List (Layer (plan p).sites 1 Nat) := [⟨target,.shallow,embed escape (Binary.arm p id)⟩,⟨target,.shallow,abort 8⟩]
  let out := Route.run applyArm stack (Binary.emit p id target)
  match loop.run (home _) 0 (Shallow.project escape out) 1 with
  | .ret z => some z
  | _ => none
#guard event (call twice) 7 == some (2,3)
#guard event (call twice) 9 == some (2,3)
#guard event (call helper) 7 == some (2,2)
#guard event (call (.lit 5) str) 7 == some (5,1)

end Fresh.Effect.ShallowTests

#print axioms Fresh.Effect.Shallow.lower_app
#print axioms Fresh.Effect.Shallow.lower_wrap
#print axioms Fresh.Effect.Shallow.erase
#print axioms Fresh.Effect.Shallow.no_shift
#print axioms Fresh.Effect.Shallow.wrap_run
#print axioms Fresh.Effect.Shallow.correct
#print axioms Fresh.Effect.Shallow.machine
#print axioms Fresh.Effect.Shallow.closed
#print axioms Fresh.Effect.Shallow.lower_gate
#print axioms Fresh.Effect.Shallow.erased
#print axioms Fresh.Effect.Shallow.gate_run
#print axioms Fresh.Effect.Shallow.plan_run
#print axioms Fresh.Effect.Shallow.execute
#print axioms Fresh.Effect.Shallow.require_lower
#print axioms Fresh.Effect.Shallow.identity_run
#print axioms Fresh.Effect.Shallow.build_constrain
#print axioms Fresh.Effect.Shallow.unchanged
#print axioms Fresh.Effect.Shallow.erased_result
#print axioms Fresh.Effect.Shallow.actual
#print axioms Fresh.Effect.Shallow.Invocation.fresh
#print axioms Fresh.Effect.Shallow.Invocation.private_id
#print axioms Fresh.Effect.Shallow.Invocation.check_exact
#print axioms Fresh.Effect.Shallow.Invocation.found
#print axioms Fresh.Effect.Shallow.Invocation.principal
#print axioms Fresh.Effect.Shallow.Invocation.witness
#print axioms Fresh.Effect.Shallow.Invocation.rejected
#print axioms Fresh.Effect.Shallow.analyze_app
#print axioms Fresh.Effect.Shallow.Invocation.program
#print axioms Fresh.Effect.Shallow.Invocation.answer_type
#print axioms Fresh.Effect.Shallow.Invocation.center_fresh
#print axioms Fresh.Effect.Shallow.Invocation.result
#print axioms Fresh.Effect.Shallow.project_lift
#print axioms Fresh.Effect.Shallow.match_issue
#print axioms Fresh.Effect.Shallow.Binary.caught
#print axioms Fresh.Effect.Shallow.seq_lift
#print axioms Fresh.Effect.Shallow.Fits.seq
#print axioms Fresh.Effect.Shallow.fits_lift
#print axioms Fresh.Effect.Shallow.Fits.closed
#print axioms Fresh.Effect.Shallow.Checked.safe
#print axioms Fresh.Effect.Shallow.Checks.safe
#print axioms Fresh.Effect.Shallow.abort_checked
#print axioms Fresh.Effect.Shallow.many_ok
#print axioms Fresh.Effect.Shallow.many_checked
#print axioms Fresh.Effect.Shallow.many_reinstall
#print axioms Fresh.Effect.Shallow.once_original
#print axioms Fresh.Effect.Shallow.redirect_checked
#print axioms Fresh.Effect.Shallow.all_handled
#print axioms Fresh.Effect.Shallow.rethrow
#print axioms Fresh.Effect.Shallow.notify_ok
#print axioms Fresh.Effect.Shallow.second_escapes
#print axioms Fresh.Effect.Shallow.compile_call
#print axioms Fresh.Effect.Shallow.run_lift
#print axioms Fresh.Effect.Shallow.Invocation.hide
#print axioms Fresh.Effect.Shallow.Invocation.safe

namespace Fresh.Effect.SynthesisTests
open Shallow ShallowTests
open Fresh.Interval.Named (Term)

def query (b : Body) : Shallow.Query := ⟨⟨step,rest,b⟩,[]⟩
def accepts (q : Shallow.Query) (r a : Term) : Bool :=
  (q.infer cfg .state v).any fun out =>
    (Interval.Center.extend v out.solution.table
      [.within (q.resumed cfg) [r] [r],.within (q.answer cfg) [a] [a]]).isSome

#guard (query single).locals cfg == [21,22,23]
#guard (query single).continuation cfg == .arr (.arr (.var 23) (.var 23)) (.var 21)
#guard accepts (query single) int int
#guard accepts (query twice) int int
#guard accepts (query composed) int int
#guard accepts (query helper) int int
#guard !accepts (query single) str .any
#guard !accepts (query single) int str
#guard !accepts (query single) .any int
#guard accepts (query single) .any .any
#guard accepts (query (.lit 5)) int str
#guard accepts (query (.lit 5)) str str
#guard !accepts (query (.lit 5)) int int
#guard ((query wrong).infer cfg .state v).isNone
#guard accepts ⟨badTail.call,[]⟩ str str
#guard !accepts ⟨badTail.call,[]⟩ int int

def sendResult : Body := put single
#guard accepts (query sendResult) int (.app "()" .any)
#guard !accepts (query sendResult) .any (.app "()" .any)
#guard !accepts (query sendResult) int str

def traceKey : Key := ⟨9,4⟩
def traceTail : Source [EndoShape] .atom :=
  .bind (.send ⟨9,[int],4⟩ (.lit 1)) restValue
where
  restValue : Source [.atom,EndoShape] .atom := .app (.var (.next .here)) (.lit 1)

def pending (b : Body) : Shallow.Query := ⟨⟨step,traceTail,b⟩,[]⟩
def hits (q : Shallow.Query) (key : Key) (o := Twice.Outer.state) : Option Nat :=
  (q.infer cfg o v).map fun out => ((out.remaining o).capture (home _) key).instances.length

#guard hits (pending (.lit 2)) traceKey == some 0
#guard hits (pending single) traceKey == some 1
#guard hits (pending helper) traceKey == some 1
#guard hits (pending twice) traceKey == some 2
#guard hits (pending (.handle traceKey .total single (.lit 2))) traceKey == some 0
#guard hits (pending (.handle traceKey (.partialArm (fun _ => true)) single (.lit 2))) traceKey == some 1
#guard hits (query resend) ⟨7,3⟩ == some 1
#guard hits (query single) ⟨7,1⟩ == some 0
#guard hits (query (.send ⟨7,[int],3⟩ (.lit 4))) ⟨7,3⟩ echo == some 0
#guard hits (query (.send ⟨7,[int],3⟩ (.lit 4))) ⟨7,3⟩ == some 1

-- The standalone arm has no particular payload or continuation.
def alone (b : Body) (r a : Term) : Bool :=
  let d : Draft := ⟨b,[],[]⟩
  (d.infer cfg .state v).any fun out =>
    (Interval.Center.extend v out.table
      [.within (d.resumed cfg) [r] [r],.within (d.answer cfg) [a] [a]]).isSome

#guard alone single int int
#guard alone single str str
#guard alone single int .any
#guard !alone single int str
#guard alone helper str str
#guard alone (.lit 5) int str
#guard alone (.lit 5) str str
#guard alone sendResult int (.app "()" .any)
#guard !alone sendResult str (.app "()" .any)
#guard (Draft.mk wrong [] []).infer cfg .state v |>.isNone
#guard (Draft.mk (.send ⟨9,[.var 8],4⟩ (.lit 1)) [] []).infer cfg .state v |>.isNone
#guard (Draft.mk (.send ⟨9,[.var 8],4⟩ (.lit 1)) [8] []).infer cfg .state v |>.isSome

-- A concrete latent row supplies a request even though the helper
-- that uses k contains no send. The count records static occurrences.
def demand (b : Body) : Option Nat :=
  ((Draft.mk b [] []).infer cfg .state v).map fun out =>
    let z := home out.body.sites
    let rows := out.rows id z (fun _ => (.empty,()))
      (fun _ => (.one z ⟨9,[int],4⟩,()))
    (rows.capture z traceKey).instances.length
#guard demand single == some 1
#guard demand twice == some 2
#guard demand helper == some 1
#guard demand (.lit 5) == some 0
#guard demand (.handle traceKey .total single (.lit 1)) == some 0
#guard demand (.branch (· == 1) (.lit 1) single twice) == some 3

-- The same unknown on both sides is essential. A rewrite that
-- allocated a new result for each instantiation would accept this.
def invariant : Interval.Center.Declarations := fun _ => .invariant
def outerBox (x : Term) : Term := .app "Box" x
def testSystem (cs : Interval.Center.System) :=
  (Interval.Center.infer invariant (Parametric.eliminate 0 cs)).isSome
#guard !testSystem [.same 0 1]
#guard !testSystem [.le (outerBox (.var 0)) (outerBox (.var 1))]
#guard testSystem [.le (.arr .any (.var 0)) (.arr (.var 0) .any)]
#guard !testSystem [.le (.arr (.var 0) .any) (.arr .any (.var 0))]
#guard !testSystem [.within 1 [.var 0] [int]]
#guard testSystem [.within 1 [.var 0] [.any]]

end Fresh.Effect.SynthesisTests

#print axioms Fresh.Effect.Shallow.Invocation.outer_answer
#print axioms Fresh.Effect.Shallow.Invocation.outer_result
#print axioms Fresh.Effect.Parametric.constant
#print axioms Fresh.Effect.Parametric.evaluated
#print axioms Fresh.Effect.Parametric.compare
#print axioms Fresh.Effect.Parametric.two
#print axioms Fresh.Effect.Parametric.plug_eval
#print axioms Fresh.Effect.Parametric.instance_exact
#print axioms Fresh.Effect.Parametric.eliminate_exact
#print axioms Fresh.Effect.Parametric.uniform
#print axioms Fresh.Effect.Parametric.solve_exact
#print axioms Fresh.Effect.ArmScope.Signature.conditions_exact
#print axioms Fresh.Effect.ArmScope.Signature.generate_exact
#print axioms Fresh.Effect.ArmScope.Signature.generated_principal
#print axioms Fresh.Effect.ArmScope.Signature.traditional
#print axioms Fresh.Effect.ArmScope.Signature.uniform_client
#print axioms Fresh.Effect.Payload.Job.add_exact
#print axioms Fresh.Effect.Twice.Outer.add_exact
#print axioms Fresh.Effect.Shallow.Requirements.exact
#print axioms Fresh.Effect.Shallow.Invocation.generate_exact
#print axioms Fresh.Effect.Shallow.Invocation.solve_principal
#print axioms Fresh.Effect.Shallow.Invocation.uniform_of_valid
#print axioms Fresh.Effect.Shallow.Invocation.prior
#print axioms Fresh.Effect.Shallow.Invocation.solves
#print axioms Fresh.Effect.Shallow.Invocation.fixed
#print axioms Fresh.Effect.Shallow.Invocation.later
#print axioms Fresh.Effect.Shallow.Query.fresh
#print axioms Fresh.Effect.Shallow.Query.order
#print axioms Fresh.Effect.Shallow.Query.distinct
#print axioms Fresh.Effect.Shallow.Query.preserves
#print axioms Fresh.Effect.Shallow.Query.continuation_type
#print axioms Fresh.Effect.Shallow.Query.principal
#print axioms Fresh.Effect.Shallow.empty_merge
#print axioms Fresh.Effect.Shallow.merge_empty
#print axioms Fresh.Effect.Shallow.glob
#print axioms Fresh.Effect.Shallow.infer_wrap
#print axioms Fresh.Effect.Shallow.infer_identity
#print axioms Fresh.Effect.Shallow.Binary.rows_eq
#print axioms Fresh.Effect.Shallow.Report.remaining_exact
#print axioms Fresh.Effect.Shallow.Query.found
#print axioms Fresh.Effect.Shallow.Query.compiled
#print axioms Fresh.Effect.Shallow.Query.infer_principal
#print axioms Fresh.Effect.Shallow.Query.witness
#print axioms Fresh.Effect.Shallow.Query.rejected
#print axioms Fresh.Effect.Shallow.Query.later
#print axioms Fresh.Effect.Shallow.Query.uniform
#print axioms Fresh.Effect.Shallow.Query.answer_type
#print axioms Fresh.Effect.Shallow.Query.safe
#print axioms Fresh.Effect.Shallow.Query.extend
#print axioms Fresh.Effect.Shallow.Draft.fresh
#print axioms Fresh.Effect.Shallow.Draft.generate_exact
#print axioms Fresh.Effect.Shallow.Query.resumed_eq
#print axioms Fresh.Effect.Shallow.Query.answer_eq
#print axioms Fresh.Effect.Shallow.Query.local_eq
#print axioms Fresh.Effect.Shallow.Query.standalone
#print axioms Fresh.Effect.Shallow.ArmScheme.bounds
#print axioms Fresh.Effect.Shallow.Draft.found
#print axioms Fresh.Effect.Shallow.Draft.principal
#print axioms Fresh.Effect.Shallow.Draft.alternatives
#print axioms Fresh.Effect.Shallow.Draft.rejected
#print axioms Fresh.Effect.Shallow.Query.same_arm
#print axioms Fresh.Effect.Shallow.Query.compose
#print axioms Fresh.Effect.Shallow.Query.early_rejection
#print axioms Fresh.Effect.Shallow.Query.same_code

namespace Fresh.Effect.BranchTests
open Branch
abbrev E := Branch.Term 1

def ask : Key := ⟨7,1⟩
def tick : Key := ⟨7,2⟩
def outside : Key := ⟨8,1⟩
def flag (b : Bool) : E := .lit (.tag "flag" (.bit b))
def request (b : Bool) : E := .tagged "flag" (.isZero (.send (raw ask) b))
def mixed (e : E) : E := .handle e root .glob (Flag.operations ask) Flag.values
def result (e : E) : Option Branch.Value :=
  match e.run {} with | .ret a => a | _ => none
def rows (e : E) := (e.summarize {}).map fun s => s.row.map Mark.key
def types (e : E) := (e.summarize {}).map Summary.vals

#guard result (mixed (flag true)) == some (.int 1)
#guard result (mixed (flag false)) == some (.int 0)
#guard result (mixed (request true)) == some (.tag "flag" (.bit false))
#guard result (mixed (request false)) == some (.tag "flag" (.bit true))
#guard types (mixed (request true)) == some (.int () :: Flag.flags)
#guard rows (mixed (request false)) == some [ask]
#guard ((mixed (request true)).summarize {}).any fun s =>
  s.tags == ["flag"] && s.payloads "flag" == booleans
#guard rows (mixed (flag true)) == some []

def half : ValueArms 1 := .cons (.tag "flag" (.bit true)) (.lit (.int 1)) none .nil
def guarded : ValueArms 1 := .cons .bind (.lit (.int 1)) (some (.lit (.bit true))) .nil

#guard result (.casesOf (flag true) Flag.values) == some (.int 1)
#guard types (.casesOf (flag false) Flag.values) == some [.int ()]
#guard ((Branch.Term.casesOf (flag true) half).infer {}).isNone
#guard ((Branch.Term.casesOf (flag true) guarded).infer {}).isNone
#guard ((Branch.Term.casesOf (flag true) .nil).infer {}).isNone
#guard ((Branch.Term.handle (flag true) root .glob .nil half).infer {}).isNone
#guard result (.handle (flag true) root .glob .nil .nil) == some (.tag "flag" (.bit true))
#guard (mixed (.lit (.int 3))).infer {} |>.isNone

-- Ordered matching and the conservative row of unreachable code.
def afterWild : E := .casesOf (flag false)
  (.cons .bind (.lit (.int 1)) none
    (.cons .bind (.send (raw outside) false)
      (some (.isZero (.send (raw tick) false))) .nil))
#guard result afterWild == some (.int 1)
#guard rows afterWild == some [tick,outside]
def guardTest : E := .casesOf (flag false)
  (.cons (.tag "flag" .bind) (.lit (.int 1)) (some (.var 0))
    (.cons .bind (.lit (.int 2)) none .nil))
#guard result guardTest == some (.int 2)
#guard types guardTest == some [.int ()]
def orTest : E := .casesOf (flag false)
  (.cons (.either (.tag "flag" .bind) .bind) (.lit (.int 1))
    (some (.bind (.send (raw tick) false) (.lit (.bit false))))
    (.cons .bind (.lit (.int 2)) none .nil))
#guard rows orTest == some [tick]
#guard (match orTest.run {} with
  | .ask o _ k => o.key == tick && match k 1 with | .ret v => v == some (.int 2) | _ => false
  | _ => false)

-- Once the flag has been exhausted the last binding sees only int.
def consume (x : E) : E := .casesOf x
  (.cons (.tag "flag" (.bit true)) (.lit (.int 1)) none
    (.cons (.tag "flag" (.bit false)) (.lit (.int 0)) none
      (.cons .bind (.var 0) none .nil)))
#guard types (consume (mixed (request false))) == some [.int ()]
#guard result (consume (mixed (request false))) == some (.int 1)
#guard rows (consume (mixed (request false))) == some [ask]

-- Subtraction and re-emission. Both literals alone retain the key
-- even when neither body ever invokes the continuation.
def ignore : OpArms 1 := .cons ask (some true) (.lit (.int 3)) none
  (.cons ask (some false) (.lit (.int 4)) none .nil)
def total (b : E) : OpArms 1 := .cons ask none b none .nil
def onAsk (ops : OpArms 1) (b := true) : E :=
  .handle (request b) root .glob ops Flag.values

#guard rows (onAsk ignore) == some [ask]
#guard result (onAsk ignore false) == some (.int 4)
#guard rows (onAsk (total (.lit (.int 3)))) == some []
#guard rows (onAsk (total (.resume 0 1))) == some [ask]
#guard rows (onAsk (total (.send (raw ask) false))) == some [ask]
#guard rows (onAsk (.cons ask none (.lit (.int 1)) (some (.lit (.bit true))) .nil)) == some [ask]
#guard ((Branch.Term.handle (request true) root (.only [8]) ignore Flag.values).infer {}).isNone
#guard (onAsk (total (.resume 1 0))).infer {} |>.isNone

def miss : E := onAsk (.cons ask (some true) (.lit (.int 9)) none .nil) false
#guard rows miss == some [ask]
#guard (match miss.run {} with
  | .ask o 0 k => o.key == ask && match k 1 with | .ret v => v == some (.int 0) | _ => false
  | _ => false)
def otherOrigin : Mark 1 := origin (enter root 0 .hidden) ask
def hidden : E := .handle (.send otherOrigin false) root .glob (total (.lit (.int 7))) .nil
#guard (hidden.summarize {}).any fun s => decide (s.row = [otherOrigin])
#guard (match hidden.run {} with | .ask o 0 _ => decide (o = otherOrigin) | _ => false)

-- An inner case binds its payload without shadowing the outer k.
def nested : E := onAsk (total (.casesOf (.var 0)
  (.cons (.bit true) (.resume 0 1) none (.cons (.bit false) (.resume 0 0) none .nil))))
#guard result nested == some (.tag "flag" (.bit false))
#guard types nested == some (.int () :: Flag.flags)
def second : E := .handle (.bind (.send (raw ask) true) (.send (raw tick) true))
  root .glob (.cons ask none (.resume 0 1) none
    (.cons tick none (.lit (.int 9)) none .nil)) .nil
#guard (match second.run {} with | .ask o _ _ => o.key == tick | _ => false)
#guard rows second == some [ask,tick]
def repeated : E := .handle (.bind (.send (raw ask) true) (.send (raw tick) false))
  root .glob (total (.bind (.resume 0 1) (.resume 0 0))) .nil
#guard (match repeated.run {} with
  | .ask o _ k => o.key == tick && match k 3 with
    | .ask p _ l => p.key == tick && match l 6 with | .ret v => v == some (.int 6) | _ => false
    | _ => false
  | _ => false)
-- The residual tick is collected before the original row of k.
#guard rows repeated == some [tick,ask]

-- A non-Boolean guard and an unbound continuation are rejected
-- even in code below a wildcard. The mask also covers shadowed arms.
def badGuard : E := .casesOf (flag true) (.cons .bind (.lit (.int 1)) none
  (.cons .bind (.lit (.int 2)) (some (.lit (.int 0))) .nil))
def badBody : E := .casesOf (flag true) (.cons .bind (.lit (.int 1)) none
  (.cons .bind (.resume 0 1) none .nil))
def forbidden : E := .handle (request true) root (.only [7])
  (.cons ask none (.lit (.int 1)) none
    (.cons outside none (.lit (.int 2)) none .nil)) Flag.values
#guard (badGuard.infer {}).isNone
#guard (badBody.infer {}).isNone
#guard (forbidden.infer {}).isNone
def falseGuard : E := onAsk (.cons ask none (.lit (.int 7))
    (some (.lit (.bit false))) (total (.lit (.int 8))))
#guard result falseGuard == some (.int 8)
#guard rows falseGuard == some []

end Fresh.Effect.BranchTests

#print axioms Fresh.Effect.Branch.realized
#print axioms Fresh.Effect.Branch.bit_mem
#print axioms Fresh.Effect.Branch.widened
#print axioms Fresh.Effect.Branch.Pat.pick_point
#print axioms Fresh.Effect.Branch.Pat.binding
#print axioms Fresh.Effect.Branch.Scope.visible_exact
#print axioms Fresh.Effect.Branch.Scope.whole_tag
#print axioms Fresh.Effect.Branch.Scope.Live.member
#print axioms Fresh.Effect.Branch.Scope.skip_exact
#print axioms Fresh.Effect.Branch.Scope.Live.skip
#print axioms Fresh.Effect.Branch.Summary.OK.left
#print axioms Fresh.Effect.Branch.Summary.OK.right
#print axioms Fresh.Effect.Branch.Summary.OK.after
#print axioms Fresh.Effect.Branch.Summary.OK.seq
#print axioms Fresh.Effect.Branch.Summary.OK.closed
#print axioms Fresh.Effect.Branch.Valid.put
#print axioms Fresh.Effect.Branch.Valid.push
#print axioms Fresh.Effect.Branch.decoded
#print axioms Fresh.Effect.Branch.Code.inferred
#print axioms Fresh.Effect.Branch.Code.closed
#print axioms Fresh.Effect.Branch.Arm.exact
#print axioms Fresh.Effect.Branch.Arm.safe
#print axioms Fresh.Effect.Branch.Cases.rest_exact
#print axioms Fresh.Effect.Branch.Cases.coverage
#print axioms Fresh.Effect.Branch.Cases.exact
#print axioms Fresh.Effect.Branch.Cases.Typing.complete
#print axioms Fresh.Effect.Branch.Cases.Typing.safe
#print axioms Fresh.Effect.Branch.Returns.exact
#print axioms Fresh.Effect.Branch.Returns.safe
#print axioms Fresh.Effect.Branch.Code.exhaustive
#print axioms Fresh.Effect.Branch.Code.nonexhaustive
#print axioms Fresh.Effect.Branch.Operation.not_total
#print axioms Fresh.Effect.Branch.Ops.removed
#print axioms Fresh.Effect.Branch.Ops.retained
#print axioms Fresh.Effect.Branch.Ops.partial_kept
#print axioms Fresh.Effect.Branch.Ops.exact
#print axioms Fresh.Effect.Branch.Ops.Typing.allowed
#print axioms Fresh.Effect.Branch.Ops.Typing.safe
#print axioms Fresh.Effect.Branch.Handler.from_value
#print axioms Fresh.Effect.Branch.Handler.from_operation
#print axioms Fresh.Effect.Branch.Handler.safe
#print axioms Fresh.Effect.Branch.Handler.exact
#print axioms Fresh.Effect.Branch.Handler.inferred
#print axioms Fresh.Effect.Branch.Handler.denied
#print axioms Fresh.Effect.Branch.Handler.covered
#print axioms Fresh.Effect.Branch.Handler.results
#print axioms Fresh.Effect.Branch.Handler.effects
#print axioms Fresh.Effect.Branch.Code.rejected
#print axioms Fresh.Effect.Branch.Code.unique
#print axioms Fresh.Effect.Branch.Code.closed_safe
#print axioms Fresh.Effect.Branch.Term.exact
#print axioms Fresh.Effect.Branch.Term.rejects
#print axioms Fresh.Effect.Branch.Term.safety
#print axioms Fresh.Effect.Branch.Term.closed
#print axioms Fresh.Effect.Branch.Term.returns
#print axioms Fresh.Effect.Branch.Arm.missed
#print axioms Fresh.Effect.Branch.Arm.hit
#print axioms Fresh.Effect.Branch.Arm.retry
#print axioms Fresh.Effect.Branch.Cases.first
#print axioms Fresh.Effect.Branch.Ops.forward
#print axioms Fresh.Effect.Branch.Handler.miss
#print axioms Fresh.Effect.Branch.Handler.hidden
#print axioms Fresh.Effect.Branch.Handler.shallow
#print axioms Fresh.Effect.Branch.Handler.multishot
#print axioms Fresh.Effect.Branch.Flag.exhaustive
#print axioms Fresh.Effect.Branch.Flag.retained
#print axioms Fresh.Effect.Branch.Flag.inferred
#print axioms Fresh.Effect.Branch.Flag.union
#print axioms Fresh.Effect.Branch.Flag.normal
#print axioms Fresh.Effect.Branch.Flag.choose
#print axioms Fresh.Effect.Branch.Flag.safe
#print axioms Fresh.Effect.Branch.Summary.payloads_exact
#print axioms Fresh.Effect.Branch.Summary.tags_exact
#print axioms Fresh.Effect.Branch.Summary.check_exact
#print axioms Fresh.Effect.Branch.Summary.compact_exact
#print axioms Fresh.Effect.Branch.Summary.OK.weaken
#print axioms Fresh.Effect.Branch.Term.principal
#print axioms Fresh.Effect.Branch.Term.summarized
#print axioms Fresh.Effect.Branch.Term.accepts_safe
#print axioms Fresh.Effect.Branch.single_residual
#print axioms Fresh.Effect.Branch.single_run
#print axioms Fresh.Effect.Branch.case_returns
#print axioms Fresh.Effect.Branch.Summary.Below.trans
#print axioms Fresh.Effect.Branch.Summary.left
#print axioms Fresh.Effect.Branch.Summary.right
#print axioms Fresh.Effect.Branch.Arm.included
#print axioms Fresh.Effect.Branch.Cases.Typing.all
#print axioms Fresh.Effect.Branch.Ops.Typing.all
#print axioms Fresh.Effect.Branch.Term.case_rule
#print axioms Fresh.Effect.Branch.Term.case_all
#print axioms Fresh.Effect.Branch.Term.catch_rule
#print axioms Fresh.Effect.Branch.Handler.all

#print axioms Fresh.Effect.Branch.Machine.more_nil
#print axioms Fresh.Effect.Branch.Machine.more_step
#print axioms Fresh.Effect.Branch.Machine.Executes.eval
#print axioms Fresh.Effect.Branch.Machine.Executes.scan
#print axioms Fresh.Effect.Branch.Machine.Executes.wrap
#print axioms Fresh.Effect.Branch.Machine.Executes.bind
#print axioms Fresh.Effect.Branch.Machine.Executes.finite
#print axioms Fresh.Effect.Branch.Machine.Executes.observe
#print axioms Fresh.Effect.Branch.Machine.empty
#print axioms Fresh.Effect.Branch.Machine.Aligned.put
#print axioms Fresh.Effect.Branch.Machine.Aligned.push
#print axioms Fresh.Effect.Branch.Machine.Compiles.lit
#print axioms Fresh.Effect.Branch.Machine.Compiles.read
#print axioms Fresh.Effect.Branch.Machine.Compiles.send
#print axioms Fresh.Effect.Branch.Machine.Compiles.resume
#print axioms Fresh.Effect.Branch.Machine.Compiles.seq
#print axioms Fresh.Effect.Branch.Machine.Compiles.tag
#print axioms Fresh.Effect.Branch.Machine.Compiles.zero
#print axioms Fresh.Effect.Branch.Machine.match_arm
#print axioms Fresh.Effect.Branch.Machine.Values.empty
#print axioms Fresh.Effect.Branch.Machine.Values.cons
#print axioms Fresh.Effect.Branch.Machine.Operations.empty
#print axioms Fresh.Effect.Branch.Machine.Operations.cons
#print axioms Fresh.Effect.Branch.Machine.Compiles.cases
#print axioms Fresh.Effect.Branch.Machine.Compiles.install
#print axioms Fresh.Effect.Branch.Machine.emit_exact
#print axioms Fresh.Effect.Branch.Machine.simulation
#print axioms Fresh.Effect.Branch.Machine.compile_exact
#print axioms Fresh.Effect.Branch.Machine.compile_safe
#print axioms Fresh.Effect.Branch.Machine.pure_result

#print axioms Fresh.Effect.Branch.Machine.Seg.Window.full_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.length
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.lower_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.upper_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.rejoin
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.adjacent
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.split_last
#print axioms Fresh.Effect.Branch.Machine.Seg.Window.upper_last
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.empty_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.push_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.freeze_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.prepend
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.restore_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.restore_count
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.takeOld_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.take_view
#print axioms Fresh.Effect.Branch.Machine.Seg.Deck.pop_view
#print axioms Fresh.Effect.Branch.Machine.Seg.layers_map
#print axioms Fresh.Effect.Branch.Machine.Seg.segment_map
#print axioms Fresh.Effect.Branch.Machine.Seg.slots_map
#print axioms Fresh.Effect.Branch.Machine.Seg.env_map
#print axioms Fresh.Effect.Branch.Machine.Seg.resume_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.begin_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.put_eq
#print axioms Fresh.Effect.Branch.Machine.Seg.push_eq
#print axioms Fresh.Effect.Branch.Machine.Seg.returned_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.raised_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.inspect_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.tick_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.run_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.compile_safe
#print axioms Fresh.Effect.Branch.Machine.Seg.answer_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.Models.observe
#print axioms Fresh.Effect.Branch.Machine.Seg.Models.finite
#print axioms Fresh.Effect.Branch.Machine.Seg.pure_result
#print axioms Fresh.Effect.Branch.Machine.Seg.attach_exact
#print axioms Fresh.Effect.Branch.Machine.Seg.resume_cost
#print axioms Fresh.Effect.Branch.Machine.Seg.fresh_only
#print axioms Fresh.Effect.Branch.Machine.Seg.coalesce
#print axioms Fresh.Effect.Branch.Machine.Seg.bypass
#print axioms Fresh.Effect.Branch.Machine.Seg.cut_plain
#print axioms Fresh.Effect.Branch.Machine.Seg.cut_handler

namespace Fresh.Effect.Branch.Machine.Examples

private def a : Key := ⟨1,1⟩
private def b : Key := ⟨1,2⟩

private def accepts (x : Term 1) (v : Value) : Bool :=
  match compile x with
  | some (_,p) => match run 256 (start p) with
    | some (.ret (some y)) => y == v
    | _ => false
  | _ => false

private def twice : Term 1 :=
  .handle (.tagged "answer" (.send (raw a) true)) root .glob
    (.cons a none (.bind (.resume 0 1) (.resume 0 7)) none .nil)
    (.cons .bind (.lit (.int 100)) none .nil)

private def forward : Term 1 :=
  .handle (.handle (.bind (.send (raw a) false) (.send (raw a) true)) root .glob
    (.cons a (some true) (.lit (.int 42)) none .nil) .nil) root .glob
    (.cons a none (.resume 0 9) none .nil) .nil

private def guardMiss : Term 1 :=
  .handle (.handle (.send (raw a) false) root .glob
    (.cons a none (.lit (.int 99)) (some (.isZero (.send (raw b) true)))
      (.cons a none (.resume 0 6) none .nil)) .nil)
    root .glob (.cons b none (.resume 0 1) none .nil) .nil

private def hidden : Term 1 :=
  .handle (.handle (.send (raw a) true) (enter root 0 .hidden) .glob
    (.cons a none (.lit (.int 99)) (some (.isZero (.send (raw b) true))) .nil) .nil)
    root .glob (.cons a none (.resume 0 0) none .nil) .nil

#guard accepts twice (.tag "answer" (.int 7))
#guard accepts forward (.int 42)
#guard accepts guardMiss (.int 6)
#guard accepts hidden (.int 0)
#guard (compile (.handle (n := 1) (.send (raw a) true) root .hidden
  (.cons a none (.lit (.int 1)) none .nil) .nil)).isNone
#guard (compile (.casesOf (n := 1) (.lit (.bit true))
  (.cons (.bit true) (.lit (.int 0)) none .nil))).isNone

private def observe (x : Term 1) : Option (Seg.Control 1) :=
  (compile x).bind fun (_,p) => Seg.run 256 (Seg.start p)

private def result : Option (Seg.Control 1) → Option Value
  | some (.ret x) => x
  | _ => none

#guard result (observe twice) == some (.tag "answer" (.int 7))
#guard result (observe forward) == some (.int 42)
#guard result (observe guardMiss) == some (.int 6)
#guard result (observe hidden) == some (.int 0)

#guard match observe (.tagged "y" (.isZero (.send (raw b) true))) with
  | some (.ask o 1 r) => decide (o = raw b) &&
    result (Seg.run 32 (Seg.resume {} r 0)) == some (.tag "y" (.bit true)) &&
    result (Seg.run 32 (Seg.resume {} r 1)) == some (.tag "y" (.bit false))
  | _ => false

end Fresh.Effect.Branch.Machine.Examples

namespace Fresh.Effect.OpenRowTests
open Branch Branch.Open

def both := together "id" 0 1
def bindId (b : Term 1) : ValueArms 1 := .cons (.tag "id" .bind) b none .nil
def onlyId (b : Term 1) (d : Open.Ty) := plan (.casesOf (.var 0) (bindId b)) {vars := [d]}
def named : Names := fun i => some (.var i)
def blank : Open.Assignment 1 := ⟨fun _ => [],fun _ => []⟩

#guard (fields both).names = ["id"]
#guard (fields both).payload "id" = .plus (.var 0) (.var 1)
#guard (fields both).tail = .fixed []
#guard (onlyId (.var 0) both).out.vals.reduce = .plus (.var 0) (.var 1)
#guard (onlyId (.var 0) (.var 2)).limits = [⟨.var 2,[.tag "id" .bind]⟩]
#guard (onlyId (.var 0) both).limits = []

def useInt := onlyId (.isZero (.var 0)) both
def slot := window named blank.vals ((fields both).payload "id")
#guard slot = ⟨[.var 0,.var 1],[]⟩
def decl : Interval.Center.Declarations := fun _ => .covariant
def asInt : Interval.Center.System := [.within 0 [.atom .int] [],.within 1 [.atom .int] []]
def mixed : Interval.Center.System := [.within 0 [.atom .int] [],.within 1 [.atom .str] []]
#guard ((onlyId (.var 0) both).infer named blank mixed [] decl).isSome
#guard (useInt.infer named blank asInt [] decl).isSome
#guard (useInt.infer named blank mixed [] decl).isNone

def overlap : Open.Assignment 1 :=
  ⟨fun i => if i = 0 then [.int ()] else if i = 1 then booleans
    else [.tag "id" (.bit true),.tag "other" (.int ())],fun _ => []⟩
def extra : Open.Ty := .plus both (.var 2)
def residue := withRest (n := 1) "id" extra
#guard (fields extra).names = ["id"]
#guard ((fields extra).payload "id").read overlap.vals =
    [.int (),.bit true,.bit false,.bit true]
#guard (fields extra).tail.read overlap.vals = [.tag "other" (.int ())]
#guard (onlyId (.var 0) extra).limits = [⟨.var 2,[.tag "id" .bind]⟩]
#guard ((onlyId (.var 0) extra).infer unnamed overlap [] [] decl).isNone
#guard residue.limits = []
#guard (residue.infer unnamed overlap [] [] decl).isSome
#guard (residue.close overlap).map Summary.vals = some [.int (),.tag "other" (.int ())]
#guard (useInt.infer unnamed overlap [] [] decl).isNone
#guard ((onlyId (.var 0) both).infer unnamed overlap [] [] decl).isSome
def later (cs : Interval.Center.System) :=
  (useInt.infer named blank [] [] decl).bind fun out => Interval.Center.extend decl out cs
#guard (later asInt).isSome
#guard (later mixed).isNone
def share : List (Open.Demand 1) := [⟨.value (onlyId (.var 0) both).out.vals,.store 3⟩]
#guard ((onlyId (.var 0) both).infer named blank mixed share decl).isSome
#guard ((onlyId (.var 0) both).infer named blank (mixed ++ [.le (.var 3) (.atom .int)])
    share decl).isNone

def ask : Key := ⟨3,0⟩
def late (d : Domain) : Open.Assignment 1 :=
  ⟨fun _ => d,fun _ => [⟨raw ask,[.var 0]⟩]⟩
def unknown : Open.Result 1 := ⟨.var 0,.var 0⟩
def four := catchPlan root .glob (Flag.operations ask) Flag.values {} unknown
def action := late Flag.flags
#guard four.limits = [⟨.var 0,[.tag "flag" (.bit true),.tag "flag" (.bit false)]⟩]
#guard (four.close action).map Summary.vals = some (Flag.output (raw (n := 1) ask)).vals
#guard (four.out.row.read action.rows).map Entry.args = [[.var 0],[.var 0],[.var 0]]
#guard (four.infer unnamed action [] [] decl).isSome
#guard (four.infer unnamed (late [.tag "flag" (.int ())]) [] [] decl).isNone
#guard (four.infer unnamed (late [.tag "other" (.bit true)]) [] [] decl).isNone
def partialFlag (g : Option (Term 1)) : ValueArms 1 :=
  .cons (.tag "flag" (.bit true)) (.lit (.int 1)) g (.cons .bind (.var 0) none .nil)
def flags (vs : ValueArms 1) := plan (.casesOf (.var 0) vs) {vars := [.var 0]}
def yes : Term 1 := .lit (.bit true)
#guard ((flags (partialFlag none)).close action).map Summary.vals = some (.int () :: Flag.flags)
#guard ((flags (partialFlag (some yes))).close (late [.tag "flag" (.bit true)])).map
    Summary.vals = some [.int (),.tag "flag" (.bit true)]
#guard ((flags (partialFlag (some (.lit (.int 1))))).infer unnamed action [] [] decl).isNone
#guard ((flags (.cons .bind yes (some yes) .nil)).infer unnamed action [] [] decl).isNone

def handleAsk (m : Permission) (b : Term 1) :=
  catchPlan root m (.cons ask none b none .nil) .nil {} unknown
def constant : Term 1 := .lit (.int 2)
#guard ((handleAsk .glob constant).out.row.read action.rows).isEmpty
#guard ((handleAsk .glob (.resume 0 1)).out.row.read action.rows).map Entry.args = [[.var 0]]
#guard ((handleAsk .hidden constant).infer unnamed action [] [] decl).isNone
def hidden : Open.Assignment 1 :=
  ⟨fun _ => [],fun _ => [⟨⟨ask,fun _ => 1⟩,[.var 1]⟩,⟨raw ask,[.var 0]⟩]⟩
#guard ((handleAsk .glob constant).out.row.read hidden.rows).map Entry.args = [[.var 1]]
def get : Key := ⟨3,1⟩
def state : Open.Assignment 1 :=
  ⟨fun _ => [],fun _ => [⟨raw ask,[.var 0]⟩,⟨raw get,[.var 1]⟩]⟩
def sig : Signature := fun k _ => ⟨k.op == 0,k.op == 1⟩
def family (r : Open.Eff 1) : Open.Port 1 := .family r sig 3 0 (fun _ => 0) (fun _ => true)
def stored (r : Open.Eff 1) : List (Open.Demand 1) := [⟨family r,.store 2⟩]
def splitTypes : Interval.Center.System := [.le (.atom .int) (.var 0),.le (.var 1) (.atom .str)]
def caught := handleAsk .glob constant
#guard (family unknown.row).read unnamed state = ⟨[.var 0],[.var 1]⟩
#guard (family caught.out.row).read unnamed state = ⟨[],[.var 1]⟩
#guard (caught.infer unnamed state splitTypes [] decl).isSome
#guard (caught.infer unnamed state splitTypes (stored unknown.row) decl).isNone
#guard (caught.infer unnamed state splitTypes (stored caught.out.row) decl).isSome

def fromTail := onlyId (.isZero (.var 0)) (headTail "id")
def joined := fromTail.sub (Open.insert "id" 1)
#guard fromTail.limits = [⟨.var 1,[.tag "id" .bind]⟩]
#guard joined.limits = []
#guard (joined.infer named blank mixed [] decl).isNone
#guard (joined.infer named blank asInt [] decl).isSome
def wrongTail := fromTail.sub {vals := fun _ => .tagged "other" (.fixed [.int ()])}
#guard (wrongTail.infer unnamed blank [] [] decl).isNone
def delayed := four.sub {
  vals := fun _ => .tagged "flag" (.fixed booleans),
  rows := fun _ => .plus (.var 0) (.var 0)}
#guard (delayed.close state).map Summary.vals = some (Flag.output (raw (n := 1) ask)).vals
#guard (delayed.out.row.read state.rows).length = 12

end Fresh.Effect.OpenRowTests

#print axioms Fresh.Effect.Branch.Open.Ty.slot_exact
#print axioms Fresh.Effect.Branch.Open.Ty.slot_union
#print axioms Fresh.Effect.Branch.Open.Ty.leftover
#print axioms Fresh.Effect.Branch.Open.Split.skipped
#print axioms Fresh.Effect.Branch.Open.Split.after_exact
#print axioms Fresh.Effect.Branch.Open.Split.covered
#print axioms Fresh.Effect.Branch.Open.Eff.removed_exact
#print axioms Fresh.Effect.Branch.Open.Eff.rest_exact
#print axioms Fresh.Effect.Branch.Open.Eff.erase_plus
#print axioms Fresh.Effect.Branch.Open.Eff.erase_rest
#print axioms Fresh.Effect.Branch.Open.Result.read_merge
#print axioms Fresh.Effect.Branch.Open.Result.read_keep
#print axioms Fresh.Effect.Branch.Open.Plan.close_bad
#print axioms Fresh.Effect.Branch.Open.Plan.close_require
#print axioms Fresh.Effect.Branch.Open.Plan.close_map
#print axioms Fresh.Effect.Branch.Open.Plan.close_pair
#print axioms Fresh.Effect.Branch.Open.Plan.keep
#print axioms Fresh.Effect.Branch.Open.Plan.merge
#print axioms Fresh.Effect.Branch.Open.Plan.value
#print axioms Fresh.Effect.Branch.Open.Plan.step
#print axioms Fresh.Effect.Branch.Open.Table.returned
#print axioms Fresh.Effect.Branch.Open.combine_read
#print axioms Fresh.Effect.Branch.Open.specialize
#print axioms Fresh.Effect.Branch.Open.exact
#print axioms Fresh.Effect.Branch.Open.rejects
#print axioms Fresh.Effect.Branch.Open.safety
#print axioms Fresh.Effect.Branch.Open.catch_exact
#print axioms Fresh.Effect.Branch.Open.catch_safe
#print axioms Fresh.Effect.Branch.Open.Grows.refl
#print axioms Fresh.Effect.Branch.Open.Grows.value
#print axioms Fresh.Effect.Branch.Open.Grows.row
#print axioms Fresh.Effect.Branch.Open.Grows.result
#print axioms Fresh.Effect.Branch.Open.Grows.test
#print axioms Fresh.Effect.Branch.Open.Grows.success
#print axioms Fresh.Effect.Branch.Open.feasible
#print axioms Fresh.Effect.Branch.Open.Ty.read_union
#print axioms Fresh.Effect.Branch.Open.Ty.read_project
#print axioms Fresh.Effect.Branch.Open.Ty.reject_all
#print axioms Fresh.Effect.Branch.Open.Ty.read_omitTag
#print axioms Fresh.Effect.Branch.Open.Ty.read_select
#print axioms Fresh.Effect.Branch.Open.Ty.read_exclude
#print axioms Fresh.Effect.Branch.Open.Ty.read_live
#print axioms Fresh.Effect.Branch.Open.Ty.read_reduce
#print axioms Fresh.Effect.Branch.Open.Ty.unique
#print axioms Fresh.Effect.Branch.Open.Ty.present
#print axioms Fresh.Effect.Branch.Open.Ty.omitted
#print axioms Fresh.Effect.Branch.Open.Ty.minus_exact
#print axioms Fresh.Effect.Branch.Open.payload_exact
#print axioms Fresh.Effect.Branch.Open.tail_exact
#print axioms Fresh.Effect.Branch.Open.partition
#print axioms Fresh.Effect.Branch.Open.together_exact
#print axioms Fresh.Effect.Branch.Open.Limit.match_cons
#print axioms Fresh.Effect.Branch.Open.Limit.collect_exact
#print axioms Fresh.Effect.Branch.Open.Limit.infer_exact
#print axioms Fresh.Effect.Branch.Open.Limit.single
#print axioms Fresh.Effect.Branch.Open.Limit.tag_only
#print axioms Fresh.Effect.Branch.Open.Limit.coverage
#print axioms Fresh.Effect.Branch.Open.Limit.catchAll
#print axioms Fresh.Effect.Branch.Open.observed
#print axioms Fresh.Effect.Branch.Open.unnamed_exact
#print axioms Fresh.Effect.Branch.Open.lower_exact
#print axioms Fresh.Effect.Branch.Open.needs_exact
#print axioms Fresh.Effect.Branch.Open.joint_window
#print axioms Fresh.Effect.Branch.Open.group_slot
#print axioms Fresh.Effect.Branch.Open.Eff.parameter_union
#print axioms Fresh.Effect.Branch.Open.demands_exact
#print axioms Fresh.Effect.Branch.Open.Test.constraints
#print axioms Fresh.Effect.Branch.Open.Plan.constraints
#print axioms Fresh.Effect.Branch.Open.Plan.meaning
#print axioms Fresh.Effect.Branch.Open.Plan.principal
#print axioms Fresh.Effect.Branch.Open.Plan.feasible
#print axioms Fresh.Effect.Branch.Open.Plan.table
#print axioms Fresh.Effect.Branch.Open.Plan.extend
#print axioms Fresh.Effect.Branch.Open.Plan.typed
#print axioms Fresh.Effect.Branch.Open.Plan.safe
#print axioms Fresh.Effect.Branch.Open.Plan.complete
#print axioms Fresh.Effect.Branch.Open.Plan.rejects
#print axioms Fresh.Effect.Branch.Open.one_limit
#print axioms Fresh.Effect.Branch.Open.one_tag
#print axioms Fresh.Effect.Branch.Open.one_payload
#print axioms Fresh.Effect.Branch.Open.one_covered
#print axioms Fresh.Effect.Branch.Open.one_demands
#print axioms Fresh.Effect.Branch.Open.one_accepts
#print axioms Fresh.Effect.Branch.Open.one_integer
#print axioms Fresh.Effect.Branch.Open.visible_rest
#print axioms Fresh.Effect.Branch.Open.accepts_rest
#print axioms Fresh.Effect.Branch.Open.returned_rest
#print axioms Fresh.Effect.Branch.Open.catch_payload
#print axioms Fresh.Effect.Branch.Open.catch_limit
#print axioms Fresh.Effect.Branch.Open.one_input
#print axioms Fresh.Effect.Branch.Open.accepts_every_rest
#print axioms Fresh.Effect.Branch.Open.flag_limit
#print axioms Fresh.Effect.Branch.Open.Ty.read_sub
#print axioms Fresh.Effect.Branch.Open.Eff.read_sub
#print axioms Fresh.Effect.Branch.Open.Test.check_sub
#print axioms Fresh.Effect.Branch.Open.Plan.close_sub
#print axioms Fresh.Effect.Branch.Open.instantiate
#print axioms Fresh.Effect.Branch.Open.instantiate_catch
#print axioms Fresh.Effect.Branch.Open.later_payload
#print axioms Fresh.Effect.Branch.Open.later_integer

namespace Fresh.Effect.Branch.Regular.Tests

def list : Bounds Unit :=
  [(0,.tagged "done" (.atom ())), (0,.tagged "next" (.var 0))]
abbrev deep := Chain.value

def language := run list []
#guard accepts language (.var 0) (deep 0)
#guard accepts language (.var 0) (deep 200)
#guard !accepts language (.var 0) (.tag "next" (.bit true))
def cycle : Bounds Unit := [(0,.tagged "again" (.var 0))]
#guard (run cycle []).isEmpty

def openId := Open.one (n := 1) "id" (.var 0) (.var 0)
def openRest := Open.withRest (n := 1) "done" (.var 0)
#guard (simple.analyze list openId).isNone
#guard (simple.analyze list openRest).isSome
def result (cs : Bounds Unit) (p : Open.Plan 1) (x : Point) :=
  (simple.analyze cs p).any fun g => accepts g (simple.out p) x
#guard result list openRest (deep 90)
#guard !result list openRest (deep 0)
#guard result list openRest (.int ())

abbrev self := Chain.defs
def checks (ds : Block 1) (i : Nat) (x : Point) :=
  (Block.analyze simple ds i).any fun g => accepts g (.var i) x
#guard checks self 0 (deep 70)
#guard !checks self 0 (.tag "next" (.int ()))
def peel : Term 1 := .casesOf (.var 0)
  (.cons (.tag "done" .bind) (.var 0) none
    (.cons (.tag "next" .bind) (.var 0) none .nil))
def recWithCase := self ++ [⟨1,{vars := [.var 0]},peel⟩]
#guard checks recWithCase 1 (.int ())
#guard checks recWithCase 1 (deep 51)
def invalid := self ++ [⟨1,{vars := [.var 0]},.casesOf (.var 0) (Open.returnId "done")⟩]
#guard (Block.analyze simple invalid 1).isNone

def mutualRows : Bounds Unit :=
  [(0,.tagged "x" (.var 1)),(1,.tagged "y" (.var 0)),(1,.bit true)]
def alternating := run mutualRows []
#guard accepts alternating (.var 0) (.tag "x" (.tag "y" (.tag "x" (.bit true))))
#guard !accepts alternating (.var 1) (.tag "y" (.bit true))
def popLoop : Bounds Unit :=
  [(0,.tagged "id" (.atom ())), (1,.strip "id" (.var 0)),
   (0,.tagged "id" (.tagged "next" (.var 1)))]
#guard accepts (run popLoop []) (.var 1) (.tag "next" (.tag "next" (.int ())))
#guard !accepts (run popLoop []) (.var 1) (.tag "id" (.int ()))

def flags : Bounds Unit :=
  [(0,.tagged "flag" (.bit true)),(0,.tagged "flag" (.bit false)),
   (0,.tagged "flag" (.var 2)),(2,.var 2)]
def ops := Flag.operations (n := 1) ⟨1,1⟩
def mixed := Open.catchPlan root .glob ops Flag.values {} ⟨.var 0,.var 0⟩
#guard result flags mixed (.int ())
#guard result flags mixed (.tag "flag" (.bit true))
#guard (simple.analyze ((2,.atom ()) :: flags) mixed).isNone
def partialFlag : ValueArms 1 :=
  .cons (.tag "flag" (.bit true)) (.lit (.int 1)) none (.cons .bind (.var 0) none .nil)
def parts := Open.plan (.casesOf (.var 0) partialFlag) {vars := [.var 0]}
#guard result flags parts (.tag "flag" (.bit true))
#guard result flags parts (.tag "flag" (.bit false))
#guard !result [(0,.tagged "flag" (.bit true))] parts (.tag "flag" (.bit true))

def either : Open.Plan 1 := Open.plan (.casesOf (.var 0)
    (.cons (.either (.tag "flag" (.bit true)) (.tag "flag" .bind)) (.var 0) none .nil))
    {vars := [.var 0]}
#guard result flags either (.bit true)
#guard result flags either (.bit false)
def guarded : Open.Plan 1 := Open.plan (.casesOf (.var 0)
    (.cons .bind (.var 0) (some (.lit (.bit true))) .nil)) {vars := [.var 0]}
#guard (simple.analyze list guarded).isNone
#guard (simple.analyze cycle guarded).isSome
def impossible : Open.Plan 1 := Open.plan (.var 9) {}
#guard (simple.analyze [] impossible).isNone
def denied := Open.catchPlan root .hidden ops Flag.values {} ⟨.var 0,.var 0⟩
#guard (simple.analyze flags denied).isNone
def lateTail : Bounds Unit := constraints ()
  [(0,Open.headTail "id"),(1,.tagged "id" (.var 2)),(2,.fixed booleans)]
#guard result lateTail openId (.bit false)

namespace Records
open Structural
abbrev T := Ground 1
def num : T := .base .int
def txt : T := .base .str
def narrow (x : T) : T := .record 1 x .emptyRecord
def wide (x : T) : T := .record 2 txt (narrow x)
def pair : T := .pair num txt
def widePair : T := .pair num .top
def input (a b : T) : Bounds T :=
  [(0,.tagged "id" (.var 1)),(0,.tagged "id" (.var 2)),(1,Structural.payload a),(2,Structural.payload b)]
def limit (a b : T) (req : List T) := interval (input a b) openId [] req
#guard (limit (wide num) (narrow num) [narrow num]).isSome
#guard (limit (wide num) (narrow txt) [narrow num]).isNone
#guard (limit (narrow txt) (wide num) [narrow num]).isNone
#guard (limit (wide num) (narrow txt) [narrow .top]).isSome
#guard (limit (wide num) (narrow txt) []).isSome
#guard (limit pair widePair [widePair]).isSome
#guard (limit pair widePair [pair]).isNone
#guard (limit (.union num txt) .bottom [num]).isNone
#guard (limit (.inter (wide num) (narrow txt)) (narrow num) [narrow num]).isSome
def mark : Mark 1 := raw ⟨1,0⟩
def hidden : Mark 1 := ⟨mark.key,fun _ => -1⟩
def fn : T := .arrow (narrow num) [mark] (wide num) [hidden]
def okFn : T := .arrow (wide num) [] (narrow num) [mark,hidden]
#guard (limit fn okFn [okFn]).isSome
#guard (limit fn fn [.arrow .top [] (narrow num) [hidden]]).isNone
#guard (limit fn fn [.arrow (wide num) [hidden] (narrow num) [hidden]]).isNone
#guard (limit fn fn [.arrow (wide num) [] (narrow num) [mark]]).isNone
#guard (limit fn fn [.arrow (wide num) [] (narrow num) []]).isNone

def stack (b : T) : Bounds T := (0,.tagged "next" (.var 0)) :: input (wide num) b
def target (a : T) : Target 1 :=
  {terminal := fun q => if q = 1 then some a else none,
   edges := [(0,"next",0),(0,"id",1)]}
def covers (b a : T) := (target a).demand.check (run (stack b) []) (.var 0) 0
#guard covers (narrow num) (narrow num)
#guard !(covers (narrow txt) (narrow num))
#guard covers (narrow txt) (narrow .top)
def deepMismatch : Bounds T := [(0,.tagged "next" (.var 1)),(1,.tagged "next" (.var 2)),
  (2,.tagged "next" (.var 0)),(0,.tagged "id" (Structural.payload (wide num))),
  (2,.tagged "id" (Structural.payload (wide txt)))]
#guard !(target (narrow num)).demand.check (run deepMismatch []) (.var 0) 0
#guard (target (narrow .top)).demand.check (run deepMismatch []) (.var 0) 0
def body : Open.Plan 1 := Open.one "id" (.isZero (.var 0)) (.var 0)
#guard ((profile 1).analyze (input num num) body).isSome
#guard ((profile 1).analyze (input num txt) body).isNone
def whole : Open.Plan 1 := Open.plan (.var 0) {vars := [.var 0]}
#guard (interval (stack (narrow num)) whole [] []).isNone
#guard ((profile 1).analyze (stack (narrow num)) whole
    [⟨.var 0,(target (narrow num)).demand,0⟩]).isSome
#guard ((profile 1).analyze (stack (narrow txt)) whole
    [⟨.var 0,(target (narrow num)).demand,0⟩]).isNone

def merged := run (input (wide num) (narrow txt)) []
def ids := Fields.slot merged [.var 0] "id"
#guard Fields.names merged [.var 0] = ["id"]
#guard ids.any fun i => Regular.accepts merged i (.int (wide num))
#guard ids.any fun i => Regular.accepts merged i (.int (narrow txt))
#guard ids.all fun i => (Target.bare (narrow .top)).demand.check merged i 0
#guard !(ids.all fun i => (Target.bare (narrow num)).demand.check merged i 0)
#guard (Fields.slot merged [.var 0] "other").isEmpty
#guard (Target.bare (narrow num)).demand.check (run (input (wide num) (narrow num))
    [.strip "id" (.var 0)]) (.strip "id" (.var 0)) 0
#guard !(Target.single "id" (narrow num)).demand.check merged (.var 0) 0
#guard (Target.single "id" (narrow .top)).demand.check merged (.var 0) 0

end Records

end Fresh.Effect.Branch.Regular.Tests

#print axioms Fresh.Effect.Branch.Regular.Den.name
#print axioms Fresh.Effect.Branch.Regular.Den.bool
#print axioms Fresh.Effect.Branch.Regular.path_iff
#print axioms Fresh.Effect.Branch.Regular.closed_of_step
#print axioms Fresh.Effect.Branch.Regular.induction
#print axioms Fresh.Effect.Branch.Regular.origin
#print axioms Fresh.Effect.Branch.Regular.solved_step
#print axioms Fresh.Effect.Branch.Regular.solved
#print axioms Fresh.Effect.Branch.Regular.certified
#print axioms Fresh.Effect.Branch.Regular.least
#print axioms Fresh.Effect.Branch.Regular.forced
#print axioms Fresh.Effect.Branch.Regular.productive
#print axioms Fresh.Effect.Branch.Regular.accepts_exact
#print axioms Fresh.Effect.Branch.Regular.cons_model
#print axioms Fresh.Effect.Branch.Regular.both_model
#print axioms Fresh.Effect.Branch.Regular.Form.model
#print axioms Fresh.Effect.Branch.Regular.Form.into
#print axioms Fresh.Effect.Branch.Regular.graph_iff
#print axioms Fresh.Effect.Branch.Regular.expand
#print axioms Fresh.Effect.Branch.Regular.restrict
#print axioms Fresh.Effect.Branch.Regular.solution_ok
#print axioms Fresh.Effect.Branch.Regular.minimum
#print axioms Fresh.Effect.Branch.Regular.exact_node
#print axioms Fresh.Effect.Branch.Regular.read_forced
#print axioms Fresh.Effect.Branch.Regular.independent
#print axioms Fresh.Effect.Branch.Regular.Form.miss_exact
#print axioms Fresh.Effect.Branch.Regular.Form.bind_exact
#print axioms Fresh.Effect.Branch.Regular.point_exact
#print axioms Fresh.Effect.Branch.Regular.literal_exact
#print axioms Fresh.Effect.Branch.Regular.label_point
#print axioms Fresh.Effect.Branch.Regular.lower_exact
#print axioms Fresh.Effect.Branch.Regular.constraints_exact
#print axioms Fresh.Effect.Branch.Regular.Den.symbol_eq
#print axioms Fresh.Effect.Branch.Regular.Demand.local_of
#print axioms Fresh.Effect.Branch.Regular.Demand.stopped
#print axioms Fresh.Effect.Branch.Regular.Demand.backtrack
#print axioms Fresh.Effect.Branch.Regular.Demand.checked
#print axioms Fresh.Effect.Branch.Regular.Demand.counter
#print axioms Fresh.Effect.Branch.Regular.Demand.check_exact
#print axioms Fresh.Effect.Branch.Regular.Demand.rejected
#print axioms Fresh.Effect.Branch.Regular.query_exact
#print axioms Fresh.Effect.Branch.Regular.infer_iff
#print axioms Fresh.Effect.Branch.Regular.complete
#print axioms Fresh.Effect.Branch.Regular.infer_exact
#print axioms Fresh.Effect.Branch.Regular.rejection
#print axioms Fresh.Effect.Branch.Regular.principal
#print axioms Fresh.Effect.Branch.Regular.later
#print axioms Fresh.Effect.Branch.Regular.flat_exact
#print axioms Fresh.Effect.Branch.Regular.Profile.observes
#print axioms Fresh.Effect.Branch.Regular.Profile.valid
#print axioms Fresh.Effect.Branch.Regular.Profile.analyze_exact
#print axioms Fresh.Effect.Branch.Regular.Profile.rejects
#print axioms Fresh.Effect.Branch.Regular.Profile.result
#print axioms Fresh.Effect.Branch.Regular.Profile.requires
#print axioms Fresh.Effect.Branch.Regular.int_point
#print axioms Fresh.Effect.Branch.Regular.bool_point
#print axioms Fresh.Effect.Branch.Regular.meets_finite
#print axioms Fresh.Effect.Branch.Regular.fits_finite
#print axioms Fresh.Effect.Branch.Regular.close_exact
#print axioms Fresh.Effect.Branch.Regular.term_iff
#print axioms Fresh.Effect.Branch.Regular.catch_iff
#print axioms Fresh.Effect.Branch.Regular.safe
#print axioms Fresh.Effect.Branch.Regular.Structural.row_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.check_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.payload_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.Target.tagged
#print axioms Fresh.Effect.Branch.Regular.Structural.Target.terminal_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.Target.bare_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.Target.single_tag
#print axioms Fresh.Effect.Branch.Regular.Structural.Target.joint
#print axioms Fresh.Effect.Branch.Regular.Structural.join_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.collected_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.collect_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.projected
#print axioms Fresh.Effect.Branch.Regular.Structural.interval_exact
#print axioms Fresh.Effect.Branch.Regular.Structural.interval_solved
#print axioms Fresh.Effect.Branch.Regular.Structural.interval_rejects
#print axioms Fresh.Effect.Branch.Regular.monotone
#print axioms Fresh.Effect.Branch.Regular.support
#print axioms Fresh.Effect.Branch.Regular.finite_witness
#print axioms Fresh.Effect.Branch.Regular.fits_all
#print axioms Fresh.Effect.Branch.Regular.Block.generated
#print axioms Fresh.Effect.Branch.Regular.Block.original
#print axioms Fresh.Effect.Branch.Regular.Block.exact
#print axioms Fresh.Effect.Branch.Regular.Block.rejected
#print axioms Fresh.Effect.Branch.Regular.Block.principal
#print axioms Fresh.Effect.Branch.Regular.Fields.unique
#print axioms Fresh.Effect.Branch.Regular.Fields.linked
#print axioms Fresh.Effect.Branch.Regular.Fields.member
#print axioms Fresh.Effect.Branch.Regular.Fields.merged
#print axioms Fresh.Effect.Branch.Regular.Fields.present
#print axioms Fresh.Effect.Branch.Regular.Fields.all
#print axioms Fresh.Effect.Branch.Regular.Chain.generated
#print axioms Fresh.Effect.Branch.Regular.Chain.closed
#print axioms Fresh.Effect.Branch.Regular.Chain.all_depths
#print axioms Fresh.Effect.Branch.Regular.Chain.inferred

namespace Fresh.Effect.Branch.Regular.Nested.Tests

def idCase := Open.one (n := 1) "id" (.var 0) (.var 0)
def idCatch := Open.catchPlan (n := 1) root .glob .nil (Open.returnId "id") {} ⟨.var 0,.var 0⟩

def records : Nodes 1 4
  | ⟨0,_⟩ => .var
  | ⟨1,_⟩ => .record [(7,0),(9,1)]
  | ⟨2,_⟩ => .record [(7,1)]
  | _ => .record [(7,2)]

def two : Batch 4 := {output := .var 0, rows :=
    [(0,.tagged "id" (.atom 3)),(0,.tagged "id" (.atom 4))]}
def merged := analyze records two [] idCase 5
def raised := analyze records two [] idCatch 5
def both (a : Answer 1 4) := decide ((0,2) ∈ a.types.cache ∧ (1,2) ∈ a.types.cache)
#guard merged.infer.any both
#guard raised.infer.any both
#guard (analyze records {two with rows := two.rows.reverse} [] idCase 5).infer.any both
#guard (analyze records {two with base := [(2,0)]} [] idCase 5).infer.isNone
#guard (analyze records {two with base := [(2,1)]} [] idCatch 5).infer.isNone
#guard (analyze records two [] idCase 3).infer.isNone
#guard (analyze records two [] idCase 4).infer.isNone
#guard merged.infer.any fun a => (merged.later a .any 0 [(2,0)]).isNone
#guard raised.infer.any fun a => (raised.later a (.bare 5) 0).isSome

def extra := {two with rows := (0,.tagged "other" (.atom 0)) :: two.rows}
def rest := Open.withRest (n := 1) "id" (.var 0)
def remain : Problem 1 4 := ⟨records,extra.plan rest,2⟩
def want (t : String) (i : Ref 4) : Policy 4 :=
  .target (fun q => if q = 1 then some i else some int) [(0,t,1)]
#guard (analyze records extra [] idCase 5).infer.isNone
#guard remain.infer.any fun a => (remain.later a (want "other" 0) 0).isSome
#guard remain.infer.any fun a => (remain.later a (want "other" 1) 0).isNone
#guard remain.infer.any fun a => (remain.later a (want "id" 5) 0).isNone

def deep : Problem 1 4 := ⟨records,{two with rows := [
    (0,.tagged "id" (.atom 3)),(0,.tagged "next" (.var 1)),
    (1,.tagged "next" (.var 2)),(2,.tagged "id" (.atom 4)),
    (2,.tagged "next" (.var 0))]},2⟩
def spine : Policy 4 := .target (fun q => if q = 1 then some 5 else none)
  [(0,"next",0),(0,"id",1)]
#guard deep.infer.any fun a => (deep.later a spine 0).any both
#guard deep.infer.any fun a => (deep.later a spine 0 [(2,0)]).isNone
#guard deep.infer.any fun a => (deep.later a (want "id" 5) 0).isNone

def mark : Mark 1 := raw ⟨1,0⟩
def hidden : Mark 1 := ⟨mark.key,fun _ => -1⟩
def functions (input output : Events 1) : Nodes 1 4
  | ⟨0,_⟩ => .var
  | ⟨1,_⟩ => .var
  | ⟨2,_⟩ => .arrow 2 [mark] 1 [hidden]
  | _ => .arrow 0 input 3 output

def fn (input output : Events 1) (cs : List (Edge 4) := []) :=
  analyze (functions input output)
    {output := .var 0, rows := [(0,.tagged "id" (.atom 4))], base := cs} [] idCase 5
#guard (fn [] [mark,hidden]).infer.any fun a =>
  decide ((0,2) ∈ a.types.cache ∧ (1,3) ∈ a.types.cache)
#guard (fn [mark] [hidden] [(2,1)]).infer.isNone
#guard (fn [] [hidden] [(1,2),(0,3)]).infer.isSome
#guard (fn [] [hidden] [(3,0)]).infer.isNone
#guard (fn [hidden] [hidden]).infer.isNone
#guard (fn [] [mark]).infer.isNone
#guard (fn [] []).infer.isNone

def number := Open.one (n := 1) "id" (.isZero (.var 0)) (.var 0)
def unknown : Batch 4 := {output := .var 0,rows := [(0,.tagged "id" (.atom 2))]}
#guard (analyze records unknown [] number 1).infer.any fun a => decide ((2,0) ∈ a.types.cache)
#guard (analyze records {unknown with base := [(1,2)]} [] number 1).infer.isNone
def guardPlan : Open.Plan 1 := Open.plan (.casesOf (.var 0)
    (.cons .bind (.lit (.int 1)) (some (.var 2))
      (.cons .bind (.lit (.int 0)) none .nil))) {vars := [.var 0,.var 1]}
def guardInput : Batch 4 := {two with rows := (1,.atom 2) :: two.rows}
#guard (analyze records guardInput [] guardPlan 0).infer.any fun a => decide ((2,1) ∈ a.types.cache)
#guard (analyze records {guardInput with base := [(0,2)]} [] guardPlan 0).infer.isNone

def resumePlan := Open.catchPlan (n := 1) root .glob (Flag.operations ⟨1,1⟩)
  (Open.returnId "id") {} ⟨.var 0,.var 0⟩
def resume : Problem 1 4 := ⟨records,two.plan resumePlan,2⟩
#guard resume.infer.any fun a => accepts a.table resume.batch.output (.int 3) &&
  accepts a.table resume.batch.output (.tag "id" (.int 4))
#guard resume.infer.any fun a => (resume.later a (.bare 5) 0).isNone
def mixed : Policy 4 := .target (fun _ => some 5) [(0,"id",1)]
#guard resume.infer.any fun a => (resume.later a mixed 0).any both
#guard resume.infer.any fun a => (resume.later a mixed 0 [(2,1)]).isNone

def packed : Nodes 1 4
  | ⟨0,_⟩ => .var
  | ⟨1,_⟩ => .pair 0 1
  | ⟨2,_⟩ => .variant 8 3
  | _ => .variant 8 2
def pack := analyze packed
  {output := .var 0, rows := [(0,.tagged "id" (.atom 4))]} [] idCase 5
#guard pack.infer.any fun a => decide ((3,2) ∈ a.types.cache)
#guard pack.infer.any fun a => (pack.later a .any 0 [(2,0)]).isNone

def recursiveRecords : Nodes 1 4
  | ⟨0,_⟩ => .var
  | ⟨1,_⟩ => .record [(7,0),(9,3)]
  | ⟨2,_⟩ => .record [(7,1),(9,4)]
  | _ => .record [(7,2),(9,5)]
def group : Block 1 :=
  [⟨1,{vars := [.var 0]},.casesOf (.var 0) (Open.returnId "id")⟩,
   ⟨0,{vars := [.var 1]},.tagged "id" (.var 0)⟩]
def recGroup := analyze recursiveRecords two group idCase 5
#guard recGroup.infer.any both
#guard recGroup.infer.any fun a => (recGroup.later a .any 0 [(2,0)]).isNone
#guard (analyze recursiveRecords extra group idCase 5).infer.isNone
#guard (analyze recursiveRecords {two with rows := []} group idCase 5).infer.any fun a =>
  !(accepts a.table recGroup.batch.output (.int 3))

#guard Cycle.loop.infer.isSome
#guard Cycle.loop.infer.any fun a => (Cycle.loop.later a .any 0 [(2,1)]).isNone

end Fresh.Effect.Branch.Regular.Nested.Tests

#print axioms Yulang.FiniteWorklist.nodup_bound
#print axioms Yulang.FiniteWorklist.saturated
#print axioms Yulang.FiniteHorn.saturate_length_le
#print axioms Yulang.RegularNestedModels.inspect_sound
#print axioms Yulang.RegularSchemeInference.infer_principal_exact
#print axioms Yulang.RegularSchemeInference.infer_none_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.local_of
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.bare_atom
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.joint
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.start
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.next
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.transfer
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.collect_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Policy.collect_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.translate_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.emit_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.edges_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.minimize
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.edge_models
#print axioms Fresh.Effect.Branch.Regular.Nested.row_refl
#print axioms Fresh.Effect.Branch.Regular.Nested.row_trans
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.model_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.model_edges
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.inferred_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.solved
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.capacity
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.output_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.bare_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.watch_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.plan_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.project_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Batch.block_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.analyze_models
#print axioms Fresh.Effect.Branch.Regular.Nested.analyze_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.more_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Problem.later_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.finite_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.one_output
#print axioms Fresh.Effect.Branch.Regular.Nested.Cycle.recursive
#print axioms Fresh.Effect.Branch.Regular.Nested.Cycle.preserved
#print axioms Fresh.Effect.Branch.Regular.Nested.Cycle.no_tree
#print axioms Fresh.Effect.Branch.Regular.Nested.Cycle.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Cycle.separation
#print axioms Fresh.Effect.Branch.Regular.Nested.one_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.catch_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.same_tag

namespace Fresh.Effect.Branch.Regular.Nested.Args.Tests

def main : Nodes 1 6
  | ⟨0,_⟩ => .var
  | ⟨1,_⟩ => .var
  | ⟨2,_⟩ => .arrow 0 [] 0 []
  | ⟨3,_⟩ => .record [(7,0)]
  | ⟨4,_⟩ => .record [(7,1)]
  | _ => .var

abbrev R := Ref 6
def slots : Tail 6 := fun _ _ => 7
def view (a : R) := inspect main slots a
def ps : Pattern R := [{ label := 7, input := 2, binder := 3, fallback := some 0 }]
def body : Problem 1 6 := ⟨main,{output := .zero,base := [(3,0)]},4⟩
def site (call : Call R) : Site 1 6 := ⟨body,ps,view,call⟩
def result (s : Stage (Answer 1 6)) := match s with
  | .ready a => some a.types.output.val
  | _ => none
def failed {A} : Stage A → Bool
  | .fail => true
  | _ => false
def pending {A} : Stage A → Bool
  | .wait => true
  | _ => false

#guard pack 19 (some true) (fun _ => some false) (.c []) = some ⟨none,[19]⟩
#guard pack 19 (some true) (fun _ => some false) (.c [.pos 1]) = some ⟨some [],[1]⟩
#guard pack 19 (some true) (fun _ => some false) (.direct [1]) = some ⟨none,[1]⟩
#guard pack 19 none (fun _ => some false) (.c [.pos 1]) = none
#guard pack 19 none (fun _ => none) (.c [.pos 2,.named 7 1,.pos 3,.named 8 4]) =
  some ⟨some [(7,1),(8,4)],[2,3]⟩
#guard result (site (.c [.pos 0])).infer = some 0
#guard failed (site (.c [])).infer
#guard failed (site (.direct [0])).infer
#guard result (site (.c [.named 7 0])).infer = some 4
#guard result (site (.c [.pos 0,.named 7 0,.named 9 1])).infer = some 0
#guard result (site (.c [.pos 5])).infer = some 4
#guard result (site (.c [.pos 5,.pos 0])).infer = some 0
#guard failed (site (.c [.pos 6])).infer
#guard failed (site (.c [.named 7 1])).infer
#guard failed (site (.c [.pos 1,.named 7 0])).infer
#guard failed (site (.c [.pos 5,.pos 0,.pos 0])).infer
#guard result (site (.c [.named 7 0,.named 7 1])).infer = some 4
#guard failed (site (.c [.named 7 1,.named 7 0])).infer

def explicit (d : Shape R) : Site 1 6 :=
  {site (.c [.pos 7,.pos 0]) with view := fun _ => .record d}
#guard result (explicit (.fixed empty)).infer = some 0
def required : Pattern R := [⟨7,2,3,none,.required⟩]
#guard failed {site (.c [.pos 0]) with params := required}.infer
#guard failed {site (.c [.named 8 0]) with params := required}.infer
#guard result {site (.c [.named 7 0]) with params := required}.infer = some 4
#guard failed {site (.c [.named 7 0]) with params := [⟨7,2,3,some 0,.required⟩]}.infer
#guard failed {site (.c [.named 7 0]) with params := [⟨7,2,3,none,.optional⟩]}.infer
#guard failed {site (.c [.named 7 0]) with params := [⟨7,2,3,some 1,.optional⟩]}.infer
#guard failed {site (.c [.named 7 0]) with params := ps ++ ([⟨9,2,3,none,.inferred⟩] : Pattern R)}.infer

def num : Shape R := .fixed (single 7 0)
def bit : Shape R := .fixed (single 7 1)
def hole : Shape R := .unknown (fun _ => 7)
#guard result (explicit (.merge num bit)).infer = some 0
#guard failed (explicit (.merge bit num)).infer
#guard failed (explicit (.alt num bit)).infer
#guard result (explicit (.merge (.alt (.fixed empty) num) num)).infer = some 0
#guard failed (explicit (.merge (.alt (.fixed empty) num) bit)).infer
#guard result (explicit (.merge num hole)).infer = some 0
def constrain (c : Site 1 6) (cs : List (Edge 6)) : Site 1 6 :=
  { c with body := {c.body with batch := {c.body.batch with base := c.body.batch.base ++ cs}} }
#guard failed (constrain (explicit (.merge hole num)) [(1,7)]).infer
#guard result (constrain (explicit (.merge num hole)) [(1,7)]).infer = some 0
#guard result (constrain (explicit (.merge hole num)) [(0,7)]).infer = some 0
#guard failed {explicit hole with params := required}.infer
#guard result {explicit (.merge hole num) with params := required}.infer = some 0

def delayed := site (.c [.pos 7])
def intLater := constrain delayed [(0,7),(7,0)]
def recordLater := constrain delayed [(5,7),(7,5)]
#guard pending delayed.infer
#guard pending (delayed.retry slots)
#guard pending ((constrain delayed [(7,0)]).retry slots)
#guard result (intLater.retry slots) = some 0
#guard result (recordLater.retry slots) = some 4
#guard failed ((constrain delayed [(6,7),(7,6)]).retry slots)
#guard failed ((constrain delayed [(1,7),(7,1)]).retry slots)

def tagged : Problem 1 6 := analyze main
    {output := .var 0, rows := [(0,.tagged "id" (.atom 4))]}
    [] (Open.one "id" (.var 0) (.var 0)) 4
def through := {site (.c [.named 7 1,.pos 0]) with body := tagged}
#guard result through.infer = some 0
#guard failed (constrain through [(3,0)]).infer
#guard pending {through with body := {tagged with focus := 7}}.infer

namespace Run
open Eval

abbrev Log := List Nat
def tick (x : Nat) : Eval.Expr Log Nat := fun s => (s.length,s ++ [x])
def args0 : List (Arg (Eval.Expr Log Nat)) :=
  [.pos (tick 10),.named 7 (tick 20),.pos (tick 30),.named 8 (tick 40)]
#guard arrange 99 none (fun _ => none) args0 [] =
  (some ⟨some [(7,1),(8,3)],[0,2]⟩,[10,20,30,40])
def composed := merge [field 7 (tick 10),field 7 (tick 20),field 8 (tick 30)] []
#guard composed.1 7 = some 0
#guard composed.1 8 = some 2
#guard composed.2 = [10,20,30]

def a : Binding Nat Nat Log := ⟨⟨7,0,0,some 0,.inferred⟩,1,fun _ s => (20,s ++ [10])⟩
def b : Binding Nat Nat Log :=
  ⟨⟨8,0,0,some 0,.inferred⟩,2,fun env s => ((env 1).getD 0 + 5,s ++ [11])⟩
def need : Binding Nat Nat Log := ⟨⟨9,0,0,none,.inferred⟩,3,fun _ => tick 12⟩
def args1 (r : Row Nat) := Eval.bind r [a,b] (single 1 99) []
#guard (args1 empty).2 = [10,11]
#guard ((args1 empty).1.bind (· 2)) = some 25
#guard (args1 (single 7 3)).2 = [11]
#guard ((args1 (single 7 3)).1.bind (· 2)) = some 8
#guard (args1 (fields [(7,1),(8,2)])).2.isEmpty
#guard (Eval.bind empty [a,need,b] empty []).1.isNone
#guard (Eval.bind empty [a,need,b] empty []).2 = [10]
#guard (Eval.bind empty [need,a,b] empty []).2 = []

end Run
end Fresh.Effect.Branch.Regular.Nested.Args.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.append
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.shadow
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Field.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Field.realized
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.inhabited
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.fixed_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.fixed_choices
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.merged
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.default_field
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Shape.hidden
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Param.check_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Param.expect_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Pattern.empty_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Pattern.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Pattern.default_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.insert_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.wait_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.stable
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.named_first
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.positional
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.pack_stable
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Stage.bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.named
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.by_position
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.no_retry
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.deferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.walk_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.check_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.all_pos
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.prepare_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.compile_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.deferred_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.cached
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.witness_sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.preserved
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.resume
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.order
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.state
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.named
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.strict
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.hidden
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.supplied
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.missing
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.miss
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.succeeds
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.covers_extend
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.safety
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Eval.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.spread_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.forward
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.same_input
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.omitted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.packed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.learned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.unchanged
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.retry_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Site.retry_principal

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Tests

def result {n k} : Stage (Answer n k) → Option Nat
  | .ready a => some a.types.output.val
  | _ => none

def failed {A} : Stage A → Bool
  | .fail => true
  | _ => false

def pending {A} : Stage A → Bool
  | .wait => true
  | _ => false

-- my f {x = 0} y = x + y
def f (args : Arguments) : Program :=
  ⟨[{ label := 7, name := 10, fallback := some (.num 0) }], [11], .add (.var 10) (.var 11), args⟩
def omitted := f (.ordinary (.c [.pos (.num 2)]))
def named := f (.ordinary (.c [.pos (.num 2),.named 7 (.num 1)]))
def written (r : Record) := f (.explicit r [.num 2] false)

#guard result omitted.infer = some 0
#guard omitted.run = some (.num 2)
#guard result named.infer = some 0
#guard named.run = some (.num 3)
#guard result (written .empty).infer = some 0
#guard (written .empty).run = omitted.run
#guard failed (f (.ordinary (.c []))).infer
#guard failed (f (.ordinary (.direct [.num 2]))).infer
#guard result (f (.explicit .empty [.num 2] true)).infer = some 0
#guard failed (f (.ordinary (.c [.pos (.bit true)]))).infer
#guard failed (f (.ordinary (.c [.named 7 (.bit false)]))).infer
#guard failed (written (.field 7 (.bit false))).infer
#guard failed (written (.field 9 (.var 404))).infer
#guard failed (written (.var 404)).infer
#guard failed {named with body := .var 7}.infer
#guard result {named with body := .bind 11 (.num 0) (.zero (.var 11))}.infer = some 1
#guard {named with body := .bind 11 (.num 0) (.zero (.var 11))}.run = some (.bit true)

def left := Record.field 7 (.num 4)
def right := Record.field 7 (.bit true)
def spread := written (.bind 1 left (.merge (.var 1) right))
#guard result spread.infer = some 0
#guard spread.run = some (.num 6)
#guard failed (written (.merge right left)).infer
#guard failed (written (.merge left (.field 7 (.zero (.bit false))))).infer
#guard failed (written (.branch (.bit true) left right)).infer
#guard failed (written (.branch (.num 0) left .empty)).infer
#guard result (written (.branch (.zero (.num 1)) left .empty)).infer = some 0
#guard (written (.branch (.zero (.num 1)) left .empty)).run = some (.num 2)

def next : Decl := ⟨8,12,some (.add (.var 10) (.num 5)),.optional⟩
def two := {named with params := named.params ++ [next], body := .add (.var 12) (.var 11)}
#guard result two.infer = some 0
#guard two.run = some (.num 8)
#guard failed {two with params := next :: named.params}.infer
#guard failed {named with params := [⟨7,10,some (.var 11),.optional⟩]}.infer
#guard failed {named with params := [⟨7,10,some (.bit false),.optional⟩]}.infer
#guard failed {named with params := [⟨7,10,none,.optional⟩]}.infer
#guard failed {omitted with params := [⟨7,10,none,.required⟩]}.infer
#guard result {named with params := [⟨7,10,none,.required⟩]}.infer = some 0

def mixed : List (Arg Term) :=
  [.pos (.num 3),.named 7 (.num 4),.pos (.num 5),.named 7 (.bit false)]
def sum : Program := {f (.ordinary (.c mixed)) with
  positional := [11,12], body := .add (.var 10) (.add (.var 11) (.var 12))}
#guard result sum.infer = some 0
#guard sum.run = some (.num 12)
#guard result {sum with args := packed mixed}.infer = some 0
#guard {sum with args := packed mixed}.run = sum.run
#guard failed {sum with args := .ordinary (.c (mixed ++ ([.named 7 (.zero (.bit true))] : List (Arg Term))))}.infer
#guard {sum with args := .ordinary (.c [.pos (.num 1),.pos (.num 2)])}.run = some (.num 3)

def curried := f (.ordinary (.c [.named 7 (.num 1)]))
#guard result curried.infer = result (f (.explicit (.field 7 (.num 1)) [] false)).infer
#guard (result curried.infer).isSome
def extra := f (.ordinary (.c [.pos (.num 1),.pos (.num 2)]))
#guard failed extra.infer
#guard pending {extra with body := .var 11}.infer

-- A later use of a monomorphic result constrains its original argument.
def identity (t : Term) := {omitted with body := .var 11, args := .ordinary (.c [.pos t])}
def use (t : Term) := Chain.bind 20 (identity t) (.result (f (.ordinary (.c [.pos (.var 20)]))))
#guard result (use (.num 3)).infer = some 0
#guard (use (.num 3)).run = some (.num 3)
#guard failed (use (.bit true)).infer
def fallback := Chain.bind 20 named (.result
  {omitted with params := [⟨7,10,some (.var 20),.optional⟩]})
#guard result fallback.infer = some 0
#guard fallback.run = some (.num 5)
#guard failed (Chain.bind 20 curried (.result (f (.ordinary (.c [.pos (.var 20)]))))).infer

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.some_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.pure_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.Yields_none
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.read_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.emit_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Build.bind_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Term.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Term.default_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Record.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.scalar_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.c_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Arguments.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.addr_fresh
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.addr_inj
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.layout_addr
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.disjoint
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.unique
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Unique.shifted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Unique.separate
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.unallocated
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.variable_input
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.spine
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.curry_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.define_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.generateAt_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.lowerAt_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.lower_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.deferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.ordinary_ready
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Each.length
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.positions_length
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Arguments.ready
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Spine.walkable
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.spine_ok
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.settledAt
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.within_arity
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Unique.split
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.apart
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.combine_owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.agree
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.realizes
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.combined
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.compiled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.compileAt_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.no_wait
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.no_wait
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.lower_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.proper
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Proper.up
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Proper.num
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Proper.bit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.extend
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Term.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.overlay_rel
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.fixed_rel
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.single_rel
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Record.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.values_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.collect_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.ordinary_supplies
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Arguments.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.positional_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.select_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.safeAt
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.safeAt
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.optional
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.positional_build
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.positional_values
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.omitted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.omitted_run
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.named_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.named_pattern
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Each.unpack
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.repack
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.packedAt
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.packed_instance
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.packed_values
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.packed_run

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.PartialTests

def f : Program :=
  ⟨[{label := 7, name := 10, fallback := some (.num 0)}],
    [11], .add (.var 10) (.var 11), .ordinary (.c [.named 7 (.num 1)])⟩

def remaining (e : LetCall) := match e.infer with
  | .ready (_,n) => some n
  | _ => none

def failed (e : LetCall) := match e.infer with
  | .fail => true
  | _ => false

def output (e : LetCall) := e.run.bind Returned.value?

-- my g = f(x = 1)
-- g 2
def g : LetCall := ⟨20,f,.result 20⟩
def useG := LetCall.once f 20 (.num 2)
#guard remaining g = some 1
#guard g.run.map Returned.arity = some 1
#guard remaining useG = some 0
#guard output useG = some (.num 3)
#guard failed (LetCall.once f 20 (.bit true))
#guard failed (LetCall.once f 20 (.var 44))
#guard failed ⟨20,f,.call 21 22 (.num 2) (.result 21)⟩
#guard failed ⟨20,f,.call 21 20 (.num 2) (.call 22 21 (.num 3) (.result 22))⟩
#guard failed ⟨20,f,.letVal 21 (.add (.var 20) (.num 1)) (.result 21)⟩

-- The caller shadows x with 30. The closure still has x = 1.
def shadowed : LetCall := ⟨20,f,.letVal 10 (.num 30) (.call 21 20 (.var 10) (.result 21))⟩
#guard remaining shadowed = some 0
#guard output shadowed = some (.num 31)
#guard failed ⟨20,f,.letVal 20 (.num 30) (.call 21 20 (.num 1) (.result 21))⟩

-- Reuse the original closure and read both scalar results.
def twice (a : Term) : LetCall :=
  ⟨20,f,.call 21 20 (.num 2) (.call 22 20 a (.letVal 23 (.add (.var 21) (.var 22)) (.result 23)))⟩
#guard remaining (twice (.num 5)) = some 0
#guard output (twice (.num 5)) = some (.num 9)
#guard output (twice (.var 21)) = some (.num 7)
#guard failed (twice (.bit false))

-- Capture the default for y after binding x, then supply two arguments in stages.
def curried : Program :=
  ⟨f.params ++ [⟨8,12,some (.add (.var 10) (.num 4)),.inferred⟩],
    [11,13],.add (.var 12) (.add (.var 11) (.var 13)), f.args⟩
def mid := LetCall.once curried 20 (.num 2)
def done : LetCall := ⟨20,curried,.call 21 20 (.num 2) (.call 22 21 (.num 3) (.result 22))⟩
#guard curried.start.map Returned.arity = some 2
#guard remaining mid = some 1
#guard mid.run.map Returned.arity = some 1
#guard remaining done = some 0
#guard output done = some (.num 10)
#guard failed {done with body := .call 21 20 (.num 2) (.call 22 21 (.bit false) (.result 22))}

def implicitPrefix := LetCall.once {curried with args := .ordinary (.c [.pos (.num 2)])} 20 (.num 3)
#guard remaining implicitPrefix = some 0
#guard output implicitPrefix = some (.num 9)
def row := Record.merge (.field 7 (.num 1)) (.field 7 (.bit true))
def explicitPrefix := LetCall.once {curried with args := .explicit row [.num 2] false} 20 (.num 3)
#guard remaining explicitPrefix = some 0
#guard output explicitPrefix = output done

-- Both uses constrain the same argument type even if the body just returns it.
def ident := {f with body := .var 11}
def shared : LetCall := ⟨20,ident,.call 21 20 (.bit false)
  (.call 22 20 (.num 2) (.letVal 23 (.zero (.var 22)) (.result 23)))⟩
#guard failed shared
#guard remaining (LetCall.once ident 20 (.bit false)) = some 0
#guard output (LetCall.once ident 20 (.bit false)) = some (.bit false)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.PartialTests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.supply_append
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.supply_value
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.capture_value
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.start_value
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.Typed.arity_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.supply_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.Typed.resume
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.capture
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Arguments.used_length
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.nodes_unique
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.start_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.start_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.save_aligned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.scalars_valid
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Slot.call_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Steps.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Steps.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.compiled_nodes
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Steps.add_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Steps.compile_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.lower_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.BaseScope.put_one
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.BaseScope.positional
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Term.terminal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Spine.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defines.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.returns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.scalar_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.closure_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Returned.capture_append
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.collect_more
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.once_run
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.together

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tests

def reply (v : Int) (b : Bool) : (o : Op) → o.Reply
  | .number _ => v
  | .flag _ => b

def play (v : Int) (b : Bool) : Tree Returned → List (Op × Int) × Option Returned
  | .fail => ([],none)
  | .done r => ([],some r)
  | .request o i k =>
    let (trace,r) := play v b (k (reply v b o))
    ((o,i) :: trace,r)

def result (t : Tree Returned) (v : Int) (b : Bool) :=
  (play v b t).2.bind Returned.value?

def accepted (p : Call) := match p.infer with
  | .ready _ => true
  | _ => false

def rejected (p : Call) := match p.infer with
  | .fail => true
  | _ => false

def amount := Rhs.ask (.number 5) (.var 10) 30
  (.pure (.add (.var 30) (.var 10)))
def check := Rhs.ask (.flag 5) (.var 11) 31 (.pure (.var 31))
def params : List Field := [
  ⟨1,10,some (.pure (.num 9)),.optional⟩,
  ⟨2,11,some amount,.optional⟩,
  ⟨3,12,some check,.optional⟩]
def initial : Call := ⟨params,[13],.add (.var 11) (.var 13),.ordinary (.c [.named 1 (.num 2)])⟩

#guard accepted initial
#guard initial.effects = [.number 5,.flag 5]
#guard parents initial.effects = [5]
#guard (play 7 true initial.start).1 = [(.number 5,2),(.flag 5,9)]
#guard (play 8 false initial.start).1 = [(.number 5,2),(.flag 5,10)]
#guard (play 7 true initial.start).2.map Returned.arity = some 1

-- Both calls share the same captured defaults.
def twice : Use := ⟨20,initial,.call 21 20 (.num 1) (.call 22 20 (.num 2)
  (.letVal 23 (.add (.var 21) (.var 22)) (.result 23)))⟩
def count (u : Use) := match u.infer with
  | .ready (_,n) => some n
  | _ => none

#guard count twice = some 0
#guard twice.trace = [.number 5,.flag 5]
#guard (play 7 true twice.run).1 = [(.number 5,2),(.flag 5,9)]
#guard result twice.run 7 true = some (.num 21)
#guard result twice.run 8 false = some (.num 23)

def supplied := {initial with args := .ordinary (.c [
  .named 2 (.num 6),.named 3 (.bit false),.pos (.num 3)])}
#guard accepted supplied
#guard supplied.effects = []
#guard (play 1 true supplied.start).1 = []
#guard result supplied.start 1 true = some (.num 9)

def inferredRow := {initial with args := .ordinary (.c [.pos (.num 3)])}
#guard accepted inferredRow
#guard (play 7 false inferredRow.start).1 = [(.number 5,9),(.flag 5,16)]
#guard result inferredRow.start 7 false = some (.num 19)

-- An abstract alternative permits absence even though this branch supplies field 2.
def branch := {initial with args := .explicit (.branch (.bit true) (.field 2 (.num 6)) .empty) [.num 3] false}
#guard accepted branch
#guard branch.effects = [.number 5,.flag 5]
#guard branch.trace = [.flag 5]
#guard result branch.start 9 false = some (.num 9)

def wrong := Rhs.ask (.flag 5) (.num 0) 32 (.pure (.zero (.var 32)))
def bad (rhs : Rhs) : Call :=
  ⟨[⟨3,12,some rhs,.optional⟩],[],.var 12,.ordinary (.c [.named 3 (.bit false)])⟩
#guard rejected (bad wrong)
#guard rejected (bad (.ask (.flag 5) (.bit false) 32 (.pure (.var 32))))
#guard rejected (bad (.ask (.flag 5) (.var 12) 32 (.pure (.var 32))))

def flags := {inferredRow with body := .var 12}
#guard accepted flags
#guard result flags.start 1 true = some (.bit true)
#guard result flags.start 1 false = some (.bit false)

def nested := Rhs.ask (.number 8) (.num 1) 30 (.ask (.number 8) (.var 30) 30 (.pure (.var 30)))
def repeatOp : Call := ⟨[⟨2,20,some nested,.optional⟩],[],.var 20,.explicit .empty [] false⟩
#guard accepted repeatOp
#guard parents repeatOp.effects = [8]
#guard repeatOp.trace = [.number 8,.number 8]
#guard (play 6 true repeatOp.start).1 = [(.number 8,1),(.number 8,6)]
#guard result repeatOp.start 6 true = some (.num 6)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tests

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Tests

def remaining (e : Block) := match e.infer with
  | .ready (_,n) => some n
  | _ => none

def failed (e : Block) := match e.infer with
  | .fail => true
  | _ => false

def output (e : Block) := e.run.bind Returned.value?

def idFn : Lambda := ⟨[],[10],.var 10⟩
def arg (a : Term) := Arguments.ordinary (.c [.pos a])

-- Two instantiations. Restrict just the second result to int.
def separately : Block := {fn := idFn, body := (.call 20 (arg (.bit true)) (.call 21 (arg (.num 2))
    (.letVal 22 (.add (.var 21) (.num 1)) (.result 22))))}
#guard remaining separately = some 0
#guard output separately = some (.num 3)
#guard failed {separately with body := .call 20 (arg (.bit true)) (.letVal 21 (.zero (.var 20)) (.result 21))}
#guard failed {separately with body := .call 20 (arg (.var 404)) (.result 20)}

-- Computing a partial result does not introduce a new polymorphic binder.
def residual : Block := {fn := idFn, body := .call 20 (.explicit .empty [] false) (.result 20)}
#guard remaining residual = some 1
#guard residual.run.map Returned.arity = some 1
def shared : Block := {fn := idFn, body := (.call 20 (.explicit .empty [] false)
  (.apply 21 20 (.bit true) (.apply 22 20 (.num 2)
    (.letVal 23 (.add (.var 22) (.num 1)) (.result 23)))))}
#guard failed shared
def freshTwice : Block := {fn := idFn, body := (.call 20 (.explicit .empty [] false)
  (.apply 21 20 (.bit true) (.call 30 (.explicit .empty [] false)
    (.apply 22 30 (.num 2) (.letVal 23 (.add (.var 22) (.num 1)) (.result 23))))))}
#guard remaining freshTwice = some 0
#guard output freshTwice = some (.num 3)
#guard failed {residual with body := (.call 20 (.explicit .empty [] false)
  (.letVal 22 (.zero (.var 20)) (.result 22)))}
#guard failed {residual with body := (.call 20 (arg (.num 2))
  (.apply 22 20 (.num 1) (.result 22)))}

-- Even an unused function must be well typed, including defaults.
def unused : Block := {fn := idFn, body := .letVal 20 (.num 2) (.result 20)}
#guard remaining unused = some 0
#guard output unused = some (.num 2)
#guard failed {unused with fn := {idFn with body := .var 404}}
#guard failed {unused with fn := {idFn with body := .add (.bit false) (.var 10)}}
#guard failed {unused with fn := {idFn with params := [⟨7,11,some (.var 404),.optional⟩]}}
#guard failed {unused with fn := {idFn with params := [⟨7,11,none,.optional⟩]}}
#guard remaining {unused with fn := {idFn with params := [⟨7,11,none,.required⟩]}} = some 0

-- A default sees the captured binding 40. Actual arguments see its shadow.
def add : Lambda :=
  ⟨[⟨7,11,some (.var 40),.optional⟩],[10],.add (.var 11) (.var 10)⟩
def captured : Block := ⟨add,.letVal 40 (.num 3)
  (.call 20 (arg (.var 40)) (.result 20)), single 40 (.num 5)⟩
#guard remaining captured = some 0
#guard output captured = some (.num 8)
#guard failed {captured with captured := empty}
#guard failed {captured with captured := single 40 (.bit false)}
#guard failed {captured with body := (.letVal 40 (.bit false)
  (.call 20 (arg (.var 40)) (.result 20)))}
def named : Block := {captured with body := .call 20 (.ordinary (.c [.named 7 (.num 4)])) (.apply 21 20 (.num 2) (.result 21))}
#guard remaining named = some 0
#guard output named = some (.num 6)

-- The staged walker may defer when the body is a variable. The closed
-- syntactic fragment nevertheless has a decision procedure.
def excess : Block := {fn := idFn, body := (.call 20
  (.ordinary (.c [.pos (.num 2),.pos (.num 4)])) (.result 20))}
#guard (match excess.infer with | .wait => true | _ => false)
#guard excess.solve.isNone
#guard shared.solve.isNone
#guard freshTwice.solve.isSome

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Tests

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Tests
open Defaults

def value (t : Tree Returned) : Option Value :=
  match t with
  | .done (.scalar v) => some v
  | _ => none

def readN (p : Nat) (v : Int) : Arm := ⟨.number p, fun _ => v⟩
def testN : Arm := ⟨.flag 5,fun i => decide (i < 0)⟩
def allow (arm : Arm) : Catcher := ⟨.only [5],arm⟩
def amount : Defaults.Field :=
  ⟨7,10,some (.ask (.number 5) (.num 0) 30 (.pure (.var 30))),.optional⟩
def requestId : Joint.Function := ⟨[amount],[11],.var 11⟩
def blank := Arguments.explicit .empty [] false
def supplied := Arguments.ordinary (.c [.named 7 (.num 3)])
def opList (b : Block) := b.infer.map Report.ops

-- Direct uses freshen the type of y. The same default is evaluated twice.
def fresh : Block := {fn := requestId, body := .call 20 blank (.apply 21 20 (.bit true)
    (.call 22 blank (.apply 23 22 (.num 2) (.letVal 24 (.add (.var 23) (.num 1)) (.result 24)))))}

#guard opList fresh = some [.number 5,.number 5]
#guard fresh.infer.map Report.row = some [5]
#guard fresh.infer.map Report.remaining = some 0
#guard (fresh.check [allow (readN 5 1)] (.only [])).isNone
#guard (fresh.check [allow (readN 5 1)] (.only [5])).isSome
#guard (fresh.check [allow (readN 5 1),allow (readN 5 2)] (.only [])).isSome
#guard (fresh.check [⟨.hidden,readN 5 1⟩] .glob).isNone
#guard (fresh.check [⟨.only [8],readN 5 1⟩] .glob).isNone
#guard (fresh.check [⟨.glob,readN 5 1⟩] .glob).isSome
#guard (Defaults.Tests.play 9 false ((readN 5 1).handle fresh.run)).1 = [(.number 5,0)]
#guard value (handleAll fresh.run [readN 5 1,readN 5 2]) = some (.num 3)

-- Reusing a computed identity shares the operand type and the match.
def mono (t : Term) : Block := {fn := requestId, body := .call 20 blank (.apply 21 20 t (.apply 23 20 (.num 2)
    (.letVal 24 (.add (.var 23) (.num 1)) (.result 24))))}
#guard (mono (.bit true)).infer.isNone
#guard opList (mono (.num 4)) = some [.number 5]
#guard value ((readN 5 8).handle (mono (.num 4)).run) = some (.num 3)
#guard ((mono (.num 4)).check [allow (readN 5 8)] (.only [])).isSome

-- A closure captures a real reply and a lexical reference. Reusing it
-- does not run the default again. Shadowing in the caller is local.
def add : Joint.Function :=
  ⟨[amount],[11],.add (.add (.var 10) (.var 11)) (.var 40)⟩
def reused (args : Arguments) : Block :=
  ⟨add,.letVal 40 (.num 2) (.call 20 args (.apply 21 20 (.var 40) (.apply 22 20 (.var 21)
    (.result 22)))),single 40 (.num 1)⟩
#guard opList (reused blank) = some [.number 5]
#guard value ((readN 5 3).handle (reused blank).run) = some (.num 10)
#guard value ((readN 5 (-3)).handle (reused blank).run) = some (.num (-2))
#guard opList (reused supplied) = some []
#guard value (reused supplied).run = some (.num 10)
#guard opList (reused (.explicit (.merge (.field 7 (.num 3)) (.field 7 (.bit false))) [] false)) = some []
#guard (reused (.explicit (.field 7 (.bit false)) [] false)).infer.isNone
def choose := reused (.explicit (.branch (.bit true) (.field 7 (.num 3)) .empty) [] false)
#guard opList choose = some [.number 5]
#guard value choose.run = some (.num 10)

-- The later default reads an earlier response. One family, different keys.
def flag : Defaults.Field :=
  ⟨8,12,some (.ask (.flag 5) (.var 10) 31 (.pure (.var 31))),.optional⟩
def sameParent : Block :=
  ⟨⟨[amount,flag],[11],.var 12⟩,.call 20 (.ordinary (.c [.pos (.num 2)])) (.result 20),empty⟩
#guard opList sameParent = some [.number 5,.flag 5]
#guard sameParent.infer.map Report.row = some [5]
#guard value (handleAll sameParent.run [readN 5 (-4),testN]) = some (.bit true)
#guard value (handleAll sameParent.run [testN,readN 5 4]) = some (.bit false)
#guard (sameParent.check [allow testN] (.only [])).isNone
#guard (sameParent.check [allow testN,allow (readN 5 4)] (.only [])).isSome

def unused : Block := {fn := requestId,body := .letVal 9 (.num 1) (.result 9)}
#guard opList unused = some []
#guard value unused.run = some (.num 1)
def ignored : Block := {unused with body := .call 20 blank unused.body}
#guard opList ignored = some [.number 5]
#guard value ((readN 5 999).handle ignored.run) = some (.num 1)
def malformed := {requestId with params :=
  [⟨7,10,some (.ask (.number 5) (.bit false) 30 (.pure (.var 30))),.optional⟩]}
#guard {unused with fn := malformed}.infer.isNone
#guard {unused with fn := malformed, body := .call 20 supplied (.result 20)}.infer.isNone

-- Only the closed procedure can reject an unresolved over-application.
def over : Program :=
  ⟨[amount.erase],[11],.var 11,.ordinary (.c [.pos (.num 1),.pos (.num 2)])⟩
#guard over.solve.isNone
#guard (LetCall.once over 20 (.num 4)).solve.isNone

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Safe.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Safe.map
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Safe.all
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Op.holds
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Rhs.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Rhs.default_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Rhs.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.effects_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.effects_least
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.parents_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.effects_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Safe.weaken
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Field.select_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.capture_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.supports
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.start_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Along.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Along.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Tree.Follows.bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Rhs.along
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Field.along
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.capture_along
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.capture_trace
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.along
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.order_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.order_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.checks_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Call.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults.Use.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.save_aligned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.ctx_valid
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.frozen_valid
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.frozen_base
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.initial_aligned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.Instance.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Uses.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.seed_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.declare_owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.declare_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.generate_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.compiled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.instantiate
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.before_owns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.before_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.join_owns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.join_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.step_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Uses.owns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Uses.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.Valid.bare
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.staged
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.lower_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Lambda.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.before_settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.join_settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Uses.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.no_wait
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.settled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.rejects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.scalar_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Uses.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.solved
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.wait_impossible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.solved
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Program.total
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.limit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.wait_impossible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.solved
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.total
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.LetCall.run_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.row_same
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.same_names
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.shape_same
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.events_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.same_effects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.least
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Path.then_inv
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Path.agrees
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.path_exists
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.tighten
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Bounded.pure
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Path.post
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Bounded.seq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.field_sub
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.trace_sub
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.invoke_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Real.extend
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.execute_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.matches_op
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.pass
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.preserve
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.path
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Bounded.handle
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Bounded.stack
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Bounded.empty
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.declares_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.invokes_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.types_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.typing_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.safe_paths
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.handled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.returns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.scalar
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.same_key
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.parent_permission
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.round_int
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.round_reply
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.marked_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.trace_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.different
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.compatible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.protected
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Arm.visible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.stack_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.machine_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.permits_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.conforms_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.under_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.checked
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.accepted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.checked_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.checked_principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.checked_closed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.pure_events
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.pure_select
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.pure_capture
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.pure_invoke
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.pure_execute
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint.Block.conservative

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Interval
open Rec

-- down n = if n == 0 then 42 else wrap(n - 1).next
-- box.next self = down(payload self)
def down : Definitions := {
  names := [0,1,2]
  param := fun
    | 1 => .plain (.var 7)
    | 2 => .method "box" "next" (.var 9)
    | _ => .plain (.atom .int)
  body := fun
    | 1 => .one (.ret (.pack "box" .input))
    | 2 => .one (.call 0 (.unpack "box" 11))
    | _ => .ifZero (.ret (.lit (.num 42))) (.dot 1 "next" 10 .dec)
}

def amount : Defaults.Field :=
  ⟨7,10,some (.ask (.number 5) (.num 0) 30 (.pure (.var 30))),.optional⟩
def add : Joint.Function := ⟨[amount],[11],.add (.var 10) (.var 11)⟩
def identity : Joint.Function := ⟨[],[11],.var 11⟩
def blank := Arguments.explicit .empty [] false
def supplied := Arguments.ordinary (.c [.named 7 (.num 3)])

def client (arg : Arguments) : Rec.Module := {
  defs := down
  fns := [add,identity]
  body := .call 4 0 arg (.apply 5 4 (.num 1)
    (.invoke 6 0 (.var 5) (.call 7 1 blank (.apply 8 7 (.var 6)
      (.letVal 9 (.add (.var 8) (.num 1)) (.result 9))))))
}
def demo := client blank

def answer (n : Int) : Joint.Catcher := ⟨.only [5],⟨.number 5,fun _ => n⟩⟩
def observe (e : Rec.Module) (cs : List Joint.Catcher) (depth : Nat) : Outcome Value :=
  match (e.check cs (.only [])).head? with
  | none => .stuck
  | some r => match Joint.handleAll (e.run r depth) (cs.map Joint.Catcher.arm) with
    | .done (some (.scalar v)) => .ok v
    | .done none => .timeout
    | _ => .stuck

def initial := Scc.Online.stage down.group []
def plan := (Scc.Online.infer down.group).map (·.plan)
#guard !(Components.same initial.graph 0 2)
#guard (Scc.fetch (initial.warm down.group.dots []) 0).isNone
#guard (Scc.fetch (initial.warm down.group.dots []) 1).isSome
#guard (Scc.fetch (initial.warm down.group.dots []) 2).isNone
#guard plan.map (fun p => p.map (·.2.target)) = some [2]
#guard plan.map (fun p => Components.same (down.group.program p).graph 0 2) = some true
#guard demo.infer.map (·.route) = [[(0,⟨.int,.int⟩)]]
#guard demo.infer.map (·.report.ops) = [[.number 5]]
#guard (demo.check [] (.only [])).isEmpty
#guard (demo.check [⟨.hidden,(answer 1).arm⟩] .glob).isEmpty
#guard observe demo [answer 1] 4 = .timeout
#guard observe demo [answer 1] 5 = .ok (.num 43)
#guard observe demo [answer 1] 8 = .ok (.num 43)
#guard observe demo [answer (-2)] 8 = .timeout
#guard (client supplied).infer.map (·.report.ops) = [[]]
#guard observe (client supplied) [] 10 = .ok (.num 43)

-- The method depends on the payload of the receiver, which the producer
-- obtains from its input. Removing the owner, duplicating the method or
-- changing the payload makes this block untypable.
def noOwner := {down with names := [0,1]}
def ambiguous := {down with
  names := [0,1,2,3]
  param := fun i => if i = 3 then down.param 2 else down.param i
  body := fun i => if i = 3 then down.body 2 else down.body i}
def wrongPayload := {down with body := fun
  | 1 => .one (.ret (.pack "box" (.lit (.bit true))))
  | i => down.body i}
#guard {demo with defs := noOwner}.infer.isEmpty
#guard {demo with defs := ambiguous}.infer.isEmpty
#guard {demo with defs := wrongPayload}.infer.isEmpty

-- A pure identity has two independent instances. Capturing the type
-- slot forces both uses to agree even though each is possible alone.
def poly : Definitions := {
  names := [0]
  param := fun _ => .plain (.var 7)
  body := fun _ => .one (.ret .input)}
def shared := {poly with captured := [7]}
def pair : Rec.Module := {
  defs := poly
  fns := []
  body := .invoke 4 0 (.bit true) (.invoke 5 0 (.num 3) (.result 5))}
def one (t : Term) := {pair with defs := shared, body := .invoke 4 0 t (.result 4)}
#guard pair.infer.map (·.route) = [[(0,⟨.bool,.bool⟩),(0,⟨.int,.int⟩)]]
#guard observe pair [] 1 = .ok (.num 3)
#guard (one (.bit true)).infer.length = 1
#guard (one (.num 3)).infer.length = 1
#guard {pair with defs := shared}.infer.isEmpty
#guard {pair with body := .invoke 4 1 (.num 1) (.result 4)}.infer.isEmpty
#guard {pair with body := .invoke 4 0 (.bit true) (.letVal 5 (.add (.var 4) (.num 1))
  (.result 5))}.infer.isEmpty

-- Filter impossible suffixes before adding the first call.
def ints := {poly with param := fun _ => .plain (.atom .int)}
def two := {pair with
  defs := ints
  body := .invoke 4 0 (.num 1) (.invoke 5 0 (.var 4) (.result 5))}
#guard two.body.routes.length = 16
#guard (Scc.Online.infer ints.group).map (fun x => (two.body.candidates x).length) = some 4
#guard (Scc.Online.infer ints.group).map (fun x => (two.body.pruned x).length) = some 1
#guard two.infer.length = 1
#guard two.block.infer.length = 1

-- Unguarded recursion can be typed at both scalar result types.
-- Neither answer makes a runtime call with insufficient depth get stuck.
def loop := {poly with body := fun _ => .one (.call 0 .input)}
def forever := {one (.num 4) with defs := loop}
#guard forever.infer.map (·.route) = [[(0,⟨.int,.int⟩)],[(0,⟨.int,.bool⟩)]]
#guard observe forever [] 8 = .timeout
def forceInt := {forever with body := .invoke 4 0 (.num 4) (.letVal 5 (.add (.var 4) (.num 1))
  (.result 5))}
#guard forceInt.infer.map (·.route) = [[(0,⟨.int,.int⟩)]]

-- The same saved closure is monomorphic even across recursive calls.
def both (separate : Bool) : Rec.Module := {
  defs := poly
  fns := [identity]
  body :=
    let tail := Uses.apply (fs := [identity]) 8 (if separate then 7 else 4) (.num 2)
      (.invoke 9 0 (.var 8) (.letVal 10 (.add (.var 9) (.num 1)) (.result 10)))
    .call 4 0 blank (.apply 5 4 (.bit true) (if separate then .call 7 0 blank tail else tail))
}
#guard (both false).infer.isEmpty
#guard observe (both true) [] 1 = .ok (.num 3)
def wrongUnused : Joint.Function := ⟨[],[],.add (.num 1) (.bit false)⟩
def unused : Rec.Module := ⟨poly,[identity,wrongUnused],.letVal 4 (.num 1) (.result 4),empty⟩
#guard unused.infer.isEmpty
def twice : Rec.Module := {
  defs := poly
  fns := [add]
  body := .call 4 0 blank (.apply 5 4 (.num 1)
    (.invoke 6 0 (.var 5) (.call 7 0 blank (.apply 8 7 (.var 6) (.result 8)))))
}
#guard (twice.check [answer 3] (.only [])).isEmpty
#guard (twice.check [answer 3] (.only [5])).map (·.report.ops) = [[.number 5]]
#guard observe twice [answer 3,answer 4] 1 = .ok (.num 8)
def closure : Rec.Module :=
  ⟨poly,[identity],.invoke 4 0 (.num 5) (.call 5 0 blank (.result 5)),empty⟩
#guard closure.infer.map (·.report.remaining) = [1]
def invalid : Rec.Module :=
  ⟨poly,[identity],.call 5 0 blank (.invoke 6 0 (.var 5) (.result 6)),empty⟩
#guard invalid.infer.isEmpty

-- The source contains next before its receiver type can be known.
-- Unblocking wrap first is necessary for next to expose the cycle.
def late : Definitions := {
  names := [0,1,2,3,4]
  param := fun
    | 3 => .plain (.var 12)
    | 4 => .method "inner" "wrap" (.var 13)
    | i => down.param i
  body := fun
    | 1 => .one (.dot 3 "wrap" 14 .input)
    | 3 => .one (.ret (.pack "inner" .input))
    | 4 => .one (.ret (.pack "box" (.unpack "inner" 15)))
    | i => down.body i}
def delayed := {demo with defs := late}
def delayedResult (e : Rec.Module) :=
  e.infer.head?.map fun r =>
    let plan := r.group.plan
    let returns43 := match Joint.handleAll (e.run r 5) [(answer 1).arm] with
      | .done (some (.scalar (.num 43))) => true
      | _ => false
    (plan.map (·.2.target),Components.same (e.defs.group.program plan).graph 0 2,returns43)

#guard late.group.dots.map (·.site.key) = ["next","wrap"]
#guard delayedResult delayed = some ([4,2],true,true)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Outcome.Safe.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Outcome.Safe.map
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.declare_owned
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.declare_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.exhaustive
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.meets
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.allows_cons
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.invoke_routes
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.route_count
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Scalar.accepts_iff
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Declarations.bare
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.run_typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.argument_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.owns
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.covers_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.lower_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.attempt_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.introduce
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.witnessed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.models_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.fixed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.resolved
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.captures
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.frozen
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.cycle
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.available_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.available_subset
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.available_empty
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.keep_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.pruned_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.pruned_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.pruned_bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.extension_count
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.attempt_filter
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.pruned_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.handled
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.checked
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.accepted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.checked_principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.checked_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.checked_closed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embedUses_ops
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embedUses_count
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embedUses_types
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.noGroup_valid
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_ops
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_count
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_size
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.one_decl
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_at
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.atBank_cast
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_typing
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_solution
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_hasSolution
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Has.up
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Has.number
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Has.unpack
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Arg.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.selected
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Preserves.call
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.lookup_hit
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.preserves
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.entering
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.leaving
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.implements
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.respects
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.failed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.same_run
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.checked_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.closed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Extends.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Action.more
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.more
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Growth.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Growth.handle
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Growth.stack
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Growth.done
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.growth
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.more
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.stable
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.unique
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Arg.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Body.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Action.exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.checks_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.at_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.instance_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.valid_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Definitions.accepts_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.typed_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.rejected
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec.Module.source_principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_instance
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_principal
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_rejection
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.assoc
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_exec
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.embed_run

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Mono Rec

def runImage (e : Rec.Module) (cs : List Joint.Catcher) (depth : Nat) : Outcome Value :=
  match compileChecked e cs (.only []) with
  | none => .stuck
  | some p => match Joint.handleAll (p.runDense depth) (cs.map Joint.Catcher.arm) with
    | .done (some (.scalar v)) => .ok v
    | .done none => .timeout
    | _ => .stuck

#guard (Fresh.Mono.compile demo).map Program.image = some
  ⟨[(0,.ifZero (.ret (.const 42)) (.chain 1 2 .pred)),(1,.one (.ret .input)),
    (2,.one (.call 0 .input))],[.intInt 0]⟩
#guard runImage demo [answer 1] 4 = .timeout
#guard runImage demo [answer 1] 5 = .ok (.num 43)
#guard runImage demo [answer (-2)] 15 = .timeout
#guard runImage delayed [answer 1] 5 = .ok (.num 43)
#guard runImage (client supplied) [] 10 = .ok (.num 43)
#guard (compileChecked demo [] (.only [])).isNone
#guard (compileChecked demo [⟨.hidden,(answer 1).arm⟩] .glob).isNone
#guard (compileChecked twice [answer 3] (.only [])).isNone
#guard runImage twice [answer 3,answer 4] 1 = .ok (.num 8)
#guard (Fresh.Mono.compile pair).map Program.image =
  some ⟨[(0,.one (.ret .input))],[.boolBool 0,.intInt 0]⟩
#guard runImage pair [] 1 = .ok (.num 3)
#guard runImage forever [] 8 = .timeout
#guard (Fresh.Mono.compile forever).map (·.image.entries) = some [.intInt 0]
#guard (Fresh.Mono.compile {pair with defs := shared}).isNone
#guard (Fresh.Mono.compile {demo with defs := ambiguous}).isNone
#guard (Fresh.Mono.compile {demo with defs := wrongPayload}).isNone
#guard (Fresh.Mono.compile invalid).isNone
#guard (Fresh.Mono.compile unused).isNone
#guard (Fresh.Mono.compile (both false)).isNone
#guard runImage (both true) [] 1 = .ok (.num 3)
#guard (assemble down []).read 0 = none
#guard plan.map (fun p => instructions (assemble down p)) = some 4
#guard plan.map (fun p => (assembleMetered down p).2) = some 17

def countSearch (e : Rec.Module) :=
  let result := e.block.metered
  (result.leaves,result.tests)

def repeats : Nat → Uses []
  | 0 => .result 4
  | n+1 => .invoke 4 0 (.num 1) (repeats n)

#guard countSearch pair = (5,5)
#guard countSearch {pair with defs := shared} = (8,5)
#guard countSearch {pair with body := .letVal 4 (.num 1) (.result 4)} = (1,0)
#guard countSearch {forever with body := repeats 7} = (1,7)

def sparseCode : Fresh.Mono.Table :=
  (((.empty : Fresh.Mono.Table).write 1000000000000 (.one (.ret .pred))).write 0
    (.one (.call 1000000000000 .input))).write 5 (.one (.ret (.const 7)))

#guard sparseCode.readCost 1000000000000 = 40
#guard sparseCode.read 5 = some (.one (.ret (.const 7)))
#guard sparseCode.listing.length = 3
#guard (Image.mk sparseCode.listing [.intInt 0]).load.run 0 2 (.num 10) = .ok (.num 9)
#guard (Image.mk sparseCode.listing [.intInt 0]).load.run 0 1 (.num 10) = .timeout
#guard (Image.mk sparseCode.listing [.intInt 0]).load.run 0 2 (.bit true) = .stuck
#guard (Image.mk sparseCode.listing [.intInt 0]).load.run 1 2 (.num 10) = .stuck

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Mono.Index.height_zero
#print axioms Fresh.Mono.Index.height_succ
#print axioms Fresh.Mono.Index.read_empty
#print axioms Fresh.Mono.Index.read_zero
#print axioms Fresh.Mono.Index.read_succ
#print axioms Fresh.Mono.Index.read_write
#print axioms Fresh.Mono.Index.readMetered_fst
#print axioms Fresh.Mono.Index.readCost_le
#print axioms Fresh.Mono.Index.writeMetered_eq
#print axioms Fresh.Mono.Index.writeMetered_fst
#print axioms Fresh.Mono.Index.writeCost_eq
#print axioms Fresh.Mono.Index.writeCost_le
#print axioms Fresh.Mono.Index.nodes_write_le
#print axioms Fresh.Mono.Index.drain_eq
#print axioms Fresh.Mono.Index.items_node
#print axioms Fresh.Mono.Index.items_mem
#print axioms Fresh.Mono.Index.listing_mem
#print axioms Fresh.Mono.Index.items_keys
#print axioms Fresh.Mono.Index.items_unique
#print axioms Fresh.Mono.Index.listing_unique
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.bind_safe_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.specialize_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.specialize_at
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.specialize_eq
#print axioms Fresh.Mono.Sim.bind
#print axioms Fresh.Mono.erase_arg
#print axioms Fresh.Mono.Part.cons
#print axioms Fresh.Mono.Part.nil
#print axioms Fresh.Mono.Draft.cons
#print axioms Fresh.Mono.Draft.nil
#print axioms Fresh.Mono.sketch_owned
#print axioms Fresh.Mono.Part.Owned.chosen
#print axioms Fresh.Mono.Draft.Owned.chosen
#print axioms Fresh.Mono.Part.Owned.other
#print axioms Fresh.Mono.Draft.Owned.other
#print axioms Fresh.Mono.picks
#print axioms Fresh.Mono.total
#print axioms Fresh.Mono.install_exact
#print axioms Fresh.Mono.patch_same
#print axioms Fresh.Mono.patch_exact
#print axioms Fresh.Mono.emit_exact
#print axioms Fresh.Mono.assembled
#print axioms Fresh.Mono.arm_targets
#print axioms Fresh.Mono.targets
#print axioms Fresh.Mono.simulate_action
#print axioms Fresh.Mono.simulate_body
#print axioms Fresh.Mono.simulate
#print axioms Fresh.Mono.entry_eq
#print axioms Fresh.Mono.decoded
#print axioms Fresh.Mono.simulated
#print axioms Fresh.Mono.export_eq
#print axioms Fresh.Mono.lowers
#print axioms Fresh.Mono.lower_at
#print axioms Fresh.Mono.lower_eq
#print axioms Fresh.Mono.generated
#print axioms Fresh.Mono.generate_eq
#print axioms Fresh.Mono.execution
#print axioms Fresh.Mono.safe
#print axioms Fresh.Mono.checked
#print axioms Fresh.Mono.closed
#print axioms Fresh.Mono.Cost.fold
#print axioms Fresh.Mono.Cost.install_check
#print axioms Fresh.Mono.Cost.patch_check
#print axioms Fresh.Mono.Cost.emit_check
#print axioms Fresh.Mono.assembleMetered_spec
#print axioms Fresh.Mono.assembleMetered_fst
#print axioms Fresh.Mono.work_le
#print axioms Fresh.Mono.Cost.sum_uniform
#print axioms Fresh.Mono.Cost.perm_sum
#print axioms Fresh.Mono.Cost.arm_weight
#print axioms Fresh.Mono.Cost.body_weight
#print axioms Fresh.Mono.Cost.names_weight
#print axioms Fresh.Mono.work_uniform
#print axioms Fresh.Mono.plan_weight_le
#print axioms Fresh.Mono.plan_length_le
#print axioms Fresh.Mono.work_resolved
#print axioms Fresh.Mono.work_resolved_uniform
#print axioms Fresh.Mono.Cost.instructions_write
#print axioms Fresh.Mono.Cost.emit_growth
#print axioms Fresh.Mono.Cost.table_growth
#print axioms Fresh.Mono.code_size
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.find_flat
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.search_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.firstResult_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.firstResult_mem
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.firstResult_none
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Meter.choose_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Meter.choose_bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.internalNodes_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.measure_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.measure_bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.measure_fast
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.metered_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.metered_bound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.metered_fast
#print axioms Fresh.Mono.emitted
#print axioms Fresh.Mono.compiled
#print axioms Fresh.Mono.compile_none
#print axioms Fresh.Mono.correct
#print axioms Fresh.Mono.bounds
#print axioms Fresh.Mono.accepted
#print axioms Fresh.Mono.checked_correct
#print axioms Fresh.Mono.compiled_safe
#print axioms Fresh.Mono.compiled_closed
#print axioms Fresh.Mono.entries_exact
#print axioms Fresh.Mono.labels
#print axioms Fresh.Mono.specialized
#print axioms Fresh.Mono.linked
#print axioms Fresh.Mono.checked_linked
#print axioms Fresh.Mono.select_eq
#print axioms Fresh.Mono.dispatch_eq
#print axioms Fresh.Mono.vm_eq
#print axioms Fresh.Mono.execute_eq
#print axioms Fresh.Mono.number_other
#print axioms Fresh.Mono.numbered
#print axioms Fresh.Mono.load_fetch
#print axioms Fresh.Mono.load_entry
#print axioms Fresh.Mono.relocate_select
#print axioms Fresh.Mono.selected_targets
#print axioms Fresh.Mono.relocated
#print axioms Fresh.Mono.dense_eq
#print axioms Fresh.Mono.interpret_eq
#print axioms Fresh.Mono.runDense_eq
#print axioms Fresh.Mono.runDense_correct
#print axioms Fresh.Mono.runDense_checked
#print axioms Fresh.Mono.runDense_closed

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Mono Rec
def predictCosts (e : Rec.Module) := do
  let x ← Fresh.Interval.Scc.Online.infer e.defs.group
  let m := e.block.measuredDecision x
  pure ((queries x e.block.targets).length,m.leaves,m.tests,m.result.isSome)

def repeatMixed : Nat → Uses []
  | 0 => .result 4
  | n+1 => .invoke 3 0 (.bit true) (.invoke 4 0 (.num 2) (repeatMixed n))

def mixed := {pair with body := repeatMixed 8}
def withLocal := {pair with
  body := .letVal 4 (.bit true) (.invoke 5 0 (.var 4) (.invoke 6 0 (.bind 4 (.num 3) (.var 4)) (.result 6)))}

#guard predictCosts pair = some (4,1,0,true)
#guard predictCosts {pair with defs := shared} = some (4,1,0,false)
#guard predictCosts mixed = some (4,1,0,true)
#guard predictCosts withLocal = some (4,1,0,true)
#guard predictCosts two = some (4,1,0,true)
#guard predictCosts forever = some (4,1,1,true)
#guard predictCosts (one (.bit false)) = some (4,1,0,true)
#guard predictCosts {two with body := .invoke 4 0 (.bit true) (.result 4)} = some (4,0,0,false)
#guard predictCosts {pair with body := .invoke 4 8 (.bit true) (.result 4)} = some (4,0,0,false)
#guard predictCosts unused = some (0,1,0,false)
#guard (compileSelected withLocal).map (·.image.entries) = some [.boolBool 0,.intInt 0]
#guard (compileSelected {pair with defs := shared}).isNone
#guard (checkSelected demo [] (.only [])).isNone
#guard (checkSelected demo [answer 1] (.only [])).map (·.image.entries) = some [.intInt 0]

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.no_facts
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Agrees.bind
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Agrees.save
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.shape_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.fits_of_argument
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.survey_read
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.offered_mem
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.trace_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.key_count
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.queries_le
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Prediction.extend
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.predicted
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.predict_safe
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.permits_prediction
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.fixed_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.impossible_empty
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.selectResult_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Uses.simple_predict
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.measuredDecision_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.single_attempt
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block.simple_bound
#print axioms Fresh.Mono.compileSelected_eq
#print axioms Fresh.Mono.checkSelected_eq
#print axioms Fresh.Mono.selected_correct

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Local Rec
def localId : Definitions := {
  names := [17]
  param := fun _ => .plain (.var 7)
  body := fun _ => .one (.ret .input)}
def localPair : Uses [] :=
  .invoke 4 17 (.bit true) (.invoke 5 17 (.num 3) (.result 5))
def localBad : Uses [] := .invoke 4 17 (.zero (.bit true)) (.result 4)
def localDiverge := {localId with body := fun _ => .one (.call 17 .input)}
def localAlias : Uses [] :=
  .letVal 4 (.bit true) (.invoke 5 17 (.bind 4 (.num 3) (.var 4))
    (.letVal 5 (.add (.var 5) (.num 1)) (.result 4)))

#guard (Local.select localId.group empty localPair).map (·.output) = some .int
#guard (Local.select {localId with captured := [7]}.group empty localPair).isNone
#guard (Local.select localId.group empty localAlias).map (·.output) = some .bool
#guard (Local.select localId.group empty localBad).isNone
#guard (Local.select localDiverge.group empty localPair).map (·.route) =
  some [(17,⟨.bool,.int⟩),(17,⟨.int,.int⟩)]
#guard (Local.select localId.group (single 4 (.bit false)) (.result 4)).map (·.output) = some .bool
#guard (Local.select localId.group empty (.apply 1 2 (.num 1) (.result 1))).isNone
#guard (Local.run empty localPair [(17,⟨.bool,.int⟩)]).isNone
#guard (Local.run empty localAlias [(18,⟨.int,.int⟩)]).isNone
#guard (Local.run empty localAlias [(17,⟨.int,.int⟩),(17,⟨.int,.int⟩)]).isNone
#guard Local.cost empty localAlias [(17,⟨.int,.int⟩)] = (some .bool,11)
#guard Local.cost empty localBad [(17,⟨.bool,.bool⟩)] = (none,3)
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.context_save
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.sub
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.typed
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.locals_save
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.ctx
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.route
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.models
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.initial_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.inhabited
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.lower
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.feasible
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.inferred
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.accepts
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.accept_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.search_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.select_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.rejected
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.measure_spec
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.linear

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Mono
def runLocal (ds : Rec.Definitions) (b : Uses []) (depth : Nat) :=
  (direct ds empty b).map fun p => (p.output,p.run depth)

#guard runLocal localId localPair 1 = some (.int,.ok (.num 3))
#guard runLocal localId localAlias 1 = some (.bool,.ok (.bit true))
#guard runLocal localId localPair 0 = some (.int,.timeout)
#guard runLocal localDiverge localPair 12 = some (.int,.timeout)
#guard runLocal localId (.letVal 7 (.zero (.add (.num 1) (.num (-1)))) (.result 7)) 0 =
  some (.bool,.ok (.bit true))
#guard (direct localId empty localBad).isNone
#guard (direct {localId with captured := [7]} empty localPair).isNone
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Mono.direct_eq
#print axioms Fresh.Mono.direct_rejected
#print axioms Fresh.Mono.store_frame
#print axioms Fresh.Mono.frame_set
#print axioms Fresh.Mono.scalar_execute_eq
#print axioms Fresh.Mono.direct_execution
#print axioms Fresh.Mono.direct_witness
#print axioms Fresh.Mono.direct_safe

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Mono
def probePair := {down with body := fun
  | 0 => .ifZero (.dot 1 "next" 10 .input) (.dot 1 "next" 20 .dec)
  | i => down.body i}

def probeCost (ds : Rec.Definitions) :=
  let r := Fresh.Mono.resolve ds
  (r.rounds,r.graphs,r.result.map (·.plan.length))

#guard probeCost localId = (0,0,some 0)
#guard probeCost down = (1,1,some 1)
#guard probeCost probePair = (1,1,some 2)
#guard probeCost noOwner = (1,1,none)
#guard probeCost ambiguous = (1,1,none)
#guard probeCost wrongPayload = (1,1,none)

-- The first round exposes wrap, the second either finds next or stops.
def missingNext := {late with names := [0,1,3,4]}
#guard probeCost late = (2,3,some 2)
#guard probeCost missingNext = (2,3,none)
#guard (Fresh.Mono.resolve late).result.map (·.plan.map (·.2.target)) = some [4,2]

open Fresh.Interval in
private def referenceTrials (cs : Constraints) :=
  let edges := (saturate cs).filter fun e => decide (e.1 ≠ e.2)
  cs.length + (edges.map fun (x,y) =>
    (children x y).length + (edges.filter fun e => decide (e.1 = y)).length).sum

open Fresh.Interval in
private def checksWork (ds : Rec.Definitions) :=
  let graphs := Probe.trace ds.group [] ds.group.dots []
  (Fresh.Mono.resolve ds).trials == (graphs.map referenceTrials).sum

#guard checksWork localId
#guard checksWork probePair
#guard checksWork late
#guard checksWork missingNext
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Interval.Probe.lower_move
#print axioms Fresh.Interval.Probe.compile_move
#print axioms Fresh.Interval.Probe.Related.trans
#print axioms Fresh.Interval.Probe.Related.down
#print axioms Fresh.Interval.Probe.child_map
#print axioms Fresh.Interval.Probe.transport
#print axioms Fresh.Interval.Probe.head_map
#print axioms Fresh.Interval.Probe.undo
#print axioms Fresh.Interval.Probe.shift_outer
#print axioms Fresh.Interval.Probe.restore_shift
#print axioms Fresh.Interval.Probe.alias_exact
#print axioms Fresh.Interval.Probe.shared_eq
#print axioms Fresh.Interval.Probe.seed_eq
#print axioms Fresh.Interval.Probe.lower_exact
#print axioms Fresh.Interval.Probe.pick_eq
#print axioms Fresh.Interval.Probe.sees_eq
#print axioms Fresh.Interval.Probe.analyze_pick
#print axioms Fresh.Interval.Probe.lookup_eq
#print axioms Fresh.Interval.Probe.batch_eq
#print axioms Fresh.Interval.Probe.table_bound
#print axioms Fresh.Interval.Probe.report_eq
#print axioms Fresh.Interval.Probe.twice_budget
#print axioms Fresh.Interval.Probe.step_budget
#print axioms Fresh.Interval.Probe.progress
#print axioms Fresh.Interval.Probe.run_spec
#print axioms Fresh.Interval.Probe.infer_bound
#print axioms Fresh.Interval.Probe.history
#print axioms Fresh.Interval.Probe.history_subset
#print axioms Fresh.Interval.Probe.run_trace
#print axioms Fresh.Interval.Probe.trials_le
#print axioms Fresh.Interval.Probe.total_trials
#print axioms Fresh.Interval.Probe.infer_trials
#print axioms Fresh.Mono.resolve_eq
#print axioms Fresh.Mono.resolve_shared
#print axioms Fresh.Mono.resolve_work

namespace Fresh.Interval.Scc.Program.AmbientTests

def mutualCalls : Program := {
  variance := fun _ => .covariant
  names := [0,1,0]
  captured := [7]
  arg := fun _ => .atom .int
  bounds := fun i => [.le (.var 7) (.var i)]
  calls := [⟨0,1,.atom .int,.var 0⟩,⟨1,0,.atom .int,.var 1⟩] }

def sizes (p : Program) :=
  let a := p.schedule
  (p.representatives a,count (p.required a),count (p.repeated a))

#guard sizes mutualCalls = ([0],8,20)
#guard sizes {mutualCalls with calls := []} = ([0,1],4,8)
#guard sizes {mutualCalls with names := [], calls := []} = ([],0,0)

end Fresh.Interval.Scc.Program.AmbientTests

#print axioms Fresh.Interval.Scc.restrict_exact
#print axioms Fresh.Interval.Scc.hide_project
#print axioms Fresh.Interval.Scc.Program.Built.leader_eq
#print axioms Fresh.Interval.Scc.Program.Built.fetch_same
#print axioms Fresh.Interval.Scc.Program.Built.leader_fetch
#print axioms Fresh.Interval.Scc.Program.ambient_exact
#print axioms Fresh.Interval.Scc.Program.Built.required_exact
#print axioms Fresh.Interval.Scc.Program.count_compile
#print axioms Fresh.Interval.Scc.Program.Built.leader_iff
#print axioms Fresh.Interval.Scc.Program.Built.required_iff
#print axioms Fresh.Interval.Scc.Program.required_count
#print axioms Fresh.Interval.Scc.Program.Built.savings

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Fresh.Interval Independent

def mayMix (ds : Rec.Definitions) := do
  let x ← Scc.Online.infer ds.group
  let r : Route := [(17,⟨.int,.int⟩),(17,⟨.bool,.bool⟩)]
  let keys := r.map Prod.fst
  let t := Independent.prepare ds.group x keys
  return (permits t r,available x r,(queries (trimmed ds.group x) keys).length,
    Scc.Program.count (trimmed ds.group x).exports.required)

#guard mayMix localId = some (true,true,4,0)
#guard mayMix localDiverge = some (true,true,4,0)
#guard (mayMix {localId with captured := [7]}).map (fun (p,a,_,_) => (p,a)) = some (true,false)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Interval.Scc.saved_witness
#print axioms Fresh.Interval.Scc.Program.Built.isolated
#print axioms Fresh.Interval.Scc.Program.valid_all
#print axioms Fresh.Interval.Scc.Online.reuse_query
#print axioms Fresh.Interval.Scc.Online.reuse_solve_exact
#print axioms Fresh.Interval.Scc.Online.reuse_sound
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.trimmed_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.all_profiles
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.prepare_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.permits_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.permits_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Independent.profile_bound

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Local Rec Fresh.Interval

def laterBool : Definitions := {localDiverge with
  names := [17,18]
  param := fun
    | 18 => .plain (.atom .bool)
    | _ => .plain (.var 7)
  body := fun
    | 18 => .one (.ret .input)
    | _ => .one (.call 17 .input)}

def laterUse : Uses [] := .invoke 4 17 (.num 1)
  (.letVal 5 (.bind 4 (.var 4) (.var 4))
    (.letVal 4 (.num 2) (.invoke 6 18 (.var 5) (.result 6))))

def demandsConflict : Uses [] := .invoke 4 17 (.num 1)
  (.letVal 5 (.zero (.var 4)) (.invoke 6 18 (.var 4) (.result 6)))

def many : Nat → Uses []
  | 0 => .invoke 6 18 (.var 4) (.result 6)
  | n+1 => .invoke 4 17 (.num 1) (many n)

def workExample (b : Uses []) := do
  let x ← Scc.Online.infer laterBool.group
  let is := b.firstPath.map Prod.fst
  let w := measuredPair (Independent.prepare laterBool.group x is) (Local.initial empty) b
  return (w.result.map (fun a : Local.Answer => a.1.length),w.visits,w.signatures,(queries x is).length)

#guard (Fresh.Mono.fast laterBool empty laterUse).map (·.output) = some .bool
#guard (Fresh.Mono.fast laterBool empty demandsConflict).isNone
#guard (Fresh.Mono.fast localId empty localAlias).map (·.output) = some .bool
#guard (Fresh.Mono.fast {localId with captured := [7]} empty localPair).isNone
#guard workExample (many 64) = some (some 65,262,780,8)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Mask.any_test
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Mask.number_test
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Mask.both_test
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.none_holds
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.allow_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.put_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.clear_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.restore
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.split
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.clear_save
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.save_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.require_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.guard_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.Needs.empty_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.before_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.inputs_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.permits_cons
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.backward_exact
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.first_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.first_invoke
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.first_let
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.branch_fits
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.twoPass_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.twoPass_exists
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.same_targets
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.choose_first
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.fastChoice_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.preCost_eq
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.backCost_spec
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.forwardCost_spec
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.fast_bound
#print axioms Fresh.Mono.fast_eq
#print axioms Fresh.Mono.fast_program
#print axioms Fresh.Mono.fast_rejected
#print axioms Fresh.Mono.fast_witness
#print axioms Fresh.Mono.fast_safe
#print axioms Fresh.Mono.fast_execution
#print axioms Fresh.Mono.Compact.solve_eq
#print axioms Fresh.Mono.Compact.probe_eq
#print axioms Fresh.Mono.Compact.profiles_eq
#print axioms Fresh.Mono.Compact.search_eq
#print axioms Fresh.Mono.Compact.accept_eq
#print axioms Fresh.Mono.Compact.fallback
#print axioms Fresh.Mono.Compact.first_eq
#print axioms Fresh.Mono.Compact.select_eq
#print axioms Fresh.Mono.Compact.compile_eq

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests
open Local Rec Fresh.Interval

def sharedResult := {laterBool with captured := [17]}
def needsRetry : Uses [] :=
  .invoke 1 17 (.num 0) (.invoke 2 17 (.num 1) (.invoke 3 18 (.var 2) (.result 1)))

def retryExample := do
  let g := sharedResult.group
  let x ← Scc.Online.infer g
  let a ← fastChoice empty needsRetry g x
  let v ← validateFirst empty needsRetry g x
  return (a.2, (validateRoute x a).isSome,v.answer)

#guard retryExample = some (.int,false,
  [(17,⟨.int,.bool⟩),(17,⟨.int,.bool⟩),(18,⟨.bool,.bool⟩)],.bool)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Tests

#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.accepts_candidate
#print axioms Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Local.validateFirst_eq

#print axioms Fresh.Mono.exports_linked
#print axioms Fresh.Mono.relocate_table
#print axioms Fresh.Mono.dense_table
#print axioms Fresh.Mono.Native.operand_exact
#print axioms Fresh.Mono.Native.jump_exact
#print axioms Fresh.Mono.Native.attempt_exact
#print axioms Fresh.Mono.Native.run_exact
#print axioms Fresh.Mono.Native.invoke_exact
#print axioms Fresh.Mono.Native.client_exact
#print axioms Fresh.Mono.Native.source
#print axioms Fresh.Mono.Native.safe
#print axioms Fresh.Mono.Native.typed_eq
#print axioms Fresh.Mono.Native.witness
#print axioms Fresh.Mono.Native.complete
#print axioms Fresh.Mono.Native.generated
#print axioms Fresh.Mono.Native.linked
#print axioms Fresh.Mono.Native.entry
#print axioms Fresh.Mono.Native.sharing

namespace Fresh.Mono.Native
#guard jump (fun _ => some (.one (.ret .pred))) 1 0 (-9223372036854775808) = .retry
#guard run (fun _ => some (.one (.ret .pred))) 1 0 (-9223372036854775808) =
  .ok (-9223372036854775809)
#guard jump (fun _ => some (.one (.call 0 .pred))) 7 0 99 = .timeout
#guard jump (fun _ => some (.one (.chain 1 2 .pred))) 7 0 99 = .chain 1 2 6 98
end Fresh.Mono.Native

#print axioms Fresh.Mono.Native.Arm.Rule.argument_type
#print axioms Fresh.Mono.Native.Arm.Rule.test_type
#print axioms Fresh.Mono.Native.Arm.selection
#print axioms Fresh.Mono.Native.Arm.bounded
#print axioms Fresh.Mono.Native.Arm.plain
#print axioms Fresh.Mono.Native.Arm.reacts
#print axioms Fresh.Mono.Native.Arm.interaction
#print axioms Fresh.Mono.Native.Arm.complete
#print axioms Fresh.Mono.Native.Arm.compiled
#print axioms Fresh.Effect.Logic.append_assoc
#print axioms Fresh.Effect.Logic.msplit_exact
#print axioms Fresh.Effect.Logic.alternative_collect
#print axioms Fresh.Effect.Logic.all_concat
#print axioms Fresh.Effect.Logic.extend_restore
#print axioms Fresh.Effect.Logic.split_alternative
#print axioms Fresh.Effect.Logic.Found.next
#print axioms Fresh.Effect.Logic.Found.shift
#print axioms Fresh.Effect.Logic.exhausted
#print axioms Fresh.Effect.Logic.left
#print axioms Fresh.Effect.Logic.right
#print axioms Fresh.Effect.Logic.diagonal
#print axioms Fresh.Effect.Logic.execute_exact
#print axioms Fresh.Effect.Logic.run_more
#print axioms Fresh.Effect.Logic.turn_more
#print axioms Fresh.Effect.Logic.eventually
#print axioms Fresh.Effect.Logic.from_source

namespace Fresh.Effect.Logic
#guard interleave some (fun i => if i = 0 then some 99 else none) 1 = some 99
#guard interleave some (fun i => if i = 0 then some 99 else none) 7 = some 6
#guard interleave some (fun i => some (i + 100)) 7 = some 103
end Fresh.Effect.Logic

#print axioms Fresh.Effect.Branch.Machine.Compiles.resumeVar
namespace Fresh.Effect.Branch
#guard ((Term.resumeVar (n := 1) 0 0).infer
  ⟨[[.int ()]],[⟨booleans,[]⟩]⟩).isSome
#guard ((Term.resumeVar (n := 1) 0 0).infer
  ⟨[[.int (),.bit true]],[⟨booleans,[]⟩]⟩).isNone
#guard ((Term.resumeVar (n := 1) 0 0).infer ⟨[[.int ()]],[]⟩).isNone
end Fresh.Effect.Branch

#print axioms Fresh.Effect.Branch.Escape.frame_read
#print axioms Fresh.Effect.Branch.Escape.clauses_exact
#print axioms Fresh.Effect.Branch.Escape.infer_exact
#print axioms Fresh.Effect.Branch.Escape.Rule.captures
#print axioms Fresh.Effect.Branch.Escape.forwarded
#print axioms Fresh.Effect.Branch.Escape.Arms.selected
#print axioms Fresh.Effect.Branch.Escape.safe
#print axioms Fresh.Effect.Branch.Escape.complete
#print axioms Fresh.Effect.Branch.Escape.converted
#print axioms Fresh.Effect.Branch.Escape.captured
#print axioms Fresh.Effect.Branch.Escape.lookup
#print axioms Fresh.Effect.Branch.Escape.shows
#print axioms Fresh.Effect.Branch.Escape.replay
#print axioms Fresh.Effect.Branch.Escape.compiled
#print axioms Fresh.Effect.Branch.Escape.exact
#print axioms Fresh.Effect.Branch.Escape.principal
#print axioms Fresh.Effect.Branch.Escape.safety
#print axioms Fresh.Effect.Branch.Escape.enter_count
#print axioms Fresh.Effect.Branch.Escape.decreases
#print axioms Fresh.Effect.Branch.Escape.advance
#print axioms Fresh.Effect.Branch.Escape.stable
#print axioms Fresh.Effect.Branch.Escape.Runs.finite
#print axioms Fresh.Effect.Branch.Escape.drive_more
#print axioms Fresh.Effect.Branch.Escape.Runs.observe_exact
#print axioms Fresh.Effect.Branch.Escape.Continues.take
#print axioms Fresh.Effect.Branch.Escape.work
#print axioms Fresh.Effect.Branch.Escape.StackOK.push
#print axioms Fresh.Effect.Branch.Escape.make_step
#print axioms Fresh.Effect.Branch.Escape.make
#print axioms Fresh.Effect.Branch.Escape.execute
#print axioms Fresh.Effect.Branch.Escape.correct
#print axioms Fresh.Effect.Branch.Escape.pure
#print axioms Fresh.Effect.Branch.Escape.emitted
#print axioms Fresh.Effect.Branch.Escape.cost_exact
#print axioms Fresh.Effect.Branch.Escape.initial_cost

namespace Fresh.Effect.Branch.Escape
private def exampleKey : Mark 1 := raw ⟨1,0⟩
private def escapeExample : Source 1 :=
  ⟨.send exampleKey true,.glob,[⟨exampleKey,none,.resumeVar 0 0⟩],.var 1⟩
#guard (escapeExample.compile booleans).isNone
#guard match escapeExample.compile [.int ()] with
  | some (s,_) => s.now.isEmpty && s.later.row.contains exampleKey
  | none => false
#guard match (Expr.apply escapeExample (.eval (.lit (.int 8)))).compile with
  | some (_,m) => match observe 8 (enter [] m) with
    | some (.done (some (.int 8))) => true
    | _ => false
  | none => false
end Fresh.Effect.Branch.Escape

#print axioms Fresh.Effect.Branch.Nominal.Decl.valid_exact
#print axioms Fresh.Effect.Branch.Nominal.Decl.field_exact
#print axioms Fresh.Effect.Branch.Nominal.selected
#print axioms Fresh.Effect.Branch.Nominal.covers_exact
#print axioms Fresh.Effect.Branch.Nominal.Covers.lookup
#print axioms Fresh.Effect.Branch.Nominal.demand_exact
#print axioms Fresh.Effect.Branch.Nominal.gather_exact
#print axioms Fresh.Effect.Branch.Nominal.Gather.member
#print axioms Fresh.Effect.Branch.Nominal.Gather.called
#print axioms Fresh.Effect.Branch.Nominal.param_exact
#print axioms Fresh.Effect.Branch.Nominal.input_exact
#print axioms Fresh.Effect.Branch.Nominal.absent_exact
#print axioms Fresh.Effect.Branch.Nominal.check_exact
#print axioms Fresh.Effect.Branch.Nominal.arms_exact
#print axioms Fresh.Effect.Branch.Nominal.exact
#print axioms Fresh.Effect.Branch.Nominal.principal
#print axioms Fresh.Effect.Branch.Nominal.Post.mono
#print axioms Fresh.Effect.Branch.Nominal.map_ok
#print axioms Fresh.Effect.Branch.Nominal.Build.safe
#print axioms Fresh.Effect.Branch.Nominal.Info.includes
#print axioms Fresh.Effect.Branch.Nominal.Check.safe
#print axioms Fresh.Effect.Branch.Nominal.Arms.member
#print axioms Fresh.Effect.Branch.Nominal.safety
#print axioms Fresh.Effect.Branch.Nominal.pure

namespace Fresh.Effect.Branch.Nominal
private def opt : Decl := ⟨1,1,[none,some 0]⟩
private def nilKey : Key := ⟨1,0⟩
private def justKey : Key := ⟨1,1⟩
private def optCase : Source 1 :=
  ⟨opt,.data justKey (.lit (.int 42)),
    [⟨nilKey,.ignore (.lit (.int 0))⟩,⟨justKey,.read (.var 0)⟩]⟩
#guard optCase.infer.isSome
#guard {optCase with subject := .null nilKey}.infer.isSome
#guard {optCase with rows := optCase.rows.tail}.infer.isNone
#guard {optCase with subject := .null justKey}.infer.isNone
#guard {optCase with subject := .data ⟨2,1⟩ (.lit (.int 42))}.infer.isNone
#guard {optCase with decl := {opt with arity := 0}}.infer.isNone
private def chooseFn : Escape.Source 1 :=
  ⟨.send (raw ⟨1,0⟩) true,.glob,[⟨raw ⟨1,0⟩,none,.resumeVar 0 0⟩],.var 1⟩
private def useFn (second : Nat) : Source 1 :=
  ⟨⟨1,2,[some second,some 0]⟩,.fn justKey chooseFn,
   [⟨nilKey,.call (.lit (.bit true))⟩,⟨justKey,.call (.lit (.int 42))⟩]⟩
#guard (useFn 0).infer.isNone
#guard (useFn 1).infer.isSome
private def runEnum (x : Source 1) := do
  let (_,p) ← x.compile
  observe 24 (start p)
#guard match runEnum optCase with
  | some (.done (some (.int 42))) => true
  | _ => false
#guard match runEnum (useFn 1) with
  | some (.done (some (.int 42))) => true
  | _ => false
#guard match runEnum {optCase with subject := .branch (.lit (.bit false)) optCase.subject (.null nilKey)} with
  | some (.done (some (.int 0))) => true
  | _ => false
#guard match runEnum {optCase with subject := .data justKey (.send (raw ⟨2,0⟩) true)} with
  | some (.ask _ _ m r) => [0,8].all fun v =>
    match observe 24 (resume m r v) with
    | some (.done (some (.int i))) => i == v
    | _ => false
  | _ => false
end Fresh.Effect.Branch.Nominal

#print axioms Fresh.Effect.Branch.Nominal.complete
#print axioms Fresh.Effect.Branch.Nominal.initial
#print axioms Fresh.Effect.Branch.Nominal.evaluate
#print axioms Fresh.Effect.Branch.Nominal.tail
#print axioms Fresh.Effect.Branch.Nominal.produce
#print axioms Fresh.Effect.Branch.Nominal.null
#print axioms Fresh.Effect.Branch.Nominal.data
#print axioms Fresh.Effect.Branch.Nominal.fn
#print axioms Fresh.Effect.Branch.Nominal.execute
#print axioms Fresh.Effect.Branch.Nominal.correct
#print axioms Fresh.Effect.Branch.Nominal.initial_cost
#print axioms Fresh.Effect.Branch.Nominal.finish_lt
#print axioms Fresh.Effect.Branch.Nominal.decreases
#print axioms Fresh.Effect.Branch.Nominal.Runs.finite
#print axioms Fresh.Effect.Branch.Nominal.Runs.observe_exact
#print axioms Fresh.Effect.Branch.Nominal.compiled_pure

#print axioms Fresh.Effect.Branch.Open.Bound.member
#print axioms Fresh.Effect.Branch.Open.Eff.var_rigid
#print axioms Fresh.Effect.Branch.Open.Eff.check_exact
#print axioms Fresh.Effect.Branch.Open.field_exact
#print axioms Fresh.Effect.Branch.Ref.construction
#print axioms Fresh.Effect.Branch.Ref.projected
#print axioms Fresh.Effect.Branch.Ref.handled
#print axioms Fresh.Effect.Branch.Ref.read_valid
#print axioms Fresh.Effect.Branch.Ref.get_exact
#print axioms Fresh.Effect.Branch.Ref.get_iff
#print axioms Fresh.Effect.Branch.Ref.valid_without_read
#print axioms Fresh.Effect.Branch.Ref.wrap_valid
#print axioms Fresh.Effect.Branch.Ref.update_exact
#print axioms Fresh.Effect.Branch.Ref.Call.interval
#print axioms Fresh.Effect.Branch.Ref.Call.projection
#print axioms Fresh.Effect.Branch.Ref.bounds_exact
#print axioms Fresh.Effect.Branch.Ref.system_exact
#print axioms Fresh.Effect.Branch.Ref.principal
#print axioms Fresh.Effect.Branch.Ref.solve_exact
#print axioms Fresh.Effect.Branch.Ref.edge_count

namespace Fresh.Effect.Branch.Ref
private def varOp : Mark 1 := raw ⟨4,0⟩
private def askOp : Mark 1 := raw ⟨5,0⟩
#guard construct varOp [varOp]
#guard !(construct varOp [askOp])
#guard (Open.Eff.without [askOp] (.var 0)).check (n := 1) ⟨[],[0]⟩
#guard !(Open.Eff.without [askOp] (.var 1)).check (n := 1) ⟨[varOp],[0]⟩
private def cbFrame : Open.Frame 1 := {cont := [⟨.fixed [.int ()],.var 0⟩]}
private def callBody : Term 1 := .bind (.send varOp true) (.resume 0 7)
#guard (Open.plan callBody cbFrame).field (fun _ => []) [.int ()] ⟨[varOp],[0]⟩
#guard !(Open.plan callBody cbFrame).field (fun _ => []) [.int ()] ⟨[varOp],[]⟩
#guard !(Open.plan callBody cbFrame).field (fun _ => []) [.int ()] ⟨[],[0]⟩
private def replaceInt : Call 1 := ⟨.any,.atom .int,[]⟩
private def askInt : Call 1 := ⟨.atom .int,.atom .int,[askOp]⟩
#guard (Interval.Center.solve (fun _ => .covariant)
    (system [replaceInt,askInt] 0 (.atom .int) [])).isSome
#guard (Interval.Center.solve (fun _ => .covariant)
    (system [askInt,replaceInt] 0 (.atom .bool) [])).isNone
#guard (Interval.Center.solve (fun _ => .covariant)
    (system [(⟨.app "box" (.var 2),.app "box" (.atom .int),[askOp]⟩ : Call 1)]
      0 (.app "box" (.atom .int)) [.app "box" (.atom .int)])).isSome
end Fresh.Effect.Branch.Ref

#print axioms Fresh.Effect.Branch.Open.Transfer.project_exact
#print axioms Fresh.Effect.Branch.Open.Transfer.output_size
#print axioms Fresh.Effect.Branch.Open.Transfer.principal

namespace Fresh.Effect.Branch.Open
private def sourceOp : Mark 1 := raw ⟨11,0⟩
private def outerOp : Mark 1 := raw ⟨12,0⟩
private def innerOp : Mark 1 := raw ⟨13,0⟩
private def route (src dst : List Nat) : Transfer 1 :=
  ⟨⟨[innerOp],src⟩,⟨[outerOp],dst⟩⟩
#guard (route [1] [1]).project [sourceOp,innerOp] = some [outerOp,sourceOp]
#guard (route [1,2] [2,1]).project [sourceOp] = some [outerOp,sourceOp]
#guard (route [1,2] [1]).project [sourceOp] = some [outerOp]
#guard (route [] [1]).project [sourceOp] = none
#guard (route [] [1]).project [innerOp] = some [outerOp]
end Fresh.Effect.Branch.Open

#print axioms Fresh.Effect.Branch.FieldScalar.typing
#print axioms Fresh.Effect.Branch.FieldScalar.site
#print axioms Fresh.Effect.Branch.FieldScalar.principal
#print axioms Fresh.Effect.Branch.FieldScalar.edge_count
#print axioms Fresh.Effect.Branch.FieldScalar.inline
#print axioms Fresh.Effect.Branch.FieldScalar.update

namespace Fresh.Effect.Branch.FieldScalar
private def change (body : Body) : Site 1 :=
  ⟨body,⟨.var 7,.var 7⟩,⟨⟨[],[0]⟩,⟨[raw ⟨1,0⟩],[0]⟩⟩⟩
private def checks (xs : List Body) :=
  (Interval.Center.solve (fun _ => .covariant) ((xs.map change).flatMap Site.edges ++
    [.le (.var 7) (.atom .int)])).isSome
#guard checks [.arg,.int 42]
#guard !(checks [.bit true,.arg])
#guard effects [change .arg] = [raw ⟨1,0⟩]
#guard Body.eval (.int 5) .arg = .int 5
#guard Body.eval (.int 5) (.int 42) = .int 42
end Fresh.Effect.Branch.FieldScalar

#print axioms Fresh.Effect.Fold.forwarded
#print axioms Fresh.Effect.Fold.shallow
#print axioms Fresh.Effect.Fold.escape_exact
#print axioms Fresh.Effect.Fold.escape_read
#print axioms Fresh.Effect.Fold.read_no_fallthrough
#print axioms Fresh.Effect.Fold.read_exact
#print axioms Fresh.Effect.Fold.read_handled
#print axioms Fresh.Effect.Fold.read_then
#print axioms Fresh.Effect.Fold.write_then
#print axioms Fresh.Effect.Fold.pure_update
#print axioms Fresh.Effect.Fold.suspend_update
#print axioms Fresh.Effect.Fold.compile_cost
#print axioms Fresh.Effect.Fold.compile_exact
#print axioms Fresh.Effect.Fold.emitted
#print axioms Fresh.Effect.Fold.closed_iff
#print axioms Fresh.Effect.Fold.Local.lower_exact
#print axioms Fresh.Effect.Fold.Local.state
#print axioms Fresh.Effect.Fold.Local.total
#print axioms Fresh.Effect.Fold.Local.correct
#print axioms Fresh.Effect.Fold.Local.size
#print axioms Fresh.Effect.Fold.Local.steps
#print axioms Fresh.Effect.Fold.Local.principal
#print axioms Fresh.Effect.Fold.Local.accepts
#print axioms Fresh.Effect.Fold.Local.encode
#print axioms Fresh.Effect.Fold.Local.final_word
#print axioms Fresh.Effect.Fold.Local.final_kind
#print axioms Fresh.Effect.Fold.Local.linked
#print axioms Fresh.Effect.Fold.Local.execute
#print axioms Fresh.Effect.Fold.Local.complete
#print axioms Fresh.Effect.Fold.Local.generated

namespace Fresh.Effect.Fold.Tests
private def get : Mark 1 := raw ⟨0,0⟩
private def put : Mark 1 := raw ⟨0,1⟩
private def retOp : Mark 1 := raw ⟨2,0⟩
private def os : Local.Ops 1 := ⟨get,put,retOp,by decide,by decide⟩
private def ops : Script 1 := [⟨get,some 0⟩,⟨put,some 17⟩,⟨get,some 0⟩]
#guard emit (cell get put) ops = some (.one (.ret (.const 17)))
#guard (emit (fun _ => some (.resume .param)) ops).isNone
#guard (emit (cell get put) [⟨⟨get.key,fun _ => -1⟩,some 0⟩]).isNone
#guard emit (fun _ => some (.finish .arg)) ops = some (.one (.ret (.const 0)))
#guard Local.code os [.arg,.arg] = some (.one (.ret .input))
#guard Local.code os [.int 7,.bit true,.arg] = some (.one (.ret (.const 1)))
private def emitAs (bs : List Branch.FieldScalar.Body) (t : Interval.Named.Term) :=
  Local.generate os bs 7 .int t [] (fun _ => .covariant)
#guard emitAs [.int 42,.arg] (.atom .int) =
  some ⟨[(0,.one (.ret (.const 42)))],[.intInt 0]⟩
#guard (emitAs [.bit false,.arg] (.atom .int)).isNone
#guard emitAs [.bit true,.arg] .any =
  some ⟨[(0,.one (.ret (.const 1)))],[.intBool 0]⟩
end Fresh.Effect.Fold.Tests

#print axioms Fresh.Effect.Fatal.no_continuation
#print axioms Fresh.Effect.Fatal.no_handler
#print axioms Fresh.Effect.Fatal.no_wrap
#print axioms Fresh.Effect.Fatal.no_effect
#print axioms Fresh.Effect.Fatal.index_exact
#print axioms Fresh.Effect.Fatal.index_stop
#print axioms Fresh.Effect.Fatal.index_pure
#print axioms Fresh.Effect.Fatal.stored
#print axioms Fresh.Effect.Fatal.supplied
#print axioms Fresh.Effect.Fatal.ignored
#print axioms Fresh.Effect.Fatal.first
#print axioms Fresh.Effect.Fatal.same_fault
#print axioms Fresh.Effect.Fatal.safe_field_can_stop

namespace Fresh.Effect.Fatal.Tests
private def inspect (t : Run 1 Nat) : Nat :=
  match t with
  | .ret (.ok x) => x
  | .ret (.error _) => 99
  | .ask .. => 100
#guard inspect (index "bad" [10,20] 1) == 20
#guard inspect (index "bad" [10,20] (-1)) == 99
#guard inspect (index "bad" [10,20] 2) == 99
#guard inspect (index "bad" [] 0) == 99
#guard inspect (read (raw ⟨0,0⟩) "bad" (invoke [42,7])) == 42
#guard inspect (read (raw ⟨0,0⟩) "bad" (invoke [])) == 99
end Fresh.Effect.Fatal.Tests

#print axioms Fresh.Effect.Branch.CaseTable.Message.write_eq
#print axioms Fresh.Effect.Branch.CaseTable.Message.render_eq
#print axioms Fresh.Effect.Branch.CaseTable.Message.available
#print axioms Fresh.Effect.Branch.CaseTable.Message.bounds_eq
#print axioms Fresh.Effect.Branch.CaseTable.Message.index_eq
#print axioms Fresh.Effect.Branch.CaseTable.Message.index_stop
#print axioms Fresh.Effect.Branch.CaseTable.readable
#print axioms Fresh.Effect.Branch.CaseTable.index_formatted
#print axioms Fresh.Effect.Branch.CaseTable.size
#print axioms Fresh.Effect.Branch.CaseTable.lookup
#print axioms Fresh.Effect.Branch.CaseTable.full_exact
#print axioms Fresh.Effect.Branch.CaseTable.check_exact
#print axioms Fresh.Effect.Branch.CaseTable.compile_exact
#print axioms Fresh.Effect.Branch.CaseTable.ports
#print axioms Fresh.Effect.Branch.CaseTable.bounds
#print axioms Fresh.Effect.Branch.CaseTable.returns_exact
#print axioms Fresh.Effect.Branch.CaseTable.constraints
#print axioms Fresh.Effect.Branch.CaseTable.batch
#print axioms Fresh.Effect.Branch.CaseTable.principal
#print axioms Fresh.Effect.Branch.CaseTable.complete
#print axioms Fresh.Effect.Branch.CaseTable.fits
#print axioms Fresh.Effect.Branch.CaseTable.eliminate
#print axioms Fresh.Effect.Branch.CaseTable.emitted
#print axioms Fresh.Effect.Branch.CaseTable.action
#print axioms Fresh.Effect.Branch.CaseTable.dispatch_correct
#print axioms Fresh.Effect.Branch.CaseTable.realize
#print axioms Fresh.Effect.Branch.CaseTable.compact_size
#print axioms Fresh.Effect.Branch.CaseTable.compact_exact
#print axioms Fresh.Effect.Branch.CaseTable.checkCall_exact
#print axioms Fresh.Effect.Branch.CaseTable.generate_exact
#print axioms Fresh.Effect.Branch.CaseTable.generate_sound
#print axioms Fresh.Effect.Branch.CaseTable.index_agrees

namespace Fresh.Effect.Branch.CaseTable.Tests
private def choose : Definition :=
  ⟨⟨0,1,[none,some 0]⟩,1,[⟨⟨0,0⟩,.arg 0⟩,⟨⟨0,1⟩,.payload⟩]⟩
private def run (f c) := generate f c [] (fun _ => .covariant)
private def someInt : Call := ⟨⟨0,1⟩,some (.int 7),#[.int 9],.atom .int⟩
private def missing : Call := ⟨⟨0,0⟩,none,#[.bit false],.atom .bool⟩
#guard (run choose someInt).isSome
#guard (run choose missing).isSome
#guard (run choose {someInt with args := #[.bit true]}).isNone
#guard (run choose {missing with value := some (.int 7)}).isNone
#guard (run choose {missing with key := ⟨1,0⟩}).isNone
#guard (run {choose with rows := choose.rows.tail} someInt).isNone
#guard (run {choose with extra := 0} {someInt with args := #[]}).isNone
#guard (run {choose with rows := ⟨⟨0,0⟩,.payload⟩ :: choose.rows} someInt).isNone
#guard (solve choose [site someInt (some 0),site missing none] [] (fun _ => .covariant)).isSome
#guard match run (indexDef "missing") {missing with args := #[]} with
  | some (.error msg) => msg == "missing"
  | _ => false
end Fresh.Effect.Branch.CaseTable.Tests

#print axioms Fresh.Effect.Branch.CaseTable.Bundle.distinct
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.linked
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.invoke_eq
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.sizes
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.pack_at
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.bound
#print axioms Fresh.Effect.Branch.CaseTable.Bundle.run_at
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.required_size
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.required_exact
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.shape
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.emit_correct
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.filled
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.present
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.rows_exact
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.items_at
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.compare_exact
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.comparisons
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.accept_exact
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.generate_eq
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.complete
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.bounds
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.run
#print axioms Fresh.Effect.Branch.CaseTable.Dynamic.rejected

namespace Fresh.Effect.Branch.CaseTable.Dynamic.Tests
private def exampleDef : Definition :=
  ⟨⟨3,1,[some 0,none,none]⟩,1,
   [⟨⟨3,1⟩,.abort "missing"⟩,⟨⟨3,2⟩,.arg 0⟩,⟨⟨3,0⟩,.payload⟩]⟩
private def sig : Profile := ⟨#[.int],#[.bool],.any⟩
private def make (s : Profile) := Dynamic.generate exampleDef s [] (fun _ => .covariant)
private def input : Call := ⟨⟨3,0⟩,some (.int 8),#[.bit true],.any⟩
private def go (c : Call) (native : Bool) := (make sig).bind fun m => m.link.run native c
#guard ((make sig).map (·.body.code.code.length)) == some 2
#guard (make {sig with target := .atom .int}).isNone
#guard (make {sig with target := .atom .bool}).isNone
#guard (make {sig with args := #[]}).isNone
#guard match go input false with
  | some (.ok (.ok (.num 8))) => true
  | _ => false
#guard match go {input with key := ⟨3,2⟩,value := none} true with
  | some (.ok (.ok (.bit true))) => true
  | _ => false
#guard match go {input with key := ⟨3,1⟩,value := none} true with
  | some (.error msg) => msg == "missing"
  | _ => false
#guard (go {input with key := ⟨4,0⟩} false).isNone
#guard (go {input with key := ⟨3,3⟩,value := none} true).isNone
#guard (go {input with value := some (.bit false)} false).isNone
#guard (go {input with args := #[.int 7]} true).isNone
#guard (go {input with key := ⟨3,1⟩} true).isNone

private def formatted (parts : List MessagePart) (tag : Nat) : Definition :=
  {exampleDef with rows := ⟨⟨3,tag⟩,.abort ⟨parts⟩⟩ :: exampleDef.rows}

private def report (native : Bool) (i : Nat) (b : Bool) :=
  let f := formatted [.arg 0,.text " / ",.payload,.text " / ",.arg 0] 0
  (Dynamic.generate f sig [] (fun _ => .covariant)).bind fun m =>
    m.link.run native {input with value := some (.int i),args := #[.bit b]}

#guard (compile (formatted [.payload] 1)).isNone
#guard (compile (formatted [.arg 1] 0)).isNone
#guard (compile {exampleDef with
  rows := exampleDef.rows ++ [⟨⟨3,1⟩,.abort ⟨[.payload]⟩⟩]}).isNone
#guard match report true 17 false with
  | some (.error msg) => msg == "false / 17 / false"
  | _ => false
#guard match report false 99 true with
  | some (.error msg) => msg == "true / 99 / true"
  | _ => false
#guard Message.bounds.render (Message.fields (-4) 2) == some "index -4 out of bounds for length 2"
end Fresh.Effect.Branch.CaseTable.Dynamic.Tests

#print axioms Fresh.Effect.Branch.CaseTable.Instances.exact
#print axioms Fresh.Effect.Branch.CaseTable.Instances.sound
#print axioms Fresh.Effect.Branch.CaseTable.Instances.scalar_exact
#print axioms Fresh.Effect.Branch.CaseTable.Instances.available
#print axioms Fresh.Effect.Branch.CaseTable.Instances.read_exact
#print axioms Fresh.Effect.Branch.CaseTable.Instances.profile_exact
#print axioms Fresh.Effect.Branch.CaseTable.Instances.concrete
#print axioms Fresh.Effect.Branch.CaseTable.Instances.emitted
#print axioms Fresh.Effect.Branch.CaseTable.Instances.run
#print axioms Fresh.Effect.Branch.CaseTable.Instances.sharing

namespace Fresh.Effect.Branch.CaseTable.Instances.Tests
private def first : Site := ⟨fun _ => .var 1, fun _ => .var 2, .atom .int⟩
private def second : Site := ⟨fun _ => .var 3, fun _ => .var 4, .atom .bool⟩
private def f : Definition :=
  ⟨⟨0,1,[none,some 0]⟩,1,[⟨⟨0,0⟩,.arg 0⟩,⟨⟨0,1⟩,.payload⟩]⟩
private def solveUses sites := Instances.infer f sites [] (fun _ => .covariant)
private def inspect (s : Site) :=
  (solveUses [first,second]).bind (fun ρ => (profile ρ f s).map fun b => (b.params,b.args))
#guard inspect first == some (#[.int],#[.int])
#guard inspect second == some (#[.bool],#[.bool])
#guard (solveUses [first,{second with params := first.params}]).isNone
#guard (solveUses [{first with target := .any}]).isSome
#guard (profile (fun _ => .any) f first).isNone
end Fresh.Effect.Branch.CaseTable.Instances.Tests

#print axioms Fresh.Mono.Calls.step
#print axioms Fresh.Mono.Calls.saved
#print axioms Fresh.Mono.Calls.overwrite
#print axioms Fresh.Mono.Calls.tail_exact
#print axioms Fresh.Mono.Calls.put_exact
#print axioms Fresh.Mono.Calls.exact
#print axioms Fresh.Mono.Calls.principal
#print axioms Fresh.Mono.Calls.generated
#print axioms Fresh.Mono.Calls.complete
#print axioms Fresh.Mono.Calls.tail_run
#print axioms Fresh.Mono.Calls.put_run
#print axioms Fresh.Mono.Calls.lower_run
#print axioms Fresh.Mono.Calls.execute
#print axioms Fresh.Mono.Calls.tail_size
#print axioms Fresh.Mono.Calls.put_size
#print axioms Fresh.Mono.Calls.size
#print axioms Fresh.Mono.Calls.cost
#print axioms Fresh.Mono.Calls.selected
#print axioms Fresh.Mono.Calls.recover
#print axioms Fresh.Mono.Calls.valid
#print axioms Fresh.Mono.Calls.complete_file
#print axioms Fresh.Mono.Calls.load_emitted
#print axioms Fresh.Interval.UnionFlow.mem_next
#print axioms Fresh.Interval.UnionFlow.spend
#print axioms Fresh.Interval.UnionFlow.work
#print axioms Fresh.Interval.UnionFlow.linear
#print axioms Fresh.Interval.UnionFlow.least
#print axioms Fresh.Interval.UnionFlow.finish
#print axioms Fresh.Interval.UnionFlow.path
#print axioms Fresh.Interval.UnionFlow.join_never
#print axioms Fresh.Interval.UnionFlow.Models.push
#print axioms Fresh.Interval.UnionFlow.reversed
#print axioms Fresh.Interval.UnionFlow.low_eq
#print axioms Fresh.Interval.UnionFlow.high_eq
#print axioms Fresh.Interval.UnionFlow.least_value
#print axioms Fresh.Interval.UnionFlow.model
#print axioms Fresh.Interval.UnionFlow.accepted
#print axioms Fresh.Interval.UnionFlow.copy_eq
#print axioms Fresh.Interval.UnionFlow.principal
#print axioms Fresh.Interval.UnionFlow.read_gather
#print axioms Fresh.Interval.UnionFlow.check_exact
#print axioms Fresh.Interval.UnionFlow.scheme_exact
#print axioms Fresh.Interval.UnionFlow.rows_bound
#print axioms Fresh.Interval.UnionFlow.cost
#print axioms Fresh.Interval.UnionFlow.all
#print axioms Fresh.Interval.UnionFlow.models
#print axioms Fresh.Interval.UnionFlow.seed_eq
#print axioms Fresh.Interval.UnionFlow.edge_eq
#print axioms Fresh.Interval.UnionFlow.limit_eq
#print axioms Fresh.Interval.UnionFlow.need_eq
#print axioms Fresh.Interval.UnionFlow.bottom_eq
#print axioms Fresh.Interval.UnionFlow.impossible
#print axioms Fresh.Interval.UnionFlow.request_eq
#print axioms Fresh.Interval.UnionFlow.join_eq
#print axioms Fresh.Interval.UnionFlow.generate_exact
#print axioms Fresh.Interval.UnionFlow.resolve_exact
#print axioms Fresh.Interval.UnionFlow.collect_exact
#print axioms Fresh.Interval.UnionFlow.group_exact
#print axioms Fresh.Interval.UnionFlow.group_valid
#print axioms Fresh.Interval.UnionFlow.projected
#print axioms Fresh.Interval.UnionFlow.infer_exact
#print axioms Fresh.Interval.UnionFlow.interface_exact
#print axioms Fresh.Interval.UnionFlow.entry_exact
#print axioms Fresh.Interval.UnionFlow.result
#print axioms Fresh.Interval.UnionFlow.complete
#print axioms Fresh.Interval.UnionFlow.next_safe
#print axioms Fresh.Interval.UnionFlow.widen
#print axioms Fresh.Interval.UnionFlow.binary_safe
#print axioms Fresh.Interval.UnionFlow.eval_safe
#print axioms Fresh.Interval.UnionFlow.preserves
#print axioms Fresh.Interval.UnionFlow.implements
#print axioms Fresh.Interval.UnionFlow.safe
#print axioms Fresh.Interval.UnionFlow.never_returns
#print axioms Fresh.Interval.UnionFlow.never_join
#print axioms Fresh.Interval.UnionFlow.never_str
#print axioms Fresh.Interval.UnionFlow.str_never
#print axioms Fresh.Interval.UnionFlow.never_never
#print axioms Fresh.Interval.UnionFlow.bind_assoc
#print axioms Fresh.Interval.UnionFlow.bind_ok
#print axioms Fresh.Interval.UnionFlow.stop_no_return
#print axioms Fresh.Interval.UnionFlow.emitted
#print axioms Fresh.Interval.UnionFlow.execute
#print axioms Fresh.Interval.UnionFlow.compiled
#print axioms Fresh.Interval.UnionFlow.correct

namespace Fresh.Interval.UnionFlow.Tests

def sample (yes no : Expr) : Defs :=
  fun _ => ⟨0,.branch 1 (.read 0) yes no⟩

def failAt (i : Nat) := Expr.abort i (.lit (i+1) (.text "missing"))
def hello := Expr.lit 6 (.text "ok")

def resultTypes (d : Defs) := (output d [[0]] 0 .bool).map (fun t => atoms.filter t)

#guard resultTypes (sample (failAt 2) hello) == some [.str]
#guard resultTypes (sample hello (failAt 2)) == some [.str]
#guard resultTypes (sample (failAt 2) (failAt 4)) == some []
#guard resultTypes (sample (.lit 5 (.num 1)) hello) == some [.int,.str]
#guard resultTypes (sample hello (.abort 2 (.lit 3 (.num 4)))) == none
#guard drive (lower (sample (failAt 2) hello)) 1 0 (.bit true) == .abort "missing"
#guard drive (lower (sample (failAt 2) hello)) 1 0 (.bit false) == .ok (.text "ok")

end Fresh.Interval.UnionFlow.Tests

#print axioms Fresh.Interval.UnionFlow.uses
#print axioms Fresh.Interval.UnionFlow.cached
#print axioms Fresh.Interval.UnionFlow.arrange_eq
#print axioms Fresh.Interval.UnionFlow.Module.closed
#print axioms Fresh.Interval.UnionFlow.Module.groups_eq
#print axioms Fresh.Interval.UnionFlow.Module.once
#print axioms Fresh.Interval.UnionFlow.Module.group_uses
#print axioms Fresh.Interval.UnionFlow.append_groups
#print axioms Fresh.Interval.UnionFlow.Module.local_law
#print axioms Fresh.Interval.UnionFlow.Module.fresh
#print axioms Fresh.Interval.UnionFlow.Module.installed
#print axioms Fresh.Interval.UnionFlow.Module.solution
#print axioms Fresh.Interval.UnionFlow.Module.unique
#print axioms Fresh.Interval.UnionFlow.Module.supports_iff
#print axioms Fresh.Interval.UnionFlow.weight_limit
#print axioms Fresh.Interval.UnionFlow.weight_seed
#print axioms Fresh.Interval.UnionFlow.weight_edge
#print axioms Fresh.Interval.UnionFlow.weight_invalid
#print axioms Fresh.Interval.UnionFlow.weight_call
#print axioms Fresh.Interval.UnionFlow.weight_expr
#print axioms Fresh.Interval.UnionFlow.weight_group
#print axioms Fresh.Interval.UnionFlow.per_group
#print axioms Fresh.Interval.UnionFlow.measured
#print axioms Fresh.Interval.UnionFlow.Module.projection
#print axioms Fresh.Interval.UnionFlow.Module.bounded
#print axioms Fresh.Interval.UnionFlow.Module.exact_result
#print axioms Fresh.Interval.UnionFlow.Module.verified
#print axioms Fresh.Interval.UnionFlow.Module.edges_mono
#print axioms Fresh.Interval.UnionFlow.Module.members_mono
#print axioms Fresh.Interval.UnionFlow.Module.group_congr
#print axioms Fresh.Interval.UnionFlow.Module.supports_congr
#print axioms Fresh.Interval.UnionFlow.Module.code_eq
#print axioms Fresh.Interval.UnionFlow.Module.reorder
#print axioms Fresh.Interval.UnionFlow.Module.trace
#print axioms Fresh.Interval.UnionFlow.Module.never_handled

namespace Fresh.Interval.UnionFlow.ScheduleTests

def defs : Defs
  | 0 => ⟨0,.call 1 3 (.call 2 1 (.lit 3 (.bit false)))⟩
  | 1 => ⟨4,.branch 5 (.read 4) (.lit 6 (.text "ok")) (.call 7 2 (.lit 8 (.bit true)))⟩
  | 2 => ⟨9,.branch 10 (.read 9) (.abort 11 (.lit 12 (.text "failed"))) (.call 13 1 (.read 9))⟩
  | 3 => ⟨14,.read 14⟩
  | _ => ⟨15,.abort 16 (.lit 17 (.num 1))⟩

def demo : Module := ⟨[0,1,2,3],defs⟩
def report := demo.build 0 .bool

#guard demo.groups.length == 3
#guard demo.groups.contains [1,2]
#guard report.program.map (fun p => atoms.filter p.returns) == some [.str]
#guard report.program.map (fun p => drive p.code 3 0 (.bit false)) == some (.abort "failed")
#guard 0 < report.pops && report.pops ≤ budget defs demo.groups
#guard ((Module.mk [2,0,3,1,2] defs).build 0 .bool).program.map
  (fun p => atoms.filter p.returns) == some [.str]
#guard ((Module.mk [0,1,3] defs).build 0 .bool).program.isNone
#guard ((Module.mk [0,1,2,3,4] defs).build 0 .bool).program.isNone
#guard (demo.build 2 .int).program.isNone
#guard (demo.build 99 .bool).program.isNone

end Fresh.Interval.UnionFlow.ScheduleTests

#print axioms Fresh.Interval.Scc.Program.distinct
#print axioms Fresh.Interval.UnionFlow.Specialize.key_eq
#print axioms Fresh.Interval.UnionFlow.Specialize.direct
#print axioms Fresh.Interval.UnionFlow.Specialize.dispatch
#print axioms Fresh.Interval.UnionFlow.Specialize.selected
#print axioms Fresh.Interval.UnionFlow.Specialize.static
#print axioms Fresh.Interval.UnionFlow.Specialize.size
#print axioms Fresh.Interval.UnionFlow.Specialize.Match.step
#print axioms Fresh.Interval.UnionFlow.Specialize.Match.sub
#print axioms Fresh.Interval.UnionFlow.Specialize.Fits.write
#print axioms Fresh.Interval.UnionFlow.Specialize.call
#print axioms Fresh.Interval.UnionFlow.Specialize.simulation
#print axioms Fresh.Interval.UnionFlow.Specialize.request_mem
#print axioms Fresh.Interval.UnionFlow.Specialize.fetch
#print axioms Fresh.Interval.UnionFlow.Specialize.lookup_entry
#print axioms Fresh.Interval.UnionFlow.Specialize.import_ok
#print axioms Fresh.Interval.UnionFlow.Specialize.assigned
#print axioms Fresh.Interval.UnionFlow.Specialize.declared
#print axioms Fresh.Interval.UnionFlow.Specialize.local_instance
#print axioms Fresh.Interval.UnionFlow.Specialize.routes
#print axioms Fresh.Interval.UnionFlow.Specialize.access
#print axioms Fresh.Interval.UnionFlow.Specialize.compiled
#print axioms Fresh.Interval.UnionFlow.Specialize.projection
#print axioms Fresh.Interval.UnionFlow.Specialize.exact_result
#print axioms Fresh.Interval.UnionFlow.Specialize.complete
#print axioms Fresh.Interval.UnionFlow.Specialize.principal
#print axioms Fresh.Interval.UnionFlow.Specialize.reorder
#print axioms Fresh.Interval.UnionFlow.Specialize.emitted_size
#print axioms Fresh.Interval.UnionFlow.Specialize.request_unique
#print axioms Fresh.Interval.UnionFlow.Specialize.generated_unique
#print axioms Fresh.Interval.UnionFlow.Specialize.generated_size
#print axioms Fresh.Interval.UnionFlow.Specialize.requested_size
#print axioms Fresh.Interval.UnionFlow.Specialize.finite
#print axioms Fresh.Interval.UnionFlow.Specialize.propagation
#print axioms Fresh.Interval.UnionFlow.Specialize.verified
#print axioms Fresh.Interval.UnionFlow.Specialize.measured_verified
#print axioms Fresh.Interval.UnionFlow.Specialize.never_handled

namespace Fresh.Interval.UnionFlow.ScheduleTests

def multi : Module := ⟨[1,0,2,1],fun
  | 0 => ⟨0,.call 1 1 (.branch 2 (.read 0) (.lit 3 (.num 5)) (.lit 4 (.text "str")))⟩
  | 1 => ⟨5,.read 5⟩
  | _ => ⟨6,.abort 7 (.read 6)⟩⟩

def entryAt (m : Module) i a n v :=
  (Specialize.compile m).map fun file =>
    Specialize.drive (Specialize.load file) n (Specialize.key i a) v

#guard (Specialize.compile multi).map List.length == some 7
#guard (Specialize.query multi 0 .bool).map (·.returns) == some [.int,.str]
#guard (Specialize.query multi 1 .int).map (·.returns) == some [.int]
#guard (Specialize.query multi 1 .str).map (·.returns) == some [.str]
#guard (Specialize.query multi 2 .str).map (·.returns) == some []
#guard (Specialize.query multi 2 .bool).isNone
#guard (Specialize.query multi 99 .str).isNone
#guard entryAt multi 0 .bool 2 (.bit true) == some (.ok (.num 5))
#guard entryAt multi 0 .bool 2 (.bit false) == some (.ok (.text "str"))
#guard entryAt multi 2 .str 1 (.text "fatal") == some (.abort "fatal")
#guard entryAt demo 0 .bool 3 (.bit true) == some (.abort "failed")
#guard entryAt demo 0 .bool 2 (.bit true) == some .timeout
#guard (Specialize.compile ⟨[0,1,2,3,4],defs⟩).isNone
#guard (Specialize.compile ⟨[0,1,3],defs⟩).isNone

#guard (Specialize.emitPacked multi).map (fun p => p.bodies.length) == some 3
#guard (Specialize.Flat.read [.ret,.ret]).isNone
#guard (Specialize.Flat.read [.ret,.save 0]).isNone
#guard (Specialize.unpack ⟨[(0,[.stop,.action (some ⟨0,[.seq],80⟩)])],[]⟩).isNone
#guard (Action.Tape.read (n := 0) [.read 0,.cases true]).isNone
#guard (Action.Tape.read (n := 0) [.read 0,.arm none .bind true false]).isNone
#guard (Specialize.emitPacked multi).map (fun p => p.entries.length) == some 7
#guard (Specialize.emitPacked multi).map (fun p => p.entries.map (·.calls)) ==
  some [[],[],[],[],[],[Specialize.switch 1],[]]
#guard ((Specialize.emitPacked demo).bind Specialize.unpack).map
  (fun file => Specialize.drive (Specialize.load file) 3 (Specialize.key 0 .bool) (.bit false)) ==
  some (.abort "failed")

#print axioms Fresh.Interval.UnionFlow.Specialize.frozen
#print axioms Fresh.Interval.UnionFlow.Specialize.refill_operands
#print axioms Fresh.Interval.UnionFlow.Specialize.operands_bound
#print axioms Fresh.Interval.UnionFlow.Specialize.shared
#print axioms Fresh.Interval.UnionFlow.Action.Tape.pop_push
#print axioms Fresh.Interval.UnionFlow.Action.Tape.test_push
#print axioms Fresh.Interval.UnionFlow.Action.Tape.scan_write
#print axioms Fresh.Interval.UnionFlow.Action.Tape.roundtrip
#print axioms Fresh.Interval.UnionFlow.Action.Tape.count
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.thaw_freeze
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.scan_write
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.roundtrip
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.action_width
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.count_cons
#print axioms Fresh.Interval.UnionFlow.Specialize.Flat.count_write
#print axioms Fresh.Interval.UnionFlow.Specialize.read_store
#print axioms Fresh.Interval.UnionFlow.Specialize.indexed
#print axioms Fresh.Interval.UnionFlow.Specialize.recovers
#print axioms Fresh.Interval.UnionFlow.Specialize.restored
#print axioms Fresh.Interval.UnionFlow.Specialize.unpack_emit
#print axioms Fresh.Interval.UnionFlow.Specialize.packed_verified

#print axioms Fresh.Interval.UnionFlow.Module.solution_congr
#print axioms Fresh.Interval.UnionFlow.Specialize.apply_exact
#print axioms Fresh.Interval.UnionFlow.Specialize.apply_congr
#print axioms Fresh.Interval.UnionFlow.Specialize.plan_congr
#print axioms Fresh.Interval.UnionFlow.Specialize.query_source
#print axioms Fresh.Interval.UnionFlow.Specialize.reorder_entry
#print axioms Fresh.Interval.UnionFlow.Specialize.generated_bound
#print axioms Fresh.Interval.UnionFlow.Specialize.request_weights
#print axioms Fresh.Interval.UnionFlow.Specialize.weight_sum
#print axioms Fresh.Interval.UnionFlow.Specialize.skeleton_size
#print axioms Fresh.Interval.UnionFlow.Specialize.plan_calls
#print axioms Fresh.Interval.UnionFlow.Specialize.call_sites
#print axioms Fresh.Interval.UnionFlow.Specialize.body_size
#print axioms Fresh.Interval.UnionFlow.Specialize.operand_size
#print axioms Fresh.Interval.UnionFlow.Specialize.module_exact
#print axioms Fresh.Interval.UnionFlow.Specialize.produced
#print axioms Fresh.Interval.UnionFlow.Specialize.image_eq
#print axioms Fresh.Interval.UnionFlow.Specialize.end_to_end

/- A function that needs a boolean and an integer in the same slot
   accepts only bottom. It still has a body in the packed module. -/
def noInput : Module := ⟨[0],fun _ => ⟨0,.branch 1 (.read 0)
  (.binary 2 .add (.read 0) (.lit 3 (.num 1))) (.lit 4 (.num 3))⟩⟩

#guard (Specialize.produce noInput).packed.map
  (fun p => (p.bodies.length,p.entries.length)) == some (1,0)
#guard (Specialize.produce noInput).image.map List.length == some 0
#guard (Specialize.produce ⟨[4],defs⟩).packed.isNone
#guard (Specialize.produce ⟨[0,1,3],defs⟩).packed.isNone
#guard (Specialize.produce multi).packed.map (fun p => p.operands) == some 1
#guard (Specialize.produce demo).pops == report.pops
#guard ((Specialize.produce demo).entry 0 .bool).map (fun e => Specialize.operands e.code []) ==
  some [Specialize.key 1 .bool,Specialize.key 3 .str]
#guard ((Specialize.produce ⟨[2,0,3,1,2],defs⟩).entry 0 .bool).map
  (fun e => Specialize.operands e.code []) == some [Specialize.key 1 .bool,Specialize.key 3 .str]

end Fresh.Interval.UnionFlow.ScheduleTests

#print axioms Fresh.Effect.Branch.Method.Scope.select_exact
#print axioms Fresh.Effect.Branch.Method.Step.exact
#print axioms Fresh.Effect.Branch.Method.Source.exact
#print axioms Fresh.Effect.Branch.Method.Source.expansion
#print axioms Fresh.Effect.Branch.Method.Source.explicit_call
#print axioms Fresh.Interval.UnionFlow.Payload.execution
#print axioms Fresh.Interval.UnionFlow.Action.boundary_exact
#print axioms Fresh.Interval.UnionFlow.Action.lowered_exact
#print axioms Fresh.Interval.UnionFlow.Action.exact
#print axioms Fresh.Interval.UnionFlow.Action.converted
#print axioms Fresh.Interval.UnionFlow.Action.safe
#print axioms Fresh.Interval.UnionFlow.Action.reaches
#print axioms Fresh.Interval.UnionFlow.Action.emitted_nodes
#print axioms Fresh.Interval.UnionFlow.Action.emitted_size
#print axioms Fresh.Interval.UnionFlow.addAction_eq

namespace Fresh.Interval.UnionFlow.ActionTests
open Fresh.Effect
open Fresh.Effect.Branch.Method

def choose : Key := ⟨0,0⟩
def resumeTrue : Body 1 :=
  ⟨.only [0],.cons choose (some true) (.resume 0 7) none .nil,.nil⟩
def finish : Body 1 :=
  ⟨.only [0],.cons choose none (.lit (.int 8)) none .nil,.nil⟩

def registry (name : Nat) : Scope 1 :=
  ⟨name,fun _ _ => [],⟨[],fun _ _ => none⟩,fun p m => some (2*p+m),
    fun d => if d = 0 then some resumeTrue else some finish⟩

def start (b : Bool) : Source 1 := .action (.send (raw choose) b)
def first (b : Bool) := (start b).apply (.dot (registry 0))
def full (b : Bool) := (first b).apply (.dot (registry 1))
def result (x : Source 1) := (Action.prepare 80 x).infer.map fun u => atoms.filter u

#guard result (first true) == none
#guard result (full true) == some [.int]
#guard result ((full true).apply (.dot (registry 0))) == none
#guard (Action.prepare 80 (full true)).eval == .ok (.num 7)
#guard (Action.prepare 80 (full false)).eval == .ok (.num 8)
#guard (Action.prepare 1 (full false)).eval == .timeout
#guard result ((start true).apply (.explicit {finish with permission := .hidden})) == none
#guard result ((start true).apply (.explicit {finish with operations := .cons choose none (.lit (.bit false)) none .nil})) == some [.int,.bool]

def visible (o : Mark 1) : Branch.Term 1 :=
  .bind (.send (raw choose) true) (.send o false)

def selected (o : Mark 1) :=
  ((Source.action (visible o)).apply (.dot (registry 1))).lower.map fun p => p.summary.row.length

#guard selected (raw ⟨1,0⟩) == none
#guard selected (raw ⟨0,1⟩) == some 1
#guard selected ⟨⟨1,0⟩,fun _ => 1⟩ == some 1
#guard (registry 1).resolve ⟨[.int ()],[⟨choose,fun _ => 1⟩]⟩ == .missing
#guard ({registry 1 with direct := fun _ _ => [.member 4 8]} : Scope 1).resolve
  ⟨[.int ()],[raw choose]⟩ == .unique (.direct (.member 4 8))
#guard ({registry 1 with roles := ⟨[9],fun _ _ => some 7⟩} : Scope 1).resolve
  ⟨[.int ()],[raw choose]⟩ == .unique (.role 9 7)

def demo (b : Bool) (steps : Nat) : Module := ⟨[0,1],fun
  | 0 => ⟨0,.call 1 1 (.action 2 (Action.prepare steps (full b)))⟩
  | _ => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 7)))
      (.lit 7 (.text "ok")) (.call 8 1 (.binary 9 .sub (.read 3) (.lit 10 (.num 1))))⟩⟩

def runAt (b steps depth) :=
  (Specialize.produce (demo b steps)).image.map fun file =>
    Specialize.drive (Specialize.load file) depth (Specialize.key 0 .bool) (.bit false)

#guard runAt true 80 2 == some (.ok (.text "ok"))
#guard runAt false 80 2 == some .timeout
#guard runAt false 80 3 == some (.ok (.text "ok"))
#guard runAt true 1 3 == some .timeout

end Fresh.Interval.UnionFlow.ActionTests

#print axioms Fresh.Interval.UnionFlow.Tail.Tree.slot_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Tree.targets_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Tree.check_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Tree.evaluation
#print axioms Fresh.Interval.UnionFlow.Tail.Part.slot_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Part.targets_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Part.check_iff
#print axioms Fresh.Interval.UnionFlow.Tail.gather_exact
#print axioms Fresh.Interval.UnionFlow.Tail.Gathers.requests
#print axioms Fresh.Interval.UnionFlow.Tail.choose_exact
#print axioms Fresh.Interval.UnionFlow.Tail.select_exact
#print axioms Fresh.Interval.UnionFlow.Tail.expansion
#print axioms Fresh.Interval.UnionFlow.Tail.wrap_size
#print axioms Fresh.Interval.UnionFlow.Tail.interpret_wrap
#print axioms Fresh.Interval.UnionFlow.Tail.Gathers.safe
#print axioms Fresh.Interval.UnionFlow.Tail.apply_safe
#print axioms Fresh.Interval.UnionFlow.Tail.Selects.closed
#print axioms Fresh.Interval.UnionFlow.Tail.realizes
#print axioms Fresh.Interval.UnionFlow.Tail.Package.methods
#print axioms Fresh.Interval.UnionFlow.Tail.eval_congr
#print axioms Fresh.Interval.UnionFlow.Tail.Package.graph_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.visited
#print axioms Fresh.Interval.UnionFlow.Tail.Package.pops
#print axioms Fresh.Interval.UnionFlow.Tail.Package.total_pops
#print axioms Fresh.Interval.UnionFlow.Tail.Package.exit_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.coherent_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.same_root
#print axioms Fresh.Interval.UnionFlow.Tail.Package.requests
#print axioms Fresh.Interval.UnionFlow.Tail.Package.contexts_exact
#print axioms Fresh.Interval.UnionFlow.Tail.Package.chosen
#print axioms Fresh.Interval.UnionFlow.Tail.Package.scopeCheck_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.closed_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.deps_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.resolved
#print axioms Fresh.Interval.UnionFlow.Tail.Package.group_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.solution_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.supports_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.simulation
#print axioms Fresh.Interval.UnionFlow.Tail.Package.selected
#print axioms Fresh.Interval.UnionFlow.Tail.Package.success
#print axioms Fresh.Interval.UnionFlow.Tail.Package.available
#print axioms Fresh.Interval.UnionFlow.Tail.Package.end_to_end

namespace Fresh.Interval.UnionFlow.TailTests
open Fresh.Effect (raw)
open ActionTests (registry)

-- Two mutually recursive producers share the same caller. Producer 3
-- forwards its own computed Boolean as the payload.
def loop (b : Bool) (n : Nat) (k : Fresh.Effect.Key := ActionTests.choose) : Tail.Package 1 where
  names := [0,1,2,3]
  decl
    | 0 => ⟨0,.scalar (.call 1 1 (.lit 2 (.num n)))⟩
    | 1 => ⟨3,.producer 1 (.split 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
        (.jump 7 3 (.lit 8 (.bit b))) (.jump 9 2 (.binary 10 .sub (.read 3) (.lit 11 (.num 1)))))⟩
    | 2 => ⟨12,.producer 1 (.split 13 (.binary 14 .eq (.read 12) (.lit 15 (.num 0)))
        (.leaf 16 (.bind (.send (raw k) true) (.send (raw ActionTests.choose) true)))
        (.jump 17 1 (.binary 18 .sub (.read 12) (.lit 19 (.num 1)))))⟩
    | _ => ⟨20,.producer 1 (.split 21 (.read 20)
        (.leaf 22 (.send (raw ActionTests.choose) true)) (.leaf 23 (.send (raw ActionTests.choose) false)))⟩
  steps := fun _ => [.dot (registry 0),.dot (registry 1)]
  fuel := 80

def execute (p : Tail.Package 1) (limit : Nat) :=
  p.compile.image.map fun im =>
    Specialize.drive (Specialize.load im) limit (Specialize.key 0 .bool) (.bit false)

#guard execute (loop true 2) 5 == some (.ok (.num 7))
#guard execute (loop true 2) 4 == some .timeout
#guard execute (loop true 1) 5 == some (.ok (.num 8))
#guard execute (loop false 2) 5 == some (.ok (.num 8))
#guard execute {loop true 2 with names := [3,2,1,0]} 5 == some (.ok (.num 7))
#guard execute {loop true 2 with fuel := 1} 5 == some .timeout
#guard (loop true 0 ⟨1,0⟩).resolve.isNone
#guard (loop true 0 ⟨0,1⟩).resolve.isNone
#guard ({loop true 0 with steps := fun _ => [.dot (registry 0)]} : Tail.Package 1).resolve.isNone
#guard ({loop true 0 with names := [0,1,2]} : Tail.Package 1).compile.packed.isNone

end Fresh.Interval.UnionFlow.TailTests

#print axioms Fresh.Interval.UnionFlow.Module.scalar_resolve
#print axioms Fresh.Interval.UnionFlow.Module.scalar_compile
#print axioms Fresh.Interval.UnionFlow.Module.scalar_supports
#print axioms Fresh.Interval.UnionFlow.Module.scalar_reference

#print axioms Fresh.Interval.UnionFlow.Tail.Package.scan_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.linear_pops
#print axioms Fresh.Interval.UnionFlow.Tail.Package.resolves_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.roots_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.exits_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.choices_eq
#print axioms Fresh.Interval.UnionFlow.Tail.Package.resolves_congr
#print axioms Fresh.Interval.UnionFlow.Tail.Package.lower_congr
#print axioms Fresh.Interval.UnionFlow.Tail.Package.reorder

#print axioms Fresh.Interval.UnionFlow.Tail.plug_append
#print axioms Fresh.Interval.UnionFlow.Tail.Pending.composition
#print axioms Fresh.Interval.UnionFlow.Tail.Package.linked_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.grows
#print axioms Fresh.Interval.UnionFlow.Tail.Package.cycle_tail

namespace Fresh.Interval.UnionFlow.TailTests
open Fresh.Effect (raw)

-- The caller compares the response to zero, across mutually recursive
-- producers. Handler exits skip this test. Resuming re-enters it.
def check (b : Bool) (n : Nat) (ks : List Nat := [0]) : Tail.Package 1 :=
  let p := loop b n
  { p with
    names := [0,1,2,3,4]
    decl := fun
      | 0 => ⟨0,.scalar (.call 1 4 (.lit 2 (.num n)))⟩
      | 4 => ⟨24,.producer 4 (.jump 25 1 (.read 24) [0])⟩
      | i =>
        let d := p.decl i
        match d.part with
        | .producer _ t _ => ⟨d.param,.producer 4 t ks⟩
        | _ => d }

#guard execute (check true 2) 6 == some (.ok (.bit false))
#guard execute (check false 2) 6 == some (.ok (.num 8))
#guard execute (check true 1) 6 == some (.ok (.num 8))
#guard execute (check true 2) 5 == some .timeout
#guard execute {check true 2 with frames := fun _ => .next (.send (raw ActionTests.choose) true)}
  6 == some (.ok (.num 8))
#guard (check true 2 []).compile.packed.isNone
#guard (check true 2 [0,0]).compile.packed.isNone

def growing : Tail.Package 1 :=
  let p := loop true 0
  { p with decl := fun i =>
      if i = 2 then ⟨12,.producer 1 (.jump 17 1 (.read 12) [0])⟩ else p.decl i }

#guard !growing.linked && growing.resolve.isNone

end Fresh.Interval.UnionFlow.TailTests

#print axioms Fresh.Interval.UnionFlow.Tail.Package.stationary_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.route_path
#print axioms Fresh.Interval.UnionFlow.Tail.Package.stack_bound
#print axioms Fresh.Interval.UnionFlow.Tail.Package.finite_iff
#print axioms Fresh.Interval.UnionFlow.Tail.Package.termination
#print axioms Fresh.Interval.UnionFlow.Tail.Package.linked_stationary
#print axioms Fresh.Interval.UnionFlow.Tail.Package.route_stack
#print axioms Fresh.Interval.UnionFlow.Tail.Package.scan_contexts

namespace Fresh.Interval.UnionFlow.TailTests

#guard (check true 2).stationary 4
#guard (check true 2).capacity 4 == 1
#guard (check true 2 []).stationary 4 && !(check true 2 []).linked
#guard (loop true 0).stationary 1 && (loop true 0).capacity 1 == 0
#guard !growing.stationary 1
#guard growing.stationary 3 && growing.capacity 3 == 0

end Fresh.Interval.UnionFlow.TailTests

#print axioms Fresh.Interval.UnionFlow.armRequests_eq
#print axioms Fresh.Interval.UnionFlow.weight_arms
#print axioms Fresh.Interval.UnionFlow.Cases.Input.fits_iff
#print axioms Fresh.Interval.UnionFlow.Cases.Site.valid_iff
#print axioms Fresh.Interval.UnionFlow.Cases.Site.validate_iff
#print axioms Fresh.Interval.UnionFlow.Cases.Site.all_arms
#print axioms Fresh.Interval.UnionFlow.Cases.Site.selected
#print axioms Fresh.Interval.UnionFlow.Cases.Site.tree_typed
#print axioms Fresh.Interval.UnionFlow.Cases.Site.check_iff
#print axioms Fresh.Interval.UnionFlow.Cases.Site.evaluation
#print axioms Fresh.Interval.UnionFlow.Cases.Site.nodes

namespace Fresh.Interval.UnionFlow.Cases.Tests

def option (b : Bool) : Site :=
  ⟨⟨5,1,[none,some 0]⟩,[⟨⟨5,0⟩,1⟩,⟨⟨5,1⟩,2⟩],
    .branch (.lit 1 (.bit b)) (.make ⟨5,1⟩ (some (.lit 2 (.text "v")))) (.make ⟨5,0⟩ none),
    3,5⟩

def same : Site := { option true with
  decl := ⟨5,1,[some 0,some 0]⟩
  input := .make ⟨5,1⟩ (some (.lit 2 (.text "v"))) }

def program (s : Site) (other : Expr) : Option Specialize.Report := do
  let checked ← s.validate
  let p : Tail.Package 0 := {
    names := [0,1,2]
    decl := fun
      | 0 => ⟨0,.dispatch checked⟩
      | 1 => ⟨6,.scalar other⟩
      | _ => ⟨9,.scalar (.read 9)⟩
    steps := fun _ => []
    fuel := 0 }
  return p.compile

def inspect (s : Site) (other : Expr) := do
  let file ← (← program s other).image
  let table := Specialize.load file
  let pc := Specialize.key 0 .bool
  let main ← table.read pc
  return (main.returns,Specialize.drive table 2 pc (.bit true))

#guard inspect (option true) (.lit 7 (.num 0)) == some ([.int,.str],.ok (.text "v"))
#guard inspect (option false) (.lit 7 (.num 0)) == some ([.int,.str],.ok (.num 0))
#guard inspect (option true) (.abort 7 (.lit 8 (.text "nil"))) == some ([.str],.ok (.text "v"))
#guard inspect (option false) (.abort 7 (.lit 8 (.text "nil"))) == some ([.str],.abort "nil")

-- Even an unconstructed tag requires the shared parameter to be int.
def plus : Expr := .binary 7 .add (.read 6) (.lit 8 (.num 1))
#guard (program same plus).any fun r => r.packed.isNone
#guard inspect {same with decl := ⟨5,2,[some 1,some 0]⟩} plus == some ([.int,.str],.ok (.text "v"))
#guard !({same with rows := same.rows.tail}).validate.isSome
#guard !({same with input := .make ⟨5,0⟩ none}).validate.isSome
#guard !({same with input := .make ⟨6,1⟩ (some (.read 0))}).validate.isSome
#guard !({same with decl := ⟨5,1,[some 0,some 1]⟩}).validate.isSome

end Fresh.Interval.UnionFlow.Cases.Tests

#print axioms Fresh.Effect.Branch.CaseTable.writes
#print axioms Fresh.Effect.Branch.CaseTable.fill_cons
#print axioms Fresh.Interval.UnionFlow.Cases.Index.field_eq
#print axioms Fresh.Interval.UnionFlow.Cases.Index.arms_eq
#print axioms Fresh.Interval.UnionFlow.Cases.Index.tree_valid
#print axioms Fresh.Interval.UnionFlow.Cases.Index.tree_eq
#print axioms Fresh.Interval.UnionFlow.Cases.Index.scanned
#print axioms Fresh.Interval.UnionFlow.Cases.Index.checked
#print axioms Fresh.Interval.UnionFlow.Cases.Site.prepare_eq
#print axioms Fresh.Interval.UnionFlow.Cases.Site.accepted
#print axioms Fresh.Interval.UnionFlow.Cases.Site.prepares
#print axioms Fresh.Interval.UnionFlow.Cases.Site.probe_bound
#print axioms Fresh.Interval.UnionFlow.Cases.Ready.typed
#print axioms Fresh.Interval.UnionFlow.Cases.Ready.runs
#print axioms Fresh.Interval.UnionFlow.Cases.Ready.size

namespace Fresh.Interval.UnionFlow.Cases.Tests

#guard (option true).prepare.probes == 10
#guard same.prepare.probes == 8
#guard ({same with rows := same.rows.tail}).prepare.probes == 5
#guard ({same with rows := same.rows ++ same.rows}).prepare.probes == 12
#guard ({same with input := .make ⟨5,100⟩ none}).validate.isNone
#guard ({same with rows := [⟨⟨8,0⟩,1⟩,⟨⟨5,1⟩,2⟩]}).validate.isNone

end Fresh.Interval.UnionFlow.Cases.Tests

#print axioms Fresh.Interval.UnionFlow.Returns.simultaneous
#print axioms Fresh.Interval.UnionFlow.Returns.zero_mem
#print axioms Fresh.Interval.UnionFlow.Returns.field_mem
#print axioms Fresh.Interval.UnionFlow.Returns.requestAll_eq
#print axioms Fresh.Interval.UnionFlow.Returns.connect_eq
#print axioms Fresh.Interval.UnionFlow.Returns.scalar_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Site.add_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Site.gen_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Term.gen_eq
#print axioms Fresh.Interval.UnionFlow.Returns.work
#print axioms Fresh.Interval.UnionFlow.Returns.resolve_exact
#print axioms Fresh.Interval.UnionFlow.Returns.collect_exact
#print axioms Fresh.Interval.UnionFlow.Returns.group_exact
#print axioms Fresh.Interval.UnionFlow.Returns.group_valid
#print axioms Fresh.Interval.UnionFlow.Returns.projected
#print axioms Fresh.Interval.UnionFlow.Returns.infer_exact
#print axioms Fresh.Interval.UnionFlow.Returns.interface_exact
#print axioms Fresh.Interval.UnionFlow.Returns.next_ok
#print axioms Fresh.Interval.UnionFlow.Returns.bind_ok
#print axioms Fresh.Interval.UnionFlow.Returns.wider
#print axioms Fresh.Interval.UnionFlow.Returns.expr_ok
#print axioms Fresh.Interval.UnionFlow.Returns.dispatch_ok
#print axioms Fresh.Interval.UnionFlow.Returns.evaluate_ok
#print axioms Fresh.Interval.UnionFlow.Returns.preserves
#print axioms Fresh.Interval.UnionFlow.Returns.implements
#print axioms Fresh.Interval.UnionFlow.Returns.chunk_eq
#print axioms Fresh.Interval.UnionFlow.Returns.lowered
#print axioms Fresh.Interval.UnionFlow.Returns.refl
#print axioms Fresh.Interval.UnionFlow.Returns.scalar_step
#print axioms Fresh.Interval.UnionFlow.Returns.scalar_mono
#print axioms Fresh.Interval.UnionFlow.Returns.next_step
#print axioms Fresh.Interval.UnionFlow.Returns.bind_step
#print axioms Fresh.Interval.UnionFlow.Returns.mono
#print axioms Fresh.Interval.UnionFlow.Returns.packed_row
#print axioms Fresh.Interval.UnionFlow.Returns.admitted
#print axioms Fresh.Interval.UnionFlow.Returns.body_eq
#print axioms Fresh.Interval.UnionFlow.Returns.request_mem
#print axioms Fresh.Interval.UnionFlow.Returns.fetch
#print axioms Fresh.Interval.UnionFlow.Returns.lookup_entry
#print axioms Fresh.Interval.UnionFlow.Returns.import_ok
#print axioms Fresh.Interval.UnionFlow.Returns.assigned
#print axioms Fresh.Interval.UnionFlow.Returns.declared
#print axioms Fresh.Interval.UnionFlow.Returns.refines
#print axioms Fresh.Interval.UnionFlow.Returns.safe
#print axioms Fresh.Interval.UnionFlow.Returns.measured
#print axioms Fresh.Interval.UnionFlow.Returns.Module.complete
#print axioms Fresh.Interval.UnionFlow.Returns.Module.exact_entry
#print axioms Fresh.Interval.UnionFlow.Returns.Module.executes
#print axioms Fresh.Interval.UnionFlow.Returns.Module.end_to_end
#print axioms Fresh.Interval.UnionFlow.Returns.Site.uses
#print axioms Fresh.Interval.UnionFlow.Returns.Term.uses
#print axioms Fresh.Interval.UnionFlow.Returns.Module.closed
#print axioms Fresh.Interval.UnionFlow.Returns.Module.groups_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Module.once
#print axioms Fresh.Interval.UnionFlow.Returns.Module.group_uses
#print axioms Fresh.Interval.UnionFlow.Returns.append_groups
#print axioms Fresh.Interval.UnionFlow.Returns.Module.local_law
#print axioms Fresh.Interval.UnionFlow.Returns.Module.fresh
#print axioms Fresh.Interval.UnionFlow.Returns.Module.installed
#print axioms Fresh.Interval.UnionFlow.Returns.Module.solution
#print axioms Fresh.Interval.UnionFlow.Returns.Module.unique
#print axioms Fresh.Interval.UnionFlow.Returns.Module.supports_iff

namespace Fresh.Interval.UnionFlow.Returns.Tests
open Specialize (key)

def layouts : Catalog
  | 0 => ⟨1,#[0,1]⟩
  | _ => ⟨2,#[1,2]⟩

def opt (x : Nat) : Place := ⟨.named 0,x⟩
def choice (x : Nat) : Place := ⟨.named 1,x⟩

-- A recursive producer, a let-bound returned value and two consumers.
def defs : Nat → Def
  | 0 => ⟨0,.branch (opt 1) (.binary 3 .eq (.read 0) (.lit 4 (.num 0)))
      (.make 5 0 0 none)
      (.branch (opt 7) (.binary 9 .eq (.read 0) (.lit 10 (.num 1)))
        (.make 11 0 1 (some (.read 0)))
        (.jump (opt 13) 0 (.binary 15 .sub (.read 0) (.lit 16 (.num 1)))))⟩
  | 1 => ⟨17,.scalar (.lit 18 (.num 0))⟩
  | 2 => ⟨19,.scalar (.read 19)⟩
  | 3 => ⟨20,.bind (.jump (opt 21) 0 (.read 20))
      (.bind (.cases (.scalar 23) 0 #[1,2] (.read (opt 21)))
      (.bind (.cases (.scalar 24) 0 #[1,2] (.read (opt 21)))
        (.scalar (.binary 25 .add (.read 23) (.read 24)))))⟩
  | 4 => ⟨26,.branch (choice 27) (.lit 30 (.bit true))
      (.make 31 1 0 (some (.read 26))) (.make 34 1 1 (some (.lit 37 (.text "bad"))))⟩
  | 5 => ⟨38,.branch (opt 39) (.read 38) (.make 41 0 1 (some (.lit 43 (.text "ok"))))
      (.abort (opt 44) (.lit 46 (.text "stop")))⟩
  | _ => ⟨47,.cases (.scalar 48) 0 #[1,2] (.jump (choice 49) 4 (.read 47))⟩

def program : Module := ⟨[3,2,0,1,4,5],⟨defs,{}⟩,layouts⟩
def file := (compile program).getD []
def executeAt := drive (load file)
def types (i a) := ((load file).read (key i a)).map Entry.outputs

#guard executeAt 10 0 (.num 3) == .ok (.tagged 0 1 (.num 1))
#guard executeAt 10 3 (.num 0) == .ok (.scalar (.num 0))
#guard executeAt 10 3 (.num 3) == .ok (.scalar (.num 2))
#guard executeAt 2 3 (.num 3) == .timeout
#guard executeAt 5 5 (.bit false) == .abort "stop"
#guard types 0 .str == none
#guard types 0 .int == some [(0,[.bool]),(1,[.int])]
#guard types 4 .int == some [(0,[]),(1,[.int]),(2,[.str])]
#guard types 4 .bool == some [(0,[]),(1,[.bool]),(2,[.str])]
#guard types 5 .bool == some [(0,[]),(1,[.str])]
#guard (compile {program with names := 6::program.names}).isNone
#guard (compile {program with names := [3,2,0]}).isNone
#guard (compile {program with catalog := fun _ => ⟨1,#[0,1]⟩}).isNone

end Fresh.Interval.UnionFlow.Returns.Tests

#print axioms Fresh.Interval.UnionFlow.Module.same_groups
#print axioms Fresh.Interval.UnionFlow.Module.same_group
#print axioms Fresh.Interval.UnionFlow.Module.lower_solution
#print axioms Fresh.Interval.UnionFlow.Module.lift_solution
#print axioms Fresh.Interval.UnionFlow.Module.valid_returns
#print axioms Fresh.Interval.UnionFlow.Module.supports_returns
#print axioms Fresh.Interval.UnionFlow.Module.run_returns
#print axioms Fresh.Interval.UnionFlow.Tail.Package.same_success
#print axioms Fresh.Interval.UnionFlow.Tail.Package.principal_returns
#print axioms Fresh.Interval.UnionFlow.Tail.Package.old_offered
#print axioms Fresh.Interval.UnionFlow.Tail.Package.same_execution
#print axioms Fresh.Interval.UnionFlow.Tail.Package.compatible

namespace Fresh.Interval.UnionFlow.TailTests

def viaReturns (p : Tail.Package 1) (depth : Nat) :=
  (p.withReturns Returns.Tests.layouts).map fun file =>
    (Returns.drive (Returns.load file) depth 0 (.bit false)).unbox

#guard viaReturns (loop true 2) 5 == some (.ok (.num 7))
#guard viaReturns (check true 2) 6 == some (.ok (.bit false))
#guard viaReturns (check false 2) 6 == some (.ok (.num 8))
#guard viaReturns (check true 2) 5 == some .timeout
#guard (viaReturns (loop true 0 ⟨1,0⟩) 6).isNone
#guard (viaReturns (check true 2 [0,0]) 6).isNone

end Fresh.Interval.UnionFlow.TailTests

#print axioms Fresh.Interval.UnionFlow.Returns.Heads.unique
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.row_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.spend
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.spend_count
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.keep
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.fresh
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.drop
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.queue
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.scan_exact
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.exact
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.forced
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.grounded
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.evidence
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.solved
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.read
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.complete
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.rejection
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.congruent
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.reorder
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.prepare_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.scan_bound
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Problem.measured

namespace Fresh.Interval.UnionFlow.Returns.Heads.Tests

def cycle : Problem := ⟨[(0,.named 4),(3,.scalar),(0,.named 4)],
  [(0,1),(1,2),(2,1),(1,2),(4,4)]⟩

def observed (p : Problem) (i : Nat) := p.run.marks.bind fun t => t.read i

#guard observed cycle 2 == some (.named 4)
#guard observed {cycle with edges := cycle.edges.reverse} 2 == some (.named 4)
#guard observed cycle 4 == none
#guard cycle.run.pops == 7
#guard cycle.run.probes ≤ 2 * sources cycle.edges +
  3 * (weight cycle.seeds + destinations cycle.edges)
#guard (Problem.mk cycle.seeds ((3,1)::cycle.edges)).run.marks.isNone
#guard (Problem.mk ((2,.named 5)::cycle.seeds) cycle.edges).run.marks.isNone
#guard (Problem.mk [] [(1,2),(2,1)]).run.pops == 0
#guard observed ⟨[(9,.scalar)],[(9,9000000)]⟩ 9000000 == some .scalar

end Fresh.Interval.UnionFlow.Returns.Heads.Tests

#print axioms Fresh.Interval.UnionFlow.Returns.Heads.seed_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.edge_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.arms_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.collect_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.model
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.placed
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.discovered
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.discovery
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.canonical
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.reorder
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Agree.add
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Agree.scalar
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.scalar_sim
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.dispatch_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.adapt_check
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.adapt_targets
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.adapt_eval
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.simulation
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.simulation
#print axioms Fresh.Interval.UnionFlow.Returns.Module.edges_mono
#print axioms Fresh.Interval.UnionFlow.Returns.Module.members_mono
#print axioms Fresh.Interval.UnionFlow.Returns.Module.group_congr
#print axioms Fresh.Interval.UnionFlow.Returns.Module.solution_congr
#print axioms Fresh.Interval.UnionFlow.Returns.Module.supports_congr
#print axioms Fresh.Interval.UnionFlow.Returns.Module.lookup_exact
#print axioms Fresh.Interval.UnionFlow.Returns.Module.lookup_form
#print axioms Fresh.Interval.UnionFlow.Returns.Module.pack_equal
#print axioms Fresh.Interval.UnionFlow.Returns.Module.reorder
#print axioms Fresh.Interval.UnionFlow.Returns.Module.valid_congr
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.reorder
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.complete
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.exact_lookup
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.executes
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.stable
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.end_to_end

#print axioms Fresh.Interval.UnionFlow.Returns.requestEmpty_eq
#print axioms Fresh.Interval.UnionFlow.Returns.empty_iff
#print axioms Fresh.Interval.UnionFlow.Returns.never_ok

#print axioms Fresh.Interval.UnionFlow.Module.compile_source
#print axioms Fresh.Interval.UnionFlow.Tail.Package.same_image

namespace Fresh.Interval.UnionFlow.Returns.Heads.Tests

def layouts : Catalog
  | 0 => ⟨1,#[0,1]⟩
  | _ => ⟨2,#[1,2]⟩

def forward (alt : Raw) : Source :=
  ⟨[0,1,2], fun
    | 0 => ⟨0,.jump 1 1 (.read 0)⟩
    | 1 => ⟨3,.branch 4 (.read 3) (.make 6 0 1 (some (.lit 8 (.text "ok")))) alt⟩
    | _ => ⟨13,.jump 14 2 (.read 13)⟩, layouts,{}⟩

def loop := forward (.jump 9 2 (.read 3))
def stop := forward (.abort 9 (.lit 10 (.text "stop")))
def atDepth (m : Source) (b : Bool) :=
  m.compile.map fun file => drive (load file) 6 0 (.bit b)

#guard (loop.discover.map (· 14)) == some none
#guard (loop.discover.map (· 1)) == some (some (.named 0))
#guard (loop.lookup 0 .bool).map Entry.outputs == some [(0,[]),(1,[.str])]
#guard atDepth loop false == some .timeout
#guard atDepth stop false == some (.abort "stop")
#guard atDepth {stop with names := [2,1,0,1]} true == some (.ok (.tagged 0 1 (.text "ok")))
#guard (forward (.make 9 1 1 (some (.read 3)))).discover.isNone

-- Even an arm with no result must accept its own payload.
def dispatch (payload : Value) : Source :=
  ⟨[0,1,2],fun
    | 0 => ⟨0,.cases 1 0 #[1,2] (.make 4 0 1 (some (.lit 6 payload)))⟩
    | 1 => ⟨7,.make 8 1 0 (some (.read 7))⟩
    | _ => ⟨11,.abort 12 (.read 11)⟩, layouts,{}⟩

#guard atDepth (dispatch (.text "bad")) false == some (.abort "bad")
#guard (dispatch (.num 8)).discover.isSome
#guard (dispatch (.num 8)).compile.isNone

end Fresh.Interval.UnionFlow.Returns.Heads.Tests

#print axioms Fresh.Interval.UnionFlow.Returns.mask_words
#print axioms Fresh.Interval.UnionFlow.Returns.infer_kind
#print axioms Fresh.Interval.UnionFlow.Returns.assembled_keys
#print axioms Fresh.Interval.UnionFlow.Returns.assembled_words
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.adapt_lower
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.emitted_size
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.entry_size
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.size
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.output

namespace Fresh.Interval.UnionFlow.Returns.Heads.Tests

def wide (width : Nat) : Source :=
  ⟨[0,0], fun _ => ⟨0,.make 1 0 0 (some (.read 0))⟩, fun _ => ⟨width,#[1]⟩,{}⟩

def footprint (p : Source) :=
  p.discover.bind fun s => p.compile.map fun file =>
    (file.length, imageWords file, p.limit s)

-- Each key costs one header, three instructions, one payload bit
-- and width + 1 column headers. Repeated names add no entries.
#guard footprint (wide 1) == some (5,5 * (6 + 1),5 * (7 + 6 * 2))
#guard footprint (wide 19) == some (5,5 * (6 + 19),5 * (7 + 6 * 20))
#guard (footprint (wide 0)).isNone

end Fresh.Interval.UnionFlow.Returns.Heads.Tests

#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.cell_exact
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.scan_bound
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.principal
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.covered
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.selected
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Chosen.unique
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.projected
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.agrees
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.emitted
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.rows_exact
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.arm_size
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.rows_size
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.prepared
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.bounded
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Library.typed
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.sound
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.complete
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.principal
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.image
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Argument.checked
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.instanceOfValue
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.safety
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.actual
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.executes
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.rejects
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Library.bind_exact
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.exact
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.available
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.run
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.stable
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.cost
#print axioms Fresh.Interval.UnionFlow.Returns.Consumer.Definition.end_to_end

namespace Fresh.Interval.UnionFlow.Returns.Consumer.Tests

def layouts : Catalog
  | 0 => ⟨1,#[0,1]⟩
  | _ => ⟨2,#[1,2]⟩

def arms : Heads.Source :=
  ⟨[0,1,2,3,4,5,6],fun
    | 0 => ⟨0,.scalar (.lit 1 (.num 0))⟩
    | 1 => ⟨2,.read 2⟩
    | 2 => ⟨3,.abort 4 (.lit 5 (.text "missing"))⟩
    | 3 => ⟨6,.make 7 1 0 (some (.read 6))⟩
    | 4 => ⟨10,.make 11 1 1 (some (.read 10))⟩
    | 5 => ⟨14,.scalar (.binary 15 .add (.read 14) (.lit 16 (.num 1)))⟩
    | _ => ⟨17,.jump 18 6 (.read 17)⟩,layouts,{}⟩

def get : Definition := ⟨0,#[0,1],[]⟩
def wrap : Definition := ⟨0,#[2,3],[]⟩
def swap : Definition := ⟨1,#[4,3],[]⟩
def num : Bits := ⟨true,false,false,false,false⟩
def text : Bits := ⟨false,true,false,false,false⟩

def columns (d : Definition) (xs : Args) :=
  (d.bind arms xs).map fun u =>
    (u.kind,(ports layouts u.kind).map (mask u.outputs))

def run (d : Definition) (xs : Args) (v : Argument) :=
  (d.bind arms xs).bind fun u => u.run 5 v

#guard columns get #[num] == some (.scalar,[num])
#guard columns get #[text] == some (.scalar,[num.add text])
#guard columns get #[blank] == some (.scalar,[num])
#guard columns get #[] == none
#guard columns swap #[num,text] == some (.named 1,[blank,text,num])
#guard columns wrap #[num.add text] == some (.named 1,[blank,num.add text,blank])
#guard run wrap #[text] ⟨0,0,none⟩ == some (.abort "missing")
#guard run wrap #[text] ⟨0,1,some (.text "v")⟩ == some (.ok (.tagged 1 0 (.text "v")))
#guard run wrap #[text] ⟨1,1,some (.text "v")⟩ == none
#guard run wrap #[text] ⟨0,1,some (.num 2)⟩ == none
#guard run wrap #[text] ⟨0,1,none⟩ == none
#guard run wrap #[text] ⟨0,0,some (.bit false)⟩ == none
#guard run wrap #[text] ⟨0,2,none⟩ == none
#guard run ⟨0,#[6,1],[]⟩ #[text] ⟨0,0,none⟩ == some .timeout
#guard columns {get with extra := [(1,5)]} #[text] == none
#guard run {get with extra := [(1,5)]} #[num] ⟨0,1,some (.num 2)⟩ == some (.ok (.scalar (.num 2)))
#guard (Definition.compile ⟨0,#[1],[]⟩ arms).isNone
#guard (Definition.compile ⟨0,#[0,3],[]⟩ arms).isNone
#guard (Definition.compile ⟨0,#[0,99],[]⟩ arms).isNone

end Fresh.Interval.UnionFlow.Returns.Consumer.Tests

#print axioms Fresh.Interval.UnionFlow.Projection.Storage.add_result
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.accepts_eq
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.step
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.meter
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.scan_exact
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.scan_bound
#print axioms Fresh.Interval.UnionFlow.Projection.Storage.principal
#print axioms Fresh.Interval.UnionFlow.OpenFlow.reaches
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Models.push
#print axioms Fresh.Interval.UnionFlow.OpenFlow.allowed_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.lower_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.least
#print axioms Fresh.Interval.UnionFlow.OpenFlow.model
#print axioms Fresh.Interval.UnionFlow.OpenFlow.accepted
#print axioms Fresh.Interval.UnionFlow.OpenFlow.embed
#print axioms Fresh.Interval.UnionFlow.OpenFlow.one
#print axioms Fresh.Interval.UnionFlow.OpenFlow.principal
#print axioms Fresh.Interval.UnionFlow.OpenFlow.complete
#print axioms Fresh.Interval.UnionFlow.OpenFlow.within
#print axioms Fresh.Interval.UnionFlow.OpenFlow.extend_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.later
#print axioms Fresh.Interval.UnionFlow.OpenFlow.work
#print axioms Fresh.Interval.UnionFlow.OpenFlow.projections
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.weaker
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.test_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.accepts_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.complete
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.principal
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.later
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Call.sound
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Call.complete
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Call.principal
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Call.available
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Literal.exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.Literal.demand
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.singleton_interval
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Named.singleton_all
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Variance.links_exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Variance.exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Variance.bounded
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Variance.principal

#print axioms Fresh.Interval.UnionFlow.OpenFlow.Order.arrow
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Order.point
#print axioms Fresh.Interval.UnionFlow.OpenFlow.invariant
#print axioms Fresh.Interval.UnionFlow.OpenFlow.literal_fixed

namespace Fresh.Interval.UnionFlow.OpenFlow.Tests
open Fresh.Interval.UnionFlow.OpenFlow.Named

def base : Problem String := { edges := [(0,1),(1,0)] }
def output (p : Problem String) (values : List String) :=
  (infer p [⟨0,0,(1,some 0),[]⟩] (fun _ => values)).map fun m => (sparse _).mask m 0
#guard output base ["float","frac","new::T"] == some ["float","frac","new::T"]
#guard output {base with guards := [(1,fun a => a == "int")]} ["new::T"] == none
#guard output {base with guards := [(1,fun a => a == "int")]} ["int"] == some ["int"]
#guard output {base with guards := [(1,fun a => a == "int")]} [] == some []

def echo (p : Problem (Head String)) : Call String :=
  {caller := p,body := {edges := [(5,6),(6,5)]},uses := [⟨0,5,(6,some 0),[]⟩]}
def returned (c : Call String) := c.solve.map fun m => (sparse _).mask m 0

def lists := echo (extend (singleton "list" "float")
  {seeds := [(0,.app "list" 3),(3,.atom "frac")]})
#guard returned lists == some [.app "list" 1,.app "list" 3]
#guard (interval lists.caller (gather lists.caller) 1).lo == [.atom "float"]
#guard (interval lists.caller (gather lists.caller) 3).lo == [.atom "frac"]
#guard (interval lists.caller (gather lists.caller) 1).hi.isEmpty
#guard {lists with expected := [(0,.app "list" (.atom "float"))]}.solve.isNone
#guard {lists with needs := [(1,.atom "float"),(3,.atom "frac")]}.solve.isSome
#guard returned (echo (Literal.mk "list" 0 1 []).lower) == some [.app "list" 1]
#guard returned (echo {}) == some []
def nested := echo {seeds := [(0,.app "list" 1),(1,.app "list" 2),(2,.atom "float")]}
#guard {nested with expected := [(0,.app "list" (.app "list" (.atom "float")))]}.solve.isSome
#guard {nested with expected := [(0,.app "list" (.app "list" (.atom "frac")))]}.solve.isNone

abbrev Node := Yulang.CommonDeclarationVarianceSyntax.Expr Unit Unit
open Yulang.CommonDeclarationVarianceOccurrences (Universe)
def pool : Universe Unit Unit := ⟨[()],[()],by simp,by simp⟩
def decl (e : Node) : Yulang.CommonDeclarationVarianceSyntax.Program Unit Unit := ⟨fun _ => e,id⟩
def param : Node := .parameter ()
def recur : Node := .application () param
def linked (e : Node) :=
  Variance.constraints (α := String) (decl e) pool [⟨(),1,3⟩]
#guard (linked (.both param recur)).edges == [(1,3),(3,1)]
#guard (linked (.both param (.barrier recur))).edges == [(1,3)]
#guard (linked recur).edges == []
#guard (linked (.negative param)).edges == [(3,1)]

-- The reverse edge alone carries the later frac into the int-only slot.
def observed : Call String := {echo (singleton "chain" "int") with
  caller := extend (singleton "chain" "int") {seeds := [(3,.atom "frac")]},
  needs := [(1,.atom "int")]}
def compare (e : Node) := Variance.applyTo (decl e) pool [⟨(),1,3⟩] observed
#guard observed.solve.isSome
#guard (compare (.both param recur)).solve.isNone
#guard (compare (.both param (.barrier recur))).solve.isSome

end Fresh.Interval.UnionFlow.OpenFlow.Tests

#print axioms Fresh.Interval.UnionFlow.OpenFlow.Boundary.feed_exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Boundary.principal

namespace Fresh.Interval.UnionFlow.OpenFlow.Boundary.Tests

def num : Ground := .base .int
def userId : Ground := .nominal 70 []
def casts : Yulang.CastGraph.Registry 2 := ⟨fun i => if i = 0 then num else userId,[(0,1)]⟩
def pending : Pending 1 := ⟨⟨.listLiteral 3,42,[⟨0,⟨43,num⟩⟩]⟩,fun _ => 1⟩
def asIds : Targets := fun i => if i = 1 then some userId else none
def useList : Named.Call Ground :=
  {caller := {seeds := [(0,.app (.nominal 3 []) 1)]},
   body := {edges := [(5,6)]},uses := [⟨0,5,(6,some 0),[]⟩]}
def testPlan (p : Pending 1) (t : Targets) (c := useList) :=
  run p t Yulang.Casts.equalityCompatibility casts c

#guard (testPlan pending asIds).map (fun x => x.1.instructions) ==
  some [.boundary ⟨0,⟨43,num⟩⟩ userId]
#guard (testPlan pending asIds).map (fun x => x.1.parameterTypes 0) == some (.expected userId)
#guard (testPlan pending (fun _ => none)).map (fun x => x.1.instructions) ==
  some [.keep ⟨0,⟨43,num⟩⟩]
#guard (testPlan pending (fun _ => none)).map (fun x => x.1.parameterTypes 0) ==
  some (.unionOf [num])
#guard (testPlan pending (fun _ => some (.base .str))).isNone
#guard (testPlan pending asIds {useList with needs := [(1,.atom userId)]}).isSome
#guard (testPlan pending asIds {useList with needs := [(1,.atom num)]}).isNone
#guard (testPlan pending (fun _ => none) {useList with needs := [(1,.atom userId)]}).isNone
#guard (testPlan {pending with source := {pending.source with arguments := []}} asIds).map
  (fun x => x.1.parameterTypes 0) == some (.expected userId)
#guard (testPlan {pending with source := {pending.source with
  constructor := .enumConstructor 5 2}} asIds).map
  (fun x => (x.1.constructor,x.1.instructions)) ==
    some (.enumConstructor 5 2,[.boundary ⟨0,⟨43,num⟩⟩ userId])

end Fresh.Interval.UnionFlow.OpenFlow.Boundary.Tests

#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.principal
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.generalized
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.apply_exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.shared
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.same_use
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.shared_target
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.originals

namespace Fresh.Interval.UnionFlow.OpenFlow.Builder.Tests
def body : List (Element String) := [.fixed 0 "int", .input 1]
#guard summarize body == ⟨["int"],true⟩
#guard (summarize body).apply ["float"] == ["float","int"]
#guard (summarize body).apply ["frac"] == ["frac","int"]
#guard bind (body ++ [.input 2]) ["future::T"] 47 == ⟨47,["future::T","int"]⟩
#guard bind [.fixed 0 "int"] ["frac"] 91 == ⟨91,["int"]⟩
#guard bind ([] : List (Element String)) [] 91 == ⟨91,[]⟩

open Fresh.Interval.UnionFlow.OpenFlow.Boundary.Tests
def built := pending 3 42 1 [.fixed 43 num,.input 44,.input 45] num
#guard (testPlan built asIds).map (fun x => x.1.instructions) ==
  some [.boundary ⟨0,⟨43,num⟩⟩ userId,
        .boundary ⟨0,⟨44,num⟩⟩ userId,
        .boundary ⟨0,⟨45,num⟩⟩ userId]
#guard (testPlan (pending 3 42 1 [.fixed 43 num,.input 44] (.base .str)) asIds).isNone

end Fresh.Interval.UnionFlow.OpenFlow.Builder.Tests

#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.spine_exact
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.literal_eq
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.literal_typed
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.computed
#print axioms Fresh.Interval.UnionFlow.OpenFlow.Builder.function

namespace Fresh.Interval.UnionFlow.OpenFlow.Builder.Tests
#guard (nil 2 : Weak String) == ⟨2,[]⟩
#guard cons "int" (nil 2) == ⟨2,["int"]⟩
#guard literal 2 ["int","frac","float"] == ⟨2,["int","frac","float"]⟩
#guard literal 2 ["int"] == bind [.fixed 0 "int"] [] 2
end Fresh.Interval.UnionFlow.OpenFlow.Builder.Tests

-- Also check the imported cast primitives directly, even if a future
-- refactor stops using one of them in Fresh. Keep named integration checks.
open Lean in
run_cmd do
  for name in [``Yulang.FiniteReachability.work, ``Yulang.FiniteReachability.reference,
      ``Yulang.CastGraph.Registry.find, ``Yulang.CastGraph.Registry.find_exact,
      ``Yulang.Casts.accepts, ``Yulang.Casts.accepts_exact,
      ``Fresh.Weak.Program.infer, ``Fresh.Weak.end_to_end,
      ``Fresh.Initialization.agrees, ``Fresh.Initialization.cost,
      ``Fresh.Interval.UnionFlow.ListSpan.shared_reads, ``Fresh.Interval.UnionFlow.ListSpan.indexed_code,
      ``Fresh.Interval.UnionFlow.ListSpan.safe, ``Fresh.Interval.UnionFlow.ListSpan.file_iff,
      ``Fresh.Interval.UnionFlow.ListSpan.allocation_iff, ``Fresh.Interval.UnionFlow.ListSpan.indexed_as_code] do
    for a in ← collectAxioms name do
      unless a == ``propext || a == ``Quot.sound do
        throwError "{name} depends on unexpected axiom {a}"

#print axioms Yulang.FiniteReachability.work
#print axioms Yulang.FiniteReachability.reference
#print axioms Fresh.Weak.Program.infer

namespace Fresh.Weak.SearchTests
open Yulang.FiniteReachability
def ring : Adj 80 := fun i => [⟨(i.val + 1) % 80, Nat.mod_lt _ (by decide)⟩]
#guard closure ring [0] 79
#guard !(closure ring [] 79)
#guard (walk ring [] [0,0]).pops == 82
end Fresh.Weak.SearchTests

#print axioms Fresh.Weak.update
#print axioms Fresh.Weak.route_exact
#print axioms Fresh.Weak.route_cost
#print axioms Fresh.Weak.File.resolved
#print axioms Fresh.Weak.jobs
#print axioms Fresh.Weak.Earlier.write
#print axioms Fresh.Weak.asked
#print axioms Fresh.Weak.valid
#print axioms Fresh.Weak.File.layout
#print axioms Fresh.Weak.unique
#print axioms Fresh.Weak.insert
#print axioms Fresh.Weak.repeated
#print axioms Fresh.Weak.exact_from
#print axioms Fresh.Weak.targets_exact
#print axioms Fresh.Weak.stable
#print axioms Fresh.Weak.cost
#print axioms Fresh.Weak.Build.original
#print axioms Fresh.Weak.emit_exact
#print axioms Fresh.Weak.assemble_exact
#print axioms Fresh.Weak.exact
#print axioms Fresh.Weak.sequence_map
#print axioms Fresh.Weak.Machine.executes
#print axioms Fresh.Weak.Machine.same_code
#print axioms Fresh.Weak.preserves
#print axioms Fresh.Weak.size
#print axioms Fresh.Weak.values
#print axioms Fresh.Weak.position
#print axioms Fresh.Weak.Machine.typed
#print axioms Fresh.Weak.Each.position
#print axioms Fresh.Weak.nil_universal
#print axioms Fresh.Weak.restricted
#print axioms Fresh.Weak.scope_write
#print axioms Fresh.Weak.specializes
#print axioms Fresh.Weak.special_unique
#print axioms Fresh.Weak.lower_exact
#print axioms Fresh.Weak.expanded
#print axioms Fresh.Weak.safe
#print axioms Fresh.Weak.certify
#print axioms Fresh.Weak.program_exact
#print axioms Fresh.Weak.end_to_end

namespace Fresh.Weak.Tests
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)
def num : Ground := .base .int
def txt : Ground := .base .str
def uid : Ground := .nominal 70 []
def casts : Yulang.CastGraph.Registry 2 := ⟨fun i => if i = 0 then num else uid,[(0,1)]⟩
def check (ds : List Decl) (result : Nat) :=
  Program.infer Yulang.Casts.equalityCompatibility casts ⟨ds,result⟩
def nilValue : Decl := ⟨0,.build (.literal 1 []),none⟩
def one : Decl := ⟨0,.build (.literal 3 [(4,num)]),none⟩
def alias : Decl := ⟨1,.alias 0,none⟩
def ints : Decl := ⟨2,.alias 0,some num⟩
def strings : Decl := ⟨3,.alias 0,some txt⟩
def ids : Decl := ⟨4,.alias 1,some uid⟩
def app (x site : Nat) (a : Ground) : Decl :=
  ⟨x,.build (.call ⟨site,[.fixed 5 num,.input 6],a⟩),none⟩
def emptyCall : Decl := ⟨0,.build (.call (emptyAt 9)),none⟩
def types (ds : List Decl) (r : Nat) :=
  (check ds r).map fun img => (img.code.map Yulang.LiteralCasts.Plan.elementType,img.result)

#guard types [nilValue,ints,strings] 3 == some ([.expected num,.expected txt],1)
#guard types [nilValue,strings,ints] 3 == some ([.expected txt,.expected num],0)
#guard types [nilValue,alias,ints,ids] 4 == some ([.expected num,.expected uid],1)
#guard (check [emptyCall,ints,strings] 3).isNone
#guard (check [one,alias,ids,ints] 4).isNone
#guard (check [one,alias,ints,ids] 4).isNone
#guard (check [alias] 1).isNone
#guard (check [one,strings] 3).isNone
#guard types [one,alias,ids] 0 == some ([.expected uid],0)
#guard types [one,alias,nilValue,strings,ids] 0 ==
  some ([.expected uid,.expected txt,.unionOf []],2)
#guard types [app 0 10 txt,app 1 11 num,ids] 0 ==
  some ([.unionOf [num,txt],.expected uid],0)
#guard types [one,⟨0,.alias 0,some uid⟩] 0 == some ([.expected uid],0)
def stop : Machine Nat :=
  ⟨fun x _ => x,fun a t v => if a = t then .ok v else .error (toString v)⟩
#guard match check [nilValue,ints,app 1 11 num,ids] 2 with
  | none => false
  | some img => match stop.drive img with
    | .error msg => msg == "11"
    | _ => false
end Fresh.Weak.Tests

#print axioms Fresh.Interval.UnionFlow.ListSpan.get_exact
#print axioms Fresh.Interval.UnionFlow.ListSpan.missing
#print axioms Fresh.Interval.UnionFlow.ListSpan.obtains
#print axioms Fresh.Interval.UnionFlow.ListSpan.principal
#print axioms Fresh.Interval.UnionFlow.ListSpan.abort_iff
#print axioms Fresh.Interval.UnionFlow.ListSpan.safe
#print axioms Fresh.Interval.UnionFlow.ListSpan.layout_exact
#print axioms Fresh.Interval.UnionFlow.ListSpan.shared_reads
#print axioms Fresh.Interval.UnionFlow.ListSpan.allocation
#print axioms Fresh.Interval.UnionFlow.ListSpan.read_equiv
#print axioms Fresh.Interval.UnionFlow.ListSpan.indexed_code
#print axioms Fresh.Interval.UnionFlow.ListSpan.observed
#print axioms Fresh.Interval.UnionFlow.slotEdges_eq
#print axioms Fresh.Interval.UnionFlow.weight_slots
#print axioms Fresh.Interval.UnionFlow.Specialize.elements_exact

#print axioms Fresh.Interval.UnionFlow.annotate_eq
#print axioms Fresh.Interval.UnionFlow.ListSpan.least
#print axioms Fresh.Interval.UnionFlow.ListSpan.targets_iff
#print axioms Fresh.Interval.UnionFlow.ListSpan.point_injective
#print axioms Fresh.Interval.UnionFlow.ListSpan.lowered_iff
#print axioms Fresh.Interval.UnionFlow.ListSpan.file_iff
#print axioms Fresh.Interval.UnionFlow.ListSpan.allocation_iff
#print axioms Fresh.Interval.UnionFlow.ListSpan.erased
#print axioms Fresh.Interval.UnionFlow.ListSpan.indexed_as_code

namespace Fresh.Interval.UnionFlow.ListSpan.Tests
def readTwo (key : Expr) : Expr :=
  allocate 3 (.index 7 ⟨3,2⟩ key) [.lit 1 (.num 9),.lit 2 (.text "s")]
def test (e : Expr) := exec (fun _ _ => .stuck) (fun _ => .bit true) (emit e .ret) []
def check (e : Expr) (a : Base) :=
  ((Module.mk [0] fun _ => ⟨0,e⟩).build 0 a).program.map fun p => atoms.filter p.returns
#guard check (readTwo (.read 0)) .int == some [.int,.str]
#guard check (readTwo (.read 0)) .bool == none
#guard check (.index 2 ⟨0,2⟩ (.lit 1 (.num 0))) .int == none
#guard check (.index 2 ⟨1,0⟩ (.lit 1 (.num 0))) .bool == some []
#guard test (readTwo (.lit 6 (.num 1))) == .ok (.text "s")
#guard test (readTwo (.lit 6 (.num (-1)))) == .abort "index -1 out of bounds for length 2"
#guard test (readTwo (.lit 6 (.num 2))) == .abort "index 2 out of bounds for length 2"
#guard test (readTwo (.abort 6 (.lit 5 (.text "key")))) == .abort "key"
#guard test (allocate 3 (.index 7 ⟨3,2⟩ (.lit 6 (.num 0)))
  [.lit 1 (.num 9),.abort 2 (.lit 5 (.text "second"))]) == .abort "second"
#guard check (.ascribe 3 [.int] (.read 0)) .str == none
#guard check (.ascribe 3 [.int] (.abort 2 (.lit 1 (.text "stop")))) .bool == some [.int]
#guard check (indexedAs [.int] 3 7 8 (.read 0) [.lit 1 (.num 1),.lit 2 (.bit true)]) .int == none
#guard check (indexedAs [.str] 3 7 8 (.read 0) []) .int == some [.str]
#guard test (indexedAs [.str] 3 7 8 (.lit 1 (.num 0)) []) == .abort "index 0 out of bounds for length 0"
#guard check (indexedAs [] 3 7 8 (.read 0) []) .int == some []
#guard check (indexedAs [.bool] 3 7 8 (.read 0) [.abort 2 (.lit 1 (.text "stop"))]) .int == some [.bool]
#guard test (indexedAs [.bool] 3 7 8 (.lit 6 (.num 0)) [.abort 2 (.lit 1 (.text "stop"))]) == .abort "stop"
end Fresh.Interval.UnionFlow.ListSpan.Tests

#print axioms Fresh.Initialization.visit
#print axioms Fresh.Initialization.project
#print axioms Fresh.Initialization.remaining
#print axioms Fresh.Initialization.ready
#print axioms Fresh.Initialization.containment
#print axioms Fresh.Initialization.at_site
#print axioms Fresh.Initialization.sweep_bound
#print axioms Fresh.Initialization.cost
#print axioms Fresh.Initialization.sweep_exact
#print axioms Fresh.Initialization.exact_check
#print axioms Fresh.Initialization.ordered_at
#print axioms Fresh.Initialization.sorted_schedule
#print axioms Fresh.Initialization.ordered_iff
#print axioms Fresh.Initialization.agrees

namespace Fresh.Initialization.Tests
open Yulang.EvaluationOrder.Examples
#guard !(ordered forward []).1
#guard !(ordered valueCycle []).1
#guard (ordered laterLiteral []).1
#guard (ordered functionCycle [⟨3,.reference 1⟩,⟨0,.reference 0⟩]).1
def cycle : Yulang.FiniteReachability.Adj 3
  | 0 => [1,1]
  | 1 => [0,2]
  | _ => []
def init : Fin 3 → Nat
  | 2 => 5
  | _ => 0
#guard check cycle init [⟨5,[0]⟩,⟨7,[0,1]⟩] == (true,7)
#guard check cycle init [⟨4,[0]⟩,⟨7,[0,1]⟩] == (false,7)
end Fresh.Initialization.Tests

#print axioms Fresh.Interval.UnionFlow.Capture.load_cell
#print axioms Fresh.Interval.UnionFlow.Capture.checked
#print axioms Fresh.Interval.UnionFlow.Capture.cost
#print axioms Fresh.Interval.UnionFlow.Capture.ready_source
#print axioms Fresh.Interval.UnionFlow.Capture.prepare
#print axioms Fresh.Interval.UnionFlow.Capture.complete
#print axioms Fresh.Interval.UnionFlow.Capture.end_to_end

namespace Fresh.Interval.UnionFlow.Capture.Tests
-- The same private value is read twice at the bottom of a recursive call.
def sample (init : Expr) : Module := ⟨[0,1,2,3],fun
  | 0 => ⟨0,get 1 2 3⟩
  | 1 => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
      (.binary 7 .add (get 8 9 2) (get 10 11 2))
      (.call 12 1 (.binary 13 .sub (.read 3) (.lit 14 (.num 1))))⟩
  | 2 => ⟨15,init⟩
  | _ => ⟨20,.call 21 1 (.lit 22 (.num 2))⟩⟩

def num := sample (.binary 16 .add (.lit 17 (.num 20)) (.lit 18 (.num 1)))
def stop := sample (.abort 16 (.lit 17 (.text "stop")))
def loop := sample (.call 16 1 (.lit 17 (.num 0)))

def test (m : Module) (n : Nat) : Option Outcome := do
  let (p,_) ← prepare m 0 [2,3]
  let file ← Specialize.unpack p
  return startUp (loaded (Specialize.load file) n) 0 .empty [2,3]

#guard (prepare num 0 [2,3]).map Prod.snd == some [.int]
#guard test num 3 == some .timeout
#guard test num 4 == some (.ok (.num 42))
#guard test stop 1 == some (.abort "stop")
#guard (prepare num 0 [3,2]).isNone
#guard (prepare num 0 [2,2,3]).isNone
#guard (prepare num 2 [2,3]).isNone
#guard (prepare loop 0 [2,3]).isNone
#guard (prepare (sample (.lit 16 (.text "bad"))) 0 [2,3]).isNone
end Fresh.Interval.UnionFlow.Capture.Tests

namespace Fresh.Interval.UnionFlow.Captured.Tests

-- read precedes the list it closes over. The last initializer
-- invokes read before main consumes the saved result.
def layout : Layout := ⟨2,3,#[⟨2,2⟩]⟩

def exampleDefs (rhs : Expr) (key : Int) : Defs
  | 0 => ⟨0,Capture.get 1 2 4⟩
  | 1 => ⟨3,.call 4 5 (.read 3)⟩
  | 2 => ⟨5,rhs⟩
  | 3 => ⟨9,.lit 10 (.text "second")⟩
  | _ => ⟨11,.call 12 1 (.lit 13 (.num key))⟩

def values (key) := exampleDefs (.lit 6 (.num 7)) key

def run (key : Int) (n : Nat) :=
  (produce layout (values key)).file.bind (fun f => f.execute n)

#guard (compile layout (values 0)).map File.returns == some [.int,.str]
#guard (compile layout (values 0)).map (fun f => f.code.bodies.map Prod.fst) == some [0,1,2,3,4]
#guard run 0 1 == some .timeout
#guard run 0 2 == some (.ok (.num 7))
#guard run 1 2 == some (.ok (.text "second"))
#guard run (-1) 2 == some (.abort "index -1 out of bounds for length 2")
#guard run 2 2 == some (.abort "index 2 out of bounds for length 2")
#guard (compile layout (exampleDefs (.call 6 1 (.lit 7 (.num 0))) 1)).isNone
#guard (compile {layout with ranges := #[⟨2,3⟩]} (values 0)).isNone
#guard (compile {layout with ranges := #[⟨1,2⟩]} (values 0)).isNone
#guard (compile {layout with ranges := #[⟨2,4⟩]} (values 0)).isNone
#guard (compile layout (exampleDefs (.abort 6 (.lit 7 (.text "early"))) 1)).bind
  (fun f => f.execute 1) == some (.abort "early")
#guard (compile {layout with ranges := #[⟨2,0⟩]} (values 0)).bind
  (fun f => f.execute 2) == some (.abort "index 0 out of bounds for length 0")
end Fresh.Interval.UnionFlow.Captured.Tests

#print axioms Fresh.Interval.UnionFlow.Captured.Layout.checked
#print axioms Fresh.Interval.UnionFlow.Captured.reader_exact
#print axioms Fresh.Interval.UnionFlow.Captured.shared
#print axioms Fresh.Interval.UnionFlow.Captured.index_rule
#print axioms Fresh.Interval.UnionFlow.Captured.Rules.solution
#print axioms Fresh.Interval.UnionFlow.Captured.read_bound
#print axioms Fresh.Interval.UnionFlow.Captured.list_read
#print axioms Fresh.Interval.UnionFlow.Captured.route
#print axioms Fresh.Interval.UnionFlow.Captured.startup
#print axioms Fresh.Interval.UnionFlow.Captured.compile
#print axioms Fresh.Interval.UnionFlow.Captured.typing_exact
#print axioms Fresh.Interval.UnionFlow.Captured.end_to_end
#print axioms Fresh.Interval.UnionFlow.Captured.storage
#print axioms Fresh.Interval.UnionFlow.Captured.reader_cost
#print axioms Fresh.Interval.UnionFlow.Captured.measured
#print axioms Fresh.Interval.UnionFlow.Captured.verified

namespace Fresh.Interval.UnionFlow.Returns.Cells.Tests
open _root_.Fresh.Interval.UnionFlow.Capture (addr)

-- Root calls a recursive consumer. A later initializer saves the
-- result of the first by reading the cell, without an extra call.
def sample (flag : Bool) (read : Heads.Raw) : Heads.Source where
  names := List.range 6
  catalog := fun _ => ⟨1,#[0,1]⟩
  defs
    | 0 => ⟨0,.jump 1 1 (.lit 2 (.num 1))⟩
    | 1 => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
      (.cases 7 0 #[2,3] read) (.jump 8 1 (.binary 9 .sub (.read 3) (.lit 10 (.num 1))))⟩
    | 2 => ⟨11,.scalar (.lit 12 (.num 0))⟩
    | 3 => ⟨13,.scalar (.binary 14 .add (.read 13) (.read 13))⟩
    | 4 => ⟨15,.branch 16 (.lit 18 (.bit flag))
      (.make 19 0 1 (some (.lit 21 (.num 21)))) (.make 22 0 0 none)⟩
    | _ => ⟨24,get 25 27 4⟩

def program flag := sample flag (get 28 30 5)

def observe (flag : Bool) (n : Nat) := (compile (program flag) [4,5]).map fun file =>
  startup (loaded (load file) n) 0 (.bit false) .empty [4,5]

#guard observe true 3 == some .timeout
#guard observe true 4 == some (.ok (.scalar (.num 42)))
#guard observe false 4 == some (.ok (.scalar (.num 0)))
#guard (compile (program true) [4,5]).map (fun file =>
  (file.map Prod.fst).filter (· ≥ addr 4 - 1)) == some [addr 4,addr 5]
#guard (compile (program true) [5,4]).isNone
#guard (compile (program true) [4,4,5]).isNone
#guard (compile (sample true (.jump 28 5 (.lit 30 (.num 0)))) [4,5]).isNone
#guard (compile (sample true (.jump 28 5 (.lit 30 (.bit true)))) [4,5]).isNone
end Fresh.Interval.UnionFlow.Returns.Cells.Tests

#print axioms Fresh.Interval.UnionFlow.Returns.Cells.load_cell
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.dispatch_cell
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.safe
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.ready_source
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.sequence_match
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.pruned
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.startup_eq
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.reduced
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.compile
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.complete
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.principal
#print axioms Fresh.Interval.UnionFlow.Returns.Cells.end_to_end

namespace Fresh.Effect.Branch.Reply.Tests

-- The first branch consumes the Boolean response of the computation.
-- Only its false path re-enters the same saved continuation.
def search : Reply 0 := .test (.resume 0) (.lit (.bit true)) (.resume 1)
def request : Term 0 := .send (raw ⟨0,0⟩) true
def ask : Term 0 := .casesOf (.isZero request)
  (arms (.lit (.bit false)) (.lit (.bit true)))
def attempt : Term 0 := .handle ask root (.only [0])
  (.cons ⟨0,0⟩ none (lower id search) none .nil) .nil
def closed : Term 0 := .handle attempt root (.only [0])
  (.cons ⟨0,0⟩ none (.lit (.bit false)) none .nil) .nil

#guard (attempt.infer {}).isSome
#guard (attempt.infer {}).any (fun s => !s.row.isEmpty)
#guard (closed.infer {}).any (fun s => s.row.isEmpty)
#guard (lower id search).infer {cont := [⟨[.int ()],[]⟩]} |>.isNone
#guard ((lower id (.apply (.lit (.bit true))) : Term 0).infer {cont := [⟨booleans,[]⟩]}).isNone

def observe (e : Term 0) := match Machine.run 128 (Machine.start (Machine.emit e)) with
  | some (.ret v) => v
  | _ => none
#guard observe closed == some (.bit true)
#guard observe (.bind (.lit (.int 9)) (lower id
  (.test (.lit (.bit false)) (.lit (.int 0)) (.var 0)))) == some (.int 9)

end Fresh.Effect.Branch.Reply.Tests

#print axioms Fresh.Effect.Branch.Reply.evaluation
#print axioms Fresh.Effect.Branch.Reply.exact
#print axioms Fresh.Effect.Branch.Reply.safe
#print axioms Fresh.Effect.Branch.Reply.size
#print axioms Fresh.Effect.Branch.Reply.executes
#print axioms Fresh.Effect.Branch.Reply.shallow
#print axioms Fresh.Effect.Branch.Reply.retry
#print axioms Fresh.Condition.needed
#print axioms Fresh.Condition.correct
#print axioms Fresh.Condition.bounded
#print axioms Fresh.Condition.branch_row
#print axioms Fresh.Condition.lazy_row
#print axioms Fresh.Condition.short
#print axioms Fresh.Condition.next
#print axioms Fresh.Condition.empty_any_or
#print axioms Fresh.Condition.empty_all_and
#print axioms Fresh.Condition.no_capture

namespace Fresh.Condition.Tests
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects

def ext : Signature Nat := ⟨fun _ => Bool,fun _ => Bool⟩
def choices : Expr 0 ext Bool := (chooseAny ext [true,false]).map id
def row : Effects 0 Nat := [raw .disjoin,raw .finish]
def observe : Expr 0 ext Bool → Option Bool
  | .pure b => some b
  | _ => none

#guard observe (negate row choices) == some false
#guard observe (wrap row (choices.map (!·))) == some true
#guard observe (lazyInfix .or row row (finish ext false) (fun _ => choices)) == some true
#guard observe (lazyInfix .and row row (finish ext false) (fun _ => choices)) == some false
#guard !needs (E := Nat) (n := 1) [⟨.disjoin,fun _ => 1⟩,raw (.external 3)]
#guard needs (E := Nat) (n := 1) [⟨.disjoin,fun _ => -1⟩,raw .conjoin]
end Fresh.Condition.Tests

#print axioms Fresh.Condition.negate_row
#print axioms Fresh.Condition.de_morgan
#print axioms Fresh.Condition.double_negation
#print axioms Fresh.Condition.comparison

namespace Fresh.Effect.Branch.Method.Mixed.Tests

def ask : Key := ⟨0,0⟩
def methods (name : Nat) : Scope 0 :=
  ⟨name,fun _ _ => [],⟨[4],fun _ m => if m == 0 then some 2 else none⟩,
    fun _ m => some m,fun d =>
      [Body.mk (.only [0]) (.cons ask none (.lit (.int 42)) none .nil) .nil,
       Body.mk (.only [0]) (.cons ask none (.resume 0 0) none .nil) .nil,
       Body.mk (.only [0]) (.cons ask none (.lit (.bit false)) none .nil) .nil][d]?⟩

def catalog (ids : List Nat) : Catalog 0 :=
  ⟨(fun | .int _ => 7 | .bit _ => 8 | .tag .. => 9),
    fun r a => if r == 4 && a == 7 then ids else [],
    fun i => if i == 0 then 8 else 7,
    fun i m => if m != 2 then none else
      if i == 0 then some (.zero (.var 0)) else some (.var 0)⟩

def decode := Chain.dot (.start (.send (raw ask) true)) (methods 0)
def done := (decode.dot (methods 1)).dot (methods 2)

#guard ((decode.lower (catalog [0])).map fun p => p.summary.row.length) == some 1
#guard (decode.compile (catalog [0]) 64).isNone
#guard (done.lower (catalog [])).isNone
#guard (done.lower (catalog [1,0])).isNone
#guard (done.lower (catalog [0,1])).isNone
#guard ((done.compile (catalog [0]) 64).map fun a => a.eval) == some (.ok (.bit true))
#guard ((done.compile (catalog [1]) 64).map fun a => a.eval) == some (.ok (.num 0))
#guard (done.lower {catalog [0] with output := fun _ => 7}).isNone

def requiringBase (ids : List Nat) : Catalog 0 :=
  {catalog [0] with visible := fun r a =>
    if r == 5 && a == 7 then ids else (catalog [0]).visible r a}

#guard (done.compile ((catalog [0]).requiring [(5,4)]) 64).isSome
#guard (done.compile ((catalog [0]).requiring [(4,5)]) 64).isNone
#guard (done.compile ((requiringBase [1,2]).requiring [(4,5)]) 64).isNone
#guard (done.compile ((requiringBase [1]).requiring [(4,5),(5,6)]) 64).isNone
#guard ((done.compile ((requiringBase [1]).requiring [(4,5),(5,4)]) 64).map fun a => a.eval)
  == some (.ok (.bit true))

open Fresh.Interval.UnionFlow in
def mixedProgram (ids : List Nat) (fuel : Nat := 128) : Tail.Package 0 where
  names := [0,1]
  decl
    | 0 => ⟨0,.scalar (.call 1 1 (.lit 2 (.num 0)))⟩
    | _ => ⟨3,.producer 1 (.split 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
        (.leaf 7 (.send (raw ask) true)) (.jump 8 1 (.lit 9 (.num 0))))⟩
  steps _ := [.dot (methods 0),.dot (methods 1),.dot (methods 2)]
  roles := ⟨requiringBase ids,[(4,5)]⟩
  fuel := fuel

open Fresh.Interval.UnionFlow in
def observed (ids : List Nat) (fuel : Nat) :=
  (mixedProgram ids fuel).compile.image.map fun im =>
    Specialize.drive (Specialize.load im) 5 (Specialize.key 0 .bool) (.bit false)

#guard (mixedProgram []).compile.packed.isNone
#guard (mixedProgram [1,2]).compile.packed.isNone
#guard observed [1] 1 == some .timeout
#guard observed [1] 128 == some (.ok (.bit true))
#guard ((mixedProgram [1]).withHeads (fun _ => ⟨0,#[]⟩)).isSome
#guard ((mixedProgram []).withHeads (fun _ => ⟨0,#[]⟩)).isNone

end Fresh.Effect.Branch.Method.Mixed.Tests

#print axioms Fresh.Interval.UnionFlow.ActionInput.exact
#print axioms Fresh.Interval.UnionFlow.ActionInput.expansion
#print axioms Fresh.Interval.UnionFlow.Tail.local_plan
#print axioms Fresh.Interval.UnionFlow.Tail.local_iff
#print axioms Fresh.Interval.UnionFlow.Tail.local_closed
#print axioms Fresh.Interval.UnionFlow.Tail.local_emits
#print axioms Fresh.Interval.UnionFlow.ActionInput.resolved
#print axioms Fresh.Interval.UnionFlow.Action.evidence
#print axioms Fresh.Interval.UnionFlow.Typed.effects
#print axioms Fresh.Interval.UnionFlow.Module.effects
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Raw.effects
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.effects

namespace Fresh.Interval.UnionFlow.TailTests
open Fresh.Effect.Branch.Method.Mixed.Tests (ask methods requiringBase)

def localChoice (ids : List Nat) :=
  Tail.action 128 ⟨requiringBase ids,[(4,5)]⟩ (.send (Fresh.Effect.raw ask) true)
    [.dot (methods 0),.dot (methods 1),.dot (methods 2)]

def localResult (ids : List Nat) : Returns.Heads.Source where
  names := [0]
  defs _ := ⟨0,.make 1 0 1 (some (.action 3 (localChoice ids)))⟩
  catalog _ := ⟨1,#[0,1]⟩

#guard (localChoice []).infer.isNone
#guard (localChoice [1,2]).infer.isNone
#guard (localChoice [1]).eval == .ok (.bit true)
#guard (localResult []).compile.isNone
#guard (localResult [1,2]).compile.isNone
#guard ((localResult [1]).compile.map fun file =>
    Returns.drive (Returns.load file) 4 0 (.bit false)) == some (.ok (.tagged 0 1 (.bit true)))

end Fresh.Interval.UnionFlow.TailTests

namespace Fresh.Interval.UnionFlow.ProgramTests
open Fresh.Effect.Branch.Method.Mixed.Tests (ask methods requiringBase)

def recursive (ids : List Nat) (root : Nat := 1) : Returns.Program 0 where
  names := [0,1,2]
  decl
    | 0 => ⟨0,.value (.jump 1 2 (.lit 3 (.num 2)))⟩
    | 1 => ⟨4,.tail (.producer root (.split 5 (.binary 6 .eq (.read 4) (.lit 7 (.num 0)))
        (.leaf 8 (.send (Fresh.Effect.raw ask) true))
        (.jump 9 1 (.binary 10 .sub (.read 4) (.lit 11 (.num 1))))))⟩
    | _ => ⟨12,.value (.make 13 0 1 (some (.call 15 1 (.read 12))))⟩
  catalog _ := ⟨1,#[0,1]⟩
  steps _ := [.dot (methods 0),.dot (methods 1),.dot (methods 2)]
  roles := ⟨requiringBase ids,[(4,5)]⟩
  fuel := 128

#guard (recursive []).compile.isNone
#guard (recursive [1,2]).compile.isNone
#guard !(recursive [1] 2).ready
#guard ((recursive [1]).compile.map fun file =>
    Returns.drive (Returns.load file) 9 0 (.bit false)) == some (.ok (.tagged 0 1 (.bit true)))

def captured (ids : List Nat) : Returns.Program 0 :=
  { recursive ids with
    names := [0,1,2,3]
    decl := fun
      | 0 => ⟨0,.value (.jump 1 2 (.lit 3 (.bit false)))⟩
      | 1 => (recursive ids).decl 1
      | 2 => ⟨12,.value (Returns.Cells.get 13 15 3)⟩
      | _ => ⟨16,.value (.make 17 0 1 (some (.call 19 1 (.lit 20 (.num 2)))))⟩ }

def start (fuel : Nat) :=
  ({captured [1] with fuel} : Returns.Program 0).boot [3] |>.map fun file =>
    Returns.Cells.startup (Returns.Cells.loaded (Returns.load file) 9) 0 (.bit false) .empty [3]

#guard ((captured []).boot [3]).isNone
#guard ((captured [1,2]).boot [3]).isNone
#guard ((captured [1]).boot [3,3]).isNone
#guard start 1 == some .timeout
#guard start 128 == some (.ok (.tagged 0 1 (.bit true)))

-- The captured payload at 19 is the Bool returned by the recursive
-- producer after the role and handler chain. Slot 20 holds its Int
-- argument. The two uses of role 7 become related via the 4 → 5 edge.
def constrained (ids : List Nat) (shared : Bool) (name : Nat) : Returns.Program 0 :=
  {captured ids with occurrences := some ⟨fun i => if i == 3 then [0,1,2,3] else [],fun
    | 0 => ⟨4,[{center := 82,upper := [81]}],[(0,{center := 19})]⟩
    | 1 => ⟨5,[{center := 83,upper := [if shared then 81 else 84]}],[(0,{center := 20})]⟩
    | 2 => ⟨7,[{center := 82}],[(0,{center := 19})]⟩
    | _ => ⟨7,[{center := 83}],[(name,{center := 20})]⟩⟩}

#guard ((constrained [1] false 0).boot [3]).isSome
#guard (constrained [1] true 0).compile.isNone
#guard ((constrained [1] true 0).boot [3]).isNone
#guard ((constrained [1,2] true 1).boot [3]).isNone
#guard ((constrained [1] true 1).compile.bind fun file =>
    (Returns.load file).read (Specialize.key 3 .str)).isSome
#guard ((constrained [1] true 1).boot [3] |>.map fun file =>
    ((Returns.load file).read (Specialize.key 3 .str)).isNone &&
    Returns.Cells.startup (Returns.Cells.loaded (Returns.load file) 9) 0 (.bit false) .empty [3]
      == .ok (.tagged 0 1 (.bit true))) == some true

end Fresh.Interval.UnionFlow.ProgramTests

namespace Fresh.Interval.UnionFlow.Returns.DemandTests

-- One operand of the addition is forced to int, while the first
-- function may otherwise return its argument at any scalar type.
def caller (cycle : Bool) : Program 0 where
  names := [0,1]
  catalog _ := ⟨0,#[]⟩
  steps _ := []
  fuel := 0
  decl
    | 0 => ⟨0,.value (.branch 1 (.lit 2 (.bit true)) (.read 0) (.jump 3 1 (.read 0)))⟩
    | _ => ⟨4,.value (.branch 5 (.lit 6 (.bit true))
        (.scalar (.binary 7 .add (.lit 8 (.num 1)) (.lit 9 (.num 0))))
        (if cycle then .jump 10 0 (.read 4) else .scalar (.lit 10 (.num 0))))⟩

def names (cycle : Bool) (upper field : Nat) : Program 0 :=
  {caller cycle with occurrences := some ⟨fun i => [i],fun
    | 0 => ⟨5,[{center := 11,upper := [13]}],[(0,{center := 0})]⟩
    | _ => ⟨5,[{center := 12,upper := [upper]}],[(field,{center := 8})]⟩⟩}

def accepts (p : Program 0) (k : Base) :=
  (p.compile.bind fun file => (load file).read (Specialize.key 0 k)).isSome

#guard accepts (names true 13 0) .int
#guard !accepts (names true 13 0) .bool
#guard accepts (names false 13 0) .bool
#guard accepts (names true 14 0) .bool
#guard accepts (names true 13 1) .bool
#guard !accepts {names true 13 0 with names := [1,0]} .str

def inherited (g : Components.Graph) : Program 0 :=
  {caller true with roles := {needs := g}, occurrences := some ⟨fun i => [i],fun
    | 0 => ⟨5,[{center := 0,upper := [11]}],[(0,{center := 2})]⟩
    | _ => ⟨6,[{center := 8,upper := [11]}],[(0,{center := 9})]⟩⟩}

#guard accepts (inherited []) .str
#guard !accepts (inherited [(5,7),(7,6)]) .str
#guard accepts (inherited [(5,7),(7,6)]) .int

-- The same variable is only a term endpoint here, not a witness.
def terms : Program 0 :=
  {caller true with occurrences := some ⟨fun i => [i],fun
    | 0 => ⟨5,[{center := 11,upperTerms := [13]}],[(0,{center := 2})]⟩
    | _ => ⟨5,[{center := 12,upperTerms := [13]}],[(0,{center := 8})]⟩⟩}

#guard terms.compile.isSome
#guard ({terms with occurrences := some ⟨fun i => [i],fun
    | 0 => ⟨5,[],[(0,{center := 2})]⟩
    | _ => ⟨5,[],[(0,{center := 8})]⟩⟩} : Program 0).compile.isNone

-- Both final outputs are linked only after the two earlier pairs merge.
def pipeline (seed : Bool) : Program 0 :=
  {caller true with occurrences := some ⟨fun i => [i,2+i,4+i],fun j =>
    let k := j / 2
    let side := j % 2
    let arg := if k == 0 then (if seed then 20 else 30+side) else 20+2*k+side
    let out := if k == 2 then (if side == 0 then 0 else 8) else 22+2*k+side
    ⟨k,[{center := arg}],[(0,{center := out})]⟩⟩}

#guard accepts (pipeline false) .str
#guard accepts (pipeline true) .int
#guard !accepts (pipeline true) .str
#guard !accepts {pipeline true with names := [1,0]} .bool

end Fresh.Interval.UnionFlow.Returns.DemandTests

#print axioms Fresh.RoleDemand.Scope.graph_exact
#print axioms Fresh.RoleDemand.Scope.graph_bound
#print axioms Fresh.RoleDemand.Scope.congr
#print axioms Fresh.Interval.UnionFlow.Returns.role_work
#print axioms Fresh.Interval.UnionFlow.Returns.Program.unified
#print axioms Fresh.Interval.UnionFlow.Returns.Program.prune
#print axioms Fresh.Interval.UnionFlow.Returns.Program.eligible
#print axioms Fresh.Interval.UnionFlow.Returns.Program.linked
#print axioms Fresh.Interval.UnionFlow.Returns.Program.end_to_end
#print axioms Fresh.Interval.UnionFlow.Returns.Program.simulation
#print axioms Fresh.Interval.UnionFlow.Returns.Program.solution_iff
#print axioms Fresh.Interval.UnionFlow.Returns.Program.shared
#print axioms Fresh.Interval.UnionFlow.Returns.Program.together
#print axioms Fresh.Interval.UnionFlow.Returns.Program.budget
#print axioms Fresh.Interval.UnionFlow.Tail.Package.compile_program
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.compile_program
#print axioms Fresh.Interval.UnionFlow.Returns.Heads.Source.boot_program
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.completeAt_exact
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.blocked_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.reverse_exact
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.reverse_work
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.indexed_eq
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.unique_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.find_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.pick_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.lower_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.compile_iff
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.compile_congr

#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.find_exact
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.agrees
#print axioms Fresh.Effect.Branch.Method.Mixed.Catalog.ambiguous
#print axioms Fresh.Effect.Branch.Method.Mixed.pick_exact
#print axioms Fresh.Effect.Branch.Method.Mixed.no_fallback
#print axioms Fresh.Effect.Branch.Method.Mixed.Pick.forward
#print axioms Fresh.Effect.Branch.Method.Mixed.Pick.continuation
#print axioms Fresh.Effect.Branch.Method.Mixed.Pick.size
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.exact
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.compile_exact
#print axioms Fresh.Effect.Branch.Method.Mixed.Chain.end_to_end

namespace Fresh.RoleDemand.Tests
def mul (x y : List Nat) (i : Nat) : Demand :=
  {role := 0,inputs := [{center := i+20,upper := x},{center := i+50,upper := y}],
   outputs := [(1,{center := i+70})]}

def ds : Table
  | 0 => mul [1,2] [3] 0
  | 1 => mul [2,4] [3,5] 1
  | 2 => mul [1] [5] 2
  | 3 => mul [2] [7] 3
  | i => {mul [1,2] [3] i with role := 1}

def sites := expand [] ds [0,1,2,3,4]
#guard members ds sites (0,0) == [(0,0),(1,0),(2,0)]
#guard members ds sites (3,0) == [(3,0)]
#guard (requests ds sites (0,0) 1).map Bounds.center == [70,71,72]
#guard members ds (expand [(1,0)] ds [4,0,3]) (0,0) == [(4,0),(0,0)]
#guard (requests ds (expand [(1,0)] ds [4,0]) (0,0) 1).map Bounds.center == [70]
#guard members ds (expand [(1,0)] ds [4,0]) (4,1) == [(4,1)]
#guard (expand [(1,2),(2,0),(0,1)] ds [4]).length == 3
#guard (group (series 5) [(0,5),(1,5),(2,5)]).merges == 2

def independent (i : Nat) : Demand :=
  {role := 8,inputs := [{center := i, upperTerms := [7]}],outputs := [(0,{center := 10})]}
#guard (group independent [(0,8),(1,8)]).merges == 0
#guard (group (fun _ => {role := 8,inputs := []}) [(0,8),(1,8)]).merges == 1

-- Without the seed the last role would have to justify the first merge.
def loop (seed : Bool) : Table := fun i =>
  let k := i / 2
  let side := i % 2
  let arg := if k == 0 then (if seed then 0 else 6+side) else 2*k+side
  ⟨k,[{center := arg}],[(0,{center := 2*(k+1)+side})]⟩

def stages := (List.range 6).map fun i => (i,i/2)
#guard members (loop true) stages (4,2) == [(4,2),(5,2)]
#guard members (loop true) stages.reverse (4,2) == [(5,2),(4,2)]
#guard (group (loop false) stages).merges == 0
end Fresh.RoleDemand.Tests

#print axioms Fresh.RoleDemand.ties_mono
#print axioms Fresh.RoleDemand.Scope.related
#print axioms Fresh.RoleDemand.associated
#print axioms Fresh.RoleDemand.Scope.reopen_exact
#print axioms Fresh.RoleDemand.Scope.reopen_graph
#print axioms Fresh.RoleDemand.Scope.reopen_order

#print axioms Fresh.RoleDemand.inherited
#print axioms Fresh.RoleDemand.exact
#print axioms Fresh.RoleDemand.order
#print axioms Fresh.RoleDemand.bound
#print axioms Fresh.RoleDemand.same_role
#print axioms Fresh.RoleDemand.shared
#print axioms Fresh.RoleDemand.origins
#print axioms Fresh.RoleDemand.output_exact
#print axioms Fresh.RoleDemand.edges_exact
#print axioms Fresh.RoleDemand.cross
#print axioms Fresh.RoleDemand.edge_count
#print axioms Fresh.RoleDemand.chain
#print axioms Fresh.RoleDemand.project

namespace Fresh.Interval.UnionFlow.NumericTests
open Returns

#print axioms Base.absorbs
#print axioms Number.nearest
#print axioms Number.overflow
#print axioms Number.decimal_exact
#print axioms Number.divide_zero
#print axioms cast_exact
#print axioms Entry.closed
#print axioms Program.primitive

def run (e : Expr) : Option Result := do
  let m : Heads.Source := ⟨[0],fun _ => ⟨0,.scalar e⟩,fun _ => ⟨0,#[]⟩,{}⟩
  let file ← m.asProgram.compile
  return Returns.drive (load file) 1 0 (.bit false)

def quotient (i j : Int) : Expr := .binary 1 .div (.lit 2 (.num i)) (.lit 3 (.num j))
def half := Number.fraction 1 2 (by decide)
def realHalf := Number.toFloat half

#guard canonical [.int,.float,.str,.rat] == [.float,.str]
#guard Number.decimal ⟨false,1,309⟩ == none
#guard (Yulang.Binary64.toWord realHalf).val == 0x3fe0000000000000
#guard run (quotient 2 4) == some (.ok (.scalar (.rat half)))
#guard run (quotient 1 0) == some (.abort "division by zero")
#guard run (.ascribe 4 [.float] (quotient 1 2)) == some (.ok (.scalar (.float realHalf)))
#guard (run (.ascribe 4 [.rat] (.lit 1 (.float realHalf)))).isNone
#guard run (.binary 4 (.real .div) (.lit 5 (.num (-1))) (.lit 6 (.num 0))) ==
  some (.ok (.scalar (.float (Yulang.Binary64.infinity true))))
#guard run (.binary 4 (.rational .div) (quotient 1 2) (.lit 5 (.num 0))) ==
  some (.abort "division by zero")

end Fresh.Interval.UnionFlow.NumericTests

namespace Fresh.Interval.UnionFlow.NumericTests

#print axioms Precision.choice
#print axioms Precision.least
#print axioms Precision.order_independent
#print axioms Precision.exact_selection
#print axioms Precision.Selected.reuse
#print axioms Precision.end_to_end

def precisionDemo : Module := ⟨[0,1],fun
  | 0 => ⟨0,.call 1 1 (.lit 2 (.num 2))⟩
  | _ => ⟨3,.branch 4 (.binary 5 .eq (.read 3) (.lit 6 (.num 0)))
    (.lit 7 (.float realHalf))
    (.binary 8 .add (.call 9 1 (.binary 10 .sub (.read 3) (.lit 11 (.num 1))))
      (.lit 12 (.num 1)))⟩⟩

def evaluate (m : Module) :=
  (Precision.compile m).1.map fun file =>
    Specialize.drive (Specialize.load file) 5 (Specialize.key 0 .bool) (.bit false)

#guard evaluate precisionDemo ==
  some (.ok (.float (Number.toFloat (Number.fraction 5 2 (by decide)))))
#guard evaluate {precisionDemo with names := [1,0]} == evaluate precisionDemo
#guard evaluate ⟨[0],fun _ => ⟨0,.binary 4 .mul (quotient 1 2) (.lit 5 (.num 2))⟩⟩ ==
  some (.ok (.rat (Rat.ofInt 1)))
#guard (evaluate ⟨[0],fun _ => ⟨0,.binary 4 .add (quotient 1 2) (.lit 5 (.text "x"))⟩⟩).isNone

end Fresh.Interval.UnionFlow.NumericTests

namespace Fresh.Interval.Numeric.Tests
open Refine
#print axioms complete
#print axioms sound
#print axioms prepare_eq
#print axioms memo_complete
#print axioms memo_sound
#print axioms expansion

def cmp (a b : I) (inv := false) := (solve (fun _ => inv) [(a,b)]).isSome
#guard cmp (.atom .int) (.atom .rat)
#guard !cmp (.atom .float) (.atom .rat)
#guard cmp (.arr (.atom .float) (.atom .int)) (.arr (.atom .rat) (.atom .rat))
#guard !cmp (.arr (.atom .int) .any) (.arr (.atom .float) .any)
#guard cmp (.field "" (.atom .int)) (.field "" (.atom .float))
#guard !cmp (.field "" (.atom .int)) (.field "" (.atom .float)) true
#guard (prepare (fun _ => false) [(.atom .int,.hole 0),(.hole 0,.atom .rat)]).isSome
#guard !(memo (fun _ => false) [(.atom .float,.hole 0),(.hole 0,.atom .int)]).isSome
end Fresh.Interval.Numeric.Tests

namespace Fresh.Interval.UnionFlow.Returns.Cells
#print axioms script
#print axioms erase_trace
#print axioms trace_prefix
#guard trace (fun _ i _ => if i == 2 then .abort "stop" else .ok (.scalar (.bit true)))
  0 (.bit false) .empty [1,2,3] == ([(1,.scalar (.bit true))],.abort "stop")
end Fresh.Interval.UnionFlow.Returns.Cells

namespace Fresh.ControlCode
#print axioms repeat_size
#print axioms closed
private def leaveOuter : Stmt Unit Unit := .repeat (.scope 2 (.leave 1))
#guard ready [] (.scope 1 leaveOuter)
#guard !ready [] leaveOuter
#guard !ready [] (.cond () (.scope 1 leaveOuter) leaveOuter)
#guard (emit 0 (fun _ => 0) (.scope 1 leaveOuter)).length == 2
end Fresh.ControlCode

namespace Fresh.Interval.UnionFlow.Specialize.Frame
#print axioms enter_eq
#print axioms same
#print axioms chain
#print axioms compiled
example (f s i v) : enter f s (.call i .ret) [v] = .jump i v := rfl
example (f s i) :
    enter f s (.test (.load 0 (.call i .ret)) .stop .ret) [.bit true] = .jump i (s 0) := rfl
end Fresh.Interval.UnionFlow.Specialize.Frame

namespace Fresh.Interval.UnionFlow.Again
#print axioms Test.miss
#print axioms Tree.check
#print axioms Tree.result
#print axioms Tree.size
#print axioms Source.end_to_end
private def sum : Source where
  names := [7]
  decl := fun _ => ⟨0,.arm 1 (.plain (.binary 2 .eq (.read 0) (.lit 3 (.num 0))))
    (.term (.lit 4 (.num 0)))
    (.binary 5 .add (.term (.read 0))
      (.again 6 (.term (.binary 7 .sub (.read 0) (.lit 8 (.num 1))))))⟩
#guard (sum.compile.entry 7 .int).map (·.returns) == some [.int]
#guard (sum.compile.entry 7 .bool).isNone
#guard sum.execute 11 7 (.num 10) == .ok (.num 55)
#guard sum.execute 10 7 (.num 10) == .timeout
#guard (sum.compile.image.map fun image =>
  Specialize.Frame.runImage (Specialize.load image) 11 (Specialize.key 7 .int) (.num 10)) ==
    some (.ok (.num 55))
end Fresh.Interval.UnionFlow.Again

namespace Fresh.Interval.UnionFlow.Again.Integer
#print axioms Fresh.IntegerCoverage.exact_coverage
#print axioms Fresh.IntegerCoverage.bound
#print axioms Fresh.MergeWork.comparisons
#print axioms Fresh.IntegerCoverage.cost
#print axioms Program.checked
#print axioms Program.compile_cost
#print axioms integer_input
#print axioms no_fallthrough
#print axioms Program.complete
#print axioms Program.execute
private def below : Arm :=
  ⟨1,⟨none,some 0⟩,none,.term (.lit 15 (.num 0))⟩
private def step : Arm :=
  ⟨16,⟨some 1,none⟩,none,.again 30 (.term (.binary 31 .sub (.read 0) (.lit 32 (.num 1))))⟩
#guard exhaustive [step,below]
#guard !exhaustive [{step with guard := some (.lit 33 (.bit true))},below]
#guard !exhaustive [below,{step with span := ⟨some 2,none⟩}]
private def count : Program := ⟨[1],fun _ => ⟨0,34,[step,below]⟩⟩
#guard count.inspectRows [1] == (true,10)
#guard Fresh.MergeWork.measure (fun a b : Nat => decide (a ≤ b)) [2,1,1] == ([1,1,2],3)
private def missing : Program :=
  ⟨[1,2],fun i => ⟨0,34,if i == 1 then [below] else [step,below]⟩⟩
#guard missing.inspectRows [1,2] == (false,5)
#guard missing.counted.1.isNone
#guard (count.compile.bind fun r => r.image.map fun image =>
  Specialize.Frame.runImage (Specialize.load image) 5 (Specialize.key 1 .int) (.num 4)) ==
    some (.ok (.num 0))
end Fresh.Interval.UnionFlow.Again.Integer
