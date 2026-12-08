import Yulang.I144FiniteGroundControlsC694
open Yulang.I144 C693 C694
#print axioms Envelope.direction_hull
#print axioms Envelope.all_local_typings
#print axioms Envelope.abstract_handler_sound
#print axioms Envelope.Controls.linked_concrete
#print axioms Envelope.Controls.linked_abstract_impossible
#print axioms Envelope.Controls.invariant_positive_at_all
#print axioms Envelope.Controls.no_concrete_dominates_envelope
#print axioms Envelope.universalProbe
#print axioms Envelope.positive_at_each_assignment
#print axioms Envelope.Controls.tied_miss_for_every_credit
#print axioms ProjectionPath.follow_append
#print axioms ProjectionPath.Walk.least
#print axioms ProjectionPath.rooted_least
#print axioms Projected.term_transport
#print axioms Projected.fromReadout
#print axioms Projected.quoted_exact
#print axioms Projected.Controls.recombining_has_no_representative
#print axioms ArmProbe.total_credit
#print axioms TwoEndpoints.finite_pair_union
#print axioms TwoEndpoints.pair_union_factor
#print axioms TwoEndpoints.opposite_endpoints
#print axioms FiniteCover.both_shapes_are_enough
#print axioms FiniteCover.all_from_type_shapes
#print axioms FiniteCover.rawCover
#print axioms FiniteCover.recombinedCover
#print axioms FiniteCover.handler_common_target
#print axioms FiniteCover.sampleHandler
#print axioms ProductCover.join_pair
#print axioms ProductCover.Tree.peak_below_samples
#print axioms ProductCover.Tree.finite_cover
#print axioms ProductCover.quoteProduct
#print axioms ProductCover.quoted_cover
#print axioms ProductCover.OutputView.meaning
#print axioms ProductCover.makeCover
#print axioms FinitePolicy.chooseWith_covered
#print axioms FinitePolicy.coversWith
#print axioms FinitePreview.prepare_covered
#print axioms FinitePreview.actual_preview_principal
#print axioms FinitePreview.actual_preview_exact
#print axioms FinitePreview.unsupported_no_shortcut
#print axioms FinitePreview.Controls.invariant_gives_exact_scheme
#print axioms FinitePreview.Controls.combined_gives_exact_scheme
#print axioms FinitePreview.Controls.unsplit_typable
open FinitePreview.Controls
def samplesFor694 (e : Yulang.I141.C675.Resolved 1) :=
  ((FinitePreview.decideCover (table := RepresentativeObstruction.table) RepresentativeObstruction.decl e).map
    (fun c => c.count+1)).getD 0
#guard samplesFor694 RepresentativeObstruction.body == 2
#guard samplesFor694 Projected.Controls.recombine == 2
#guard (FinitePreview.preview (n := 1) invariant).isSome
#guard (FinitePreview.preview (n := 1) combined).isSome
#guard (FinitePreview.preview (n := 1) firstOnly).isSome
#guard (FinitePreview.preview (n := 1) secondOnly).isSome
#guard !(FinitePreview.preview (n := 1) unsplitInput).isSome
#guard ArmProbe.Controls.invariant.2.any (fun p => p.1 == .envelope)
#guard ArmProbe.Controls.projection.2.any (fun p => p.1 == .representative)
#guard ArmProbe.Controls.relay.2.any (fun p => p.1 == .representative)
#guard Envelope.Controls.invariantResult.2.isSome
#guard Envelope.Controls.tiedResult.2.isNone
