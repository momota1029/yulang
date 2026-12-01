import Yulang.GeneralDeclarativeI65I74G16Retention530
import Yulang.GeneralDeclarativeI65I74G15SignedPreflight529

/-! Exact successor and report for G16. Keep one focused module so that old source imports are checked only once. -/


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open CommonNominalFullCarrier (Ty Equivalent subtype_trans)
open CommonRoleOutermostResolver (Tree)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem eventRow)
open StructuralWhere428 (namedTraceWrites428 namedForestWrites428)
open WhereAssociated432 (ActualForestTraceAt432 ActualWhereTraceAt432)

def eventRows530 {s : State} {q : Request} (e : Event s q) : List (RetainedEquation s) :=
  List.ofFn (eventRow e)

theorem event_rows_encode_to_the_exact_original_event_writes530 {s : State} {q : Request} (e : Event s q) :
    (eventRows530 e).map rowWrite530 = Check408.encodedEventWrites e := by
  simp only [eventRows530,List.map_ofFn]
  rfl

/-- This is the only actual successor write list. A handoff reference
cannot add or duplicate rows. The old source order is authoritative;
support traces do not write into this diagnostic. -/
noncomputable def traceRows530 {R : SourcePrimitives} {s q t o}
    (trace : SourceTrace R s q t o) : List (RetainedEquation s) :=
  SourceTrace.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ _ => List (RetainedEquation s))
    (motive_2 := fun _ _ _ => List (RetainedEquation s))
    (motive_3 := fun _ _ => Unit)
    (fun _ => []) (fun _ _ _ _ _ => [])
    (fun e _ _ _ _ _ kids => eventRows530 e ++ kids)
    [] (fun _ _ a b => a ++ b) () (fun _ _ _ _ _ _ => ()) trace

noncomputable def forestRows530 {R : SourcePrimitives} {s qs ts}
    (forest : WhereForest R s qs ts) : List (RetainedEquation s) :=
  WhereForest.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ _ => List (RetainedEquation s))
    (motive_2 := fun _ _ _ => List (RetainedEquation s))
    (motive_3 := fun _ _ => Unit)
    (fun _ => []) (fun _ _ _ _ _ => [])
    (fun e _ _ _ _ _ kids => eventRows530 e ++ kids)
    [] (fun _ _ a b => a ++ b) () (fun _ _ _ _ _ _ => ()) forest

theorem source_rows_encode_to_exact_original_DFS_writes530
    {R : SourcePrimitives} {s q t o} (trace : SourceTrace R s q t o) :
    (traceRows530 trace).map rowWrite530 = namedTraceWrites428 trace := by
  refine SourceTrace.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ tr => (traceRows530 tr).map rowWrite530 = namedTraceWrites428 tr)
    (motive_2 := fun _ _ kids => (forestRows530 kids).map rowWrite530 = namedForestWrites428 kids)
    (motive_3 := fun _ _ => True)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) ?_ rfl ?_ True.intro (fun _ _ _ _ _ _ => True.intro) trace
  · intro q needs trees e safe localRule support forest _ ih
    change (eventRows530 e ++ forestRows530 forest).map rowWrite530 =
      Check408.encodedEventWrites e ++ namedForestWrites428 forest
    rw [List.map_append,event_rows_encode_to_the_exact_original_event_writes530,ih]
  · intro q t event qs ts first rest ihFirst ihRest
    change (traceRows530 first ++ forestRows530 rest).map rowWrite530 =
      namedTraceWrites428 first ++ namedForestWrites428 rest
    rw [List.map_append,ihFirst,ihRest]

theorem selected_original_event_row_is_in_its_own_source_trace530
    {R : SourcePrimitives} {s q t e} (tr : SourceTrace R s q t (some e))
    (i : Fin q.demand.outputs.length) : eventRow e i ∈ traceRows530 tr := by
  cases tr with
  | selected e _ _ _ kids =>
    change eventRow e i ∈ eventRows530 e ++ forestRows530 kids
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem actual_where_child_row_is_in_its_exact_physical_forest530
    {R : SourcePrimitives} {s qs ts i q t e}
    {f : WhereForest R s qs ts} {tr : SourceTrace R s q t (some e)}
    (found : ActualForestTraceAt432 R s f i tr) (j : Fin q.demand.outputs.length) :
    eventRow e j ∈ forestRows530 f := by
  induction found with
  | here first rest =>
    exact List.mem_append_left _ (selected_original_event_row_is_in_its_own_source_trace530 first j)
  | there first hit ih => exact List.mem_append_right _ (ih j)

theorem actual_where_child_typed_row_is_in_the_original_report530
    {R : SourcePrimitives} {s pq pt pe q t e}
    {root : SourceTrace R s pq pt (some pe)} {tr : SourceTrace R s q t (some e)}
    {i : Nat} (found : ActualWhereTraceAt432 root i tr) (j : Fin q.demand.outputs.length) :
    eventRow e j ∈ traceRows530 root := by
  cases root with
  | selected pe _ _ _ forest =>
    exact List.mem_append_right _ (actual_where_child_row_is_in_its_exact_physical_forest530 found j)

theorem each_handoff_row_is_already_present_in_the_exact_original_report530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (r : OriginalRoute530 x) :
    r.source ∈ traceRows530 x.trace ∧ r.receiver ∈ traceRows530 x.trace := by
  cases r with
  | parent a u =>
    exact ⟨actual_where_child_typed_row_is_in_the_original_report530 a.actual _,
      selected_original_event_row_is_in_its_own_source_trace530 x.trace _⟩
  | sibling a u =>
    exact ⟨actual_where_child_typed_row_is_in_the_original_report530 a.actual _,
      actual_where_child_typed_row_is_in_the_original_report530 u.actual _⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (OutputBinder Equation)
open CommonNominalFullCarrier (Ty Equivalent subtype_trans)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem)

noncomputable def retainOriginalNamedWrites530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f) : FullState :=
  appendActualHandoff530 p.state (traceRows530 x.trace)

theorem all_handoff_rows_are_checked_in_the_exact_original_successor530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (r : OriginalRoute530 x) (m : Model) (fit : FitsFull (retainOriginalNamedWrites530 x) m) :
    r.source.Means m ∧ r.receiver.Means m := by
  have checks :=
    (all_and_only_original_and_new_row_obligations_after_append530 p.state (traceRows530 x.trace) m).mp fit
  have original := each_handoff_row_is_already_present_in_the_exact_original_report530 r
  exact ⟨checks.2 _ original.1,checks.2 _ original.2⟩

/-- From the exact same source writes, a sibling and the lexical
producer share one assignment. No postcondition becomes a prefit
requirement or a source-output selection criterion. -/
theorem exact_original_successor_agrees_on_both_actual_sibling_receipts530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} {a : OriginalProducer530 x binder body}
    (u : OriginalSiblingUse530 a) (m : Model) (fit : FitsFull (retainOriginalNamedWrites530 x) m) :
    ∃ v w : Ty,
      (a.event.outputs a.origin.outputIndex).receipt.actualEquation m = some (a.origin.output.target,v) ∧
      (u.event.outputs u.output).receipt.actualEquation m = some (a.origin.output.target,w) ∧
      Equivalent v w := by
  have pp := all_handoff_rows_are_checked_in_the_exact_original_successor530 (.sibling a u) m fit
  have localFit : FitsFull (appendActualHandoff530 ⟨p.old.state,p.state.retained⟩
      (routeRows530 [.sibling a u])) m := by
    have old := ((all_and_only_original_and_new_row_obligations_after_append530
      p.state (traceRows530 x.trace) m).mp fit).1
    apply (all_and_only_original_and_new_row_obligations_after_append530 ..).mpr
    refine ⟨old,?_⟩
    intro r member
    change r ∈ [(OriginalRoute530.sibling a u).source,(OriginalRoute530.sibling a u).receiver] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h
    · subst r; exact pp.1
    · subst r; exact pp.2
  exact actual_sibling_and_producer_agree_at_the_same_shared_target_after_append530
    u p.state.retained (rs := [.sibling a u]) (by simp) m localFit

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply522)
open StructuralWhere428 (namedTraceWrites428)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485 (PreElection485)
open OriginalElection524 (Seat524 ExactG10Winner524)
open OriginalDefault526 (SelectedOutputFrame526 readSelectedOutputFrame526
  selected_output_frame_reflects_original_complete_head_election526)

/-- The named boundary is finite and source-driven. The handoff tape is
distinct from actual diagnostic writes: a repeated reference to a
producer cannot append its row again or alter pre-existing state. -/
def G16Goal : Prop :=
  SourceSupply522 →
  ∀ (R : SourcePrimitives) (p : FullProblem) (s : SourceLedger502 p)
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (seat : Seat524)
    (f : SelectedOutputFrame526 read seat) (_ : ExactG10Winner524 read gate seat)
    (x : SameSourceWhere529 R p f.frame) (routes : List (OriginalRoute530 x)),
  ∃ (actual : List HandoffWire530) (check : List HandoffWire530 → Bool) (post : FullState),
    readSelectedOutputFrame526 read gate = some ⟨seat,f⟩ ∧
    Nonempty (SourceTrace R p.old.state p.old.root x.report.tree (some x.event)) ∧
    actual = routes.map OriginalRoute530.wire ∧
    (∀ offered, check offered = true ↔ offered = actual) ∧
    post = retainOriginalNamedWrites530 x ∧
    (traceRows530 x.trace).map rowWrite530 = namedTraceWrites428 x.trace ∧
    (∀ m, FitsFull post m ↔ FitsFull p.state m ∧ ∀ r ∈ traceRows530 x.trace, r.Means m) ∧
    (∀ r ∈ routes, ∀ m, FitsFull post m → r.source.Means m ∧ r.receiver.Means m)

theorem fixed_G16_goal_for_exact_original_associated_handoffs530 : G16Goal := by
  intro _ R p s read gate seat f win x routes
  let actual := routes.map OriginalRoute530.wire
  refine ⟨actual,checkHandoffTape530 actual,retainOriginalNamedWrites530 x,
    (selected_output_frame_reflects_original_complete_head_election526 read gate seat f).mpr win,
    ⟨x.trace⟩,rfl,fun offered => check_handoff_tape_reflects_exact_order_length_and_both_typed_rows530
      actual offered,rfl,source_rows_encode_to_exact_original_DFS_writes530 x.trace,?_,?_⟩
  · intro m
    exact all_and_only_original_and_new_row_obligations_after_append530 p.state (traceRows530 x.trace) m
  · intro r _ m fit
    exact all_handoff_rows_are_checked_in_the_exact_original_successor530 r m fit

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open OriginalWhere529
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524 (ExactG10Winner524)
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

abbrev RouteCatalogue530 (R : SourcePrimitives) {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) :=
  (w : ElectedWhereReport529 R read) → List (OriginalRoute530 w.source)

structure ElectedHandoffs530 (R : SourcePrimitives) {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) where
  source : ElectedWhereReport529 R read
  wire : List HandoffWire530
  post : FullState

noncomputable def collectHandoffs530 {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    {read : G09OriginalReader522 s} (routes : RouteCatalogue530 R read)
    (w : ElectedWhereReport529 R read) : ElectedHandoffs530 R read :=
  ⟨w,(routes w).map OriginalRoute530.wire,retainOriginalNamedWrites530 w.source⟩

noncomputable def prepareHandoffs530 {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (routes : RouteCatalogue530 R read) :
    Option (ElectedHandoffs530 R read) :=
  (prepareOriginalWhere529 read gate cat).map (collectHandoffs530 routes)

theorem G16_reads_only_the_old_elected_G15_source_and_its_exact_routes530
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (routes : RouteCatalogue530 R read)
    (h : ElectedHandoffs530 R read) :
    prepareHandoffs530 read gate cat routes = some h ↔
    ExactG10Winner524 read gate h.source.seat ∧ cat h.source.seat h.source.frame = some h.source.source ∧
    h.source.report = h.source.source.report ∧ h.wire = (routes h.source).map OriginalRoute530.wire ∧
    h.post = retainOriginalNamedWrites530 h.source.source := by
  constructor
  · intro made
    obtain ⟨w,first,same⟩ := Option.map_eq_some_iff.mp made
    cases same
    have old := (actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529
      read gate cat w).mp first
    exact ⟨old.1,old.2.1,old.2.2,rfl,rfl⟩
  · rintro ⟨seat,actual,diag,wire,post⟩
    have selected := (actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529
      read gate cat h.source).mpr ⟨seat,actual,diag⟩
    have exactH : collectHandoffs530 routes h.source = h := by
      rcases h with ⟨src,w,ps⟩
      change w = (routes src).map OriginalRoute530.wire at wire
      change ps = retainOriginalNamedWrites530 src.source at post
      cases wire
      cases post
      rfl
    simp [prepareHandoffs530,selected,exactH]

theorem raw_root_K2_prevents_all_G16_output_before_route_read530
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (routes : RouteCatalogue530 R read)
    (loop : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    prepareHandoffs530 read gate cat routes = none := by
  simp [prepareHandoffs530,raw_root_K2_prevents_G15_synthesis_before_looking_at_any_child_or_support529
    read gate cat loop]

theorem actual_signed_open_return_prevents_any_G16_handoff_before_route_read530
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val)
    (cat : WhereCatalogue529 R read) (routes : RouteCatalogue530 R read) :
    prepareHandoffs530 read (gateOpenRoster519 p gd pos rel coords permit receipt) cat routes = none := by
  have blocked := actual_independent_signed_open_return_blocks_G15_before_reading_even_complete_support529
    read gd pos rel coords permit receipt Allowed lawful i returns cat
  change prepareOriginalWhere529 read (gateOpenRoster519 p gd pos rel coords permit receipt) cat =
    none at blocked
  simp [prepareHandoffs530,blocked]

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open RetainedFull445 (FullProblem)
open OriginalWhere529 (SameSourceWhere529 WhereReport529
  checkWhereReport529 where_report_checker_compares_whole_tape_and_ordered_diagnostic_tree529)

structure HandoffReport530 where
  diagnostic : WhereReport529
  handoffs : List HandoffWire530

def originalHandoffReport530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (rs : List (OriginalRoute530 x)) : HandoffReport530 :=
  ⟨x.report,rs.map OriginalRoute530.wire⟩

def checkOriginalHandoffReport530 {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (rs : List (OriginalRoute530 x)) (offered : HandoffReport530) : Bool :=
  checkWhereReport529 f x.trees offered.diagnostic &&
    checkHandoffTape530 (rs.map OriginalRoute530.wire) offered.handoffs

theorem checks_full_original_tree_and_handoffs_exactly530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (rs : List (OriginalRoute530 x)) (offered : HandoffReport530) :
    checkOriginalHandoffReport530 x rs offered = true ↔ offered = originalHandoffReport530 x rs := by
  unfold checkOriginalHandoffReport530
  rw [Bool.and_eq_true,where_report_checker_compares_whole_tape_and_ordered_diagnostic_tree529,
    check_handoff_tape_reflects_exact_order_length_and_both_typed_rows530]
  cases offered
  simp [originalHandoffReport530,SameSourceWhere529.report]

theorem names_or_typed_writes_cannot_authorize_a_forged_original_input530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} (x : SameSourceWhere529 R p f)
    (rs : List (OriginalRoute530 x)) (offered : HandoffReport530)
    (different : offered.diagnostic.clauses ≠ x.report.clauses) :
    checkOriginalHandoffReport530 x rs offered = false := by
  cases tested : checkOriginalHandoffReport530 x rs offered with
  | false => rfl
  | true =>
    have same := (checks_full_original_tree_and_handoffs_exactly530 x rs offered).mp tested
    exact (different (congrArg (fun r : HandoffReport530 => r.diagnostic.clauses) same)).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530


set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530

theorem same_target_and_payload_do_not_replace_the_physical_receiver530
    (actual offered : HandoffWire530)
    (moved : offered.receiver.occurrence ≠ actual.receiver.occurrence) :
    checkHandoffWire530 actual offered = false := by
  cases h : checkHandoffWire530 actual offered with
  | false => rfl
  | true =>
    have same := (checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530 ..).mp h
    exact (moved (congrArg (fun a : HandoffWire530 => a.receiver.occurrence) same)).elim

theorem matching_original_write_does_not_ignore_the_binder_route530
    (actual offered : HandoffWire530) (outside : offered.address ≠ actual.address) :
    checkHandoffWire530 actual offered = false := by
  cases h : checkHandoffWire530 actual offered with
  | false => rfl
  | true =>
    have same := (checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530 ..).mp h
    exact (outside (congrArg HandoffWire530.address same)).elim

theorem moving_the_same_payload_to_another_declaration_or_output_is_rejected530
    (actual offered : HandoffWire530)
    (moved : offered.receiver.declarationOrdinal ≠ actual.receiver.declarationOrdinal ∨
      offered.receiver.outputOrdinal ≠ actual.receiver.outputOrdinal) :
    checkHandoffWire530 actual offered = false := by
  cases h : checkHandoffWire530 actual offered with
  | false => rfl
  | true =>
    have same := (checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530 ..).mp h
    cases moved with
    | inl decl => exact (decl (congrArg (fun a : HandoffWire530 => a.receiver.declarationOrdinal) same)).elim
    | inr output => exact (output (congrArg (fun a : HandoffWire530 => a.receiver.outputOrdinal) same)).elim

theorem prefix_or_same_length_permutation_of_handoffs_is_not_accepted530
    (actual mutant : List HandoffWire530) (changed : mutant ≠ actual) :
    checkHandoffTape530 actual mutant = false := by
  cases h : checkHandoffTape530 actual mutant with
  | false => rfl
  | true => exact (changed ((check_handoff_tape_reflects_exact_order_length_and_both_typed_rows530 ..).mp h)).elim

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
