import Yulang.GeneralDeclarativeI65I74G18TypedPort532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open CommonRoleOutermostResolver (Tree Summarizes Result Dictionary classification classification_exact)
open WhereAssociated432 (ActualWhereTraceAt432 ActualForestTraceAt432 selected_parent_uses_actual_child_trace432
  actual_where_trace_at_keeps_original_request432)

structure PickedChild532 {R : SourcePrimitives} {s : State} {qs ts}
    (f : WhereForest R s qs ts) (i : Nat) where
  request : Request
  tree : Tree
  event : Event s request
  source : SourceTrace R s request tree (some event)
  original : ActualForestTraceAt432 R s f i source

def pickOriginalChild532 {R : SourcePrimitives} {s : State} {qs ts}
    (f : WhereForest R s qs ts) (i : Nat) : Option (PickedChild532 f i) :=
  match f, i with
  | .nil, _ => none
  | @WhereForest.cons _ _ q t o qs ts first rest, 0 =>
    match o, first with
    | none, _ => none
    | some e, tr => some ⟨q,t,e,tr,.here tr rest⟩
  | .cons first rest, i+1 =>
    (pickOriginalChild532 rest i).map fun k => ⟨k.request,k.tree,k.event,k.source,.there first k.original⟩

theorem pick_exact_original_child_complete532
    {R : SourcePrimitives} {s : State} {qs ts i q t e} {f : WhereForest R s qs ts}
    {tr : SourceTrace R s q t (some e)} (hit : ActualForestTraceAt432 R s f i tr) :
    pickOriginalChild532 f i = some ⟨q,t,e,tr,hit⟩ := by
  induction hit with
  | here selected rest => rfl
  | there first earlier ih =>
    simp [pickOriginalChild532,ih]

structure ReadWherePath532 {R : SourcePrimitives} {s : State} {q t e}
    (root : SourceTrace R s q t (some e)) (path : List Nat) where
  request : Request
  tree : Tree
  event : Event s request
  source : SourceTrace R s request tree (some event)
  original : CompletedWherePath532 R s root path source

def readWherePath532 {R : SourcePrimitives} {s : State} {q t e}
    (root : SourceTrace R s q t (some e)) (path : List Nat) : Option (ReadWherePath532 root path) :=
  match path with
  | [] => some ⟨q,t,e,root,.here root⟩
  | i :: rest =>
    match root with
    | .selected _ _ _ _ kids =>
      (pickOriginalChild532 kids i).bind fun child =>
        (readWherePath532 child.source rest).map fun tail =>
          ⟨tail.request,tail.tree,tail.event,tail.source,.step child.original tail.original⟩

theorem each_actual_where_path_is_read_exactly532
    {R : SourcePrimitives} {s : State} {q t e k kt ke path}
    {root : SourceTrace R s q t (some e)} {leaf : SourceTrace R s k kt (some ke)}
    (hit : CompletedWherePath532 R s root path leaf) :
    readWherePath532 root path = some ⟨k,kt,ke,leaf,hit⟩ := by
  induction hit with
  | here => rfl
  | @step q t e k kt ke l lt le i rest root mid leaf atI tail ih =>
    cases root with
    | selected _ _ _ _ kids =>
      change ActualForestTraceAt432 R s kids i mid at atI
      simp [readWherePath532,pick_exact_original_child_complete532 atI,ih]

/-- Executable scoped read. Selecting a structural child Event is not
by itself proof that its entire diagnostic completed. Inspect the
actual terminal summary and original output index before using it. -/
def readCompletedOutput532 {R : SourcePrimitives} {s : State}
    (root : OriginalCompleted532 R s) (path : List Nat) (output : Nat) :
    Option (OriginalCompletedOutput532 root) := do
  let found ← readWherePath532 root.seen.source path
  if h : output < found.request.demand.outputs.length then
    match summary : classification found.tree with
    | .selected dict =>
      return ⟨path,found.request,found.tree,found.event,found.source,found.original,
        dict,(classification_exact ..).mp summary,⟨output,h⟩⟩
    | _ => none
  else none

theorem original_completed_path_and_output_are_complete_for_the_reader532
    {R : SourcePrimitives} {s : State} {root : OriginalCompleted532 R s}
    (out : OriginalCompletedOutput532 root) :
    readCompletedOutput532 root out.path out.output.val = some out := by
  cases out with
  | mk path request tree event source original dictionary complete output =>
    have read := each_actual_where_path_is_read_exactly532 original
    have finished := (classification_exact ..).mpr complete
    unfold readCompletedOutput532
    simp [read,Option.bind,output.isLt]
    split <;> simp_all

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
