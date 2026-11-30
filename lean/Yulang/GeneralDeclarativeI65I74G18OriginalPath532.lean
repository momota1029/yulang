import Yulang.GeneralDeclarativeI65I74G16TraceRows530

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open CommonRoleOutermostResolver (Tree Summarizes Result Dictionary)
open WhereAssociated432 (ActualWhereTraceAt432 ActualForestTraceAt432)
open RetainedFull445 (eventRow)
open OriginalHandoff530 (traceRows530)

inductive CompletedWherePath532 (R : SourcePrimitives) (s : State) :
    {q : Request} → {t : Tree} → {e : Event s q} → SourceTrace R s q t (some e) →
    List Nat → {child : Request} → {ct : Tree} → {ce : Event s child} →
    SourceTrace R s child ct (some ce) → Prop where
  | here (tr : SourceTrace R s q t (some e)) : CompletedWherePath532 R s tr [] tr
  | step {parent : SourceTrace R s q t (some e)}
      {next : SourceTrace R s k kt (some ke)} {last : SourceTrace R s l lt (some le)}
      (atChild : ActualWhereTraceAt432 parent i next) (tail : CompletedWherePath532 R s next is last) :
      CompletedWherePath532 R s parent (i :: is) last

private theorem originalForestIncludes532
    {R : SourcePrimitives} {s : State} {qs ts i q t e}
    {forest : WhereForest R s qs ts} {selected : SourceTrace R s q t (some e)}
    (found : ActualForestTraceAt432 R s forest i selected) (r : RetainedEquation s)
    (mem : r ∈ traceRows530 selected) : r ∈ OriginalHandoff530.forestRows530 forest := by
  induction found with
  | here first rest => exact List.mem_append_left _ mem
  | there first hit ih => exact List.mem_append_right _ (ih mem)

/-- Selected all the way to the original output. Unlike ordinary
support-forest references, where ancestors belong to the same write trace. -/
theorem descendant_member_of_the_original_writes532
    {R : SourcePrimitives} {s : State} {q t e kt k ke path}
    {tr : SourceTrace R s q t (some e)} {leaf : SourceTrace R s k kt (some ke)}
    (source : CompletedWherePath532 R s tr path leaf) :
    ∀ row ∈ traceRows530 leaf, row ∈ traceRows530 tr := by
  induction source with
  | here => exact fun _ same => same
  | @step q t e k kt ke l lt le i is parent next last atChild tail ih =>
    intro row mem
    have childMem := ih row mem
    cases parent with
    | selected event _ _ _ forest =>
      apply List.mem_append_right
      exact originalForestIncludes532 atChild row childMem

theorem finite_completed_where_path_keeps_its_exact_typed_B6_row532
    {R : SourcePrimitives} {s : State} {q t e kt k ke path}
    {tr : SourceTrace R s q t (some e)} {leaf : SourceTrace R s k kt (some ke)}
    (source : CompletedWherePath532 R s tr path leaf) (output : Fin k.demand.outputs.length) :
    eventRow ke output ∈ traceRows530 tr :=
  descendant_member_of_the_original_writes532 source _
    (OriginalHandoff530.selected_original_event_row_is_in_its_own_source_trace530 leaf output)

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
