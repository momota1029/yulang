import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Value653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

theorem roster_head_written {n ss hs} (r : RosterWritten n ss hs) (h : HeadRead)
    (seen : h ∈ hs) : ∃ s ∈ ss, RowHeaderAt n s h := by
  induction r with
  | nil => simp at seen
  | skip _ _ ih =>
    obtain ⟨s,mem,written⟩ := ih seen
    exact ⟨s,List.mem_cons_of_mem _ mem,written⟩
  | keep here _ ih =>
    rcases List.mem_cons.mp seen with rfl | old
    · exact ⟨_,List.mem_cons_self,here⟩
    · obtain ⟨s,mem,written⟩ := ih old
      exact ⟨s,List.mem_cons_of_mem _ mem,written⟩

def headerAtSite (site : FileSite) (h : HeadRead) : Prop :=
  h.headerSite.path = site.path ∧ h.headerSite.row = site.row ∧
  h.headerSite.lo = site.lo ∧ h.headerSite.hi ≤ site.hi

instance (site : FileSite) (h : HeadRead) : Decidable (headerAtSite site h) := by
  unfold headerAtSite; infer_instance

/-- A join on independently reattached original source coordinates, against
the full visible original roster. No fallback to first candidate, equality of
binder spelling, synthetic nominal, role name, or guessed source path. -/
def selectedOriginal (p : InputRead) (trace : ScopedRoleTrace) : Option HeadRead := do
  let s ← trace.selected
  unique (p.visible.filter (fun h => decide (headerAtSite s h)))

theorem selected_original_exact (p : InputRead) (trace : ScopedRoleTrace) (h : HeadRead) :
    selectedOriginal p trace = some h ↔ ∃ s, trace.selected = some s ∧
      p.visible.filter (fun a => decide (headerAtSite s a)) = [h] := by
  unfold selectedOriginal
  constructor
  · intro hn
    obtain ⟨s,hs,he⟩ := Option.bind_eq_some_iff.mp hn
    exact ⟨s,hs,(unique_exact _ _).mp he⟩
  · rintro ⟨s,hs,he⟩
    exact Option.bind_eq_some_iff.mpr ⟨s,hs,(unique_exact _ _).mpr he⟩

structure AnchoredSelection where
  trace : ScopedRoleTrace
  receipt : Receipt
  deriving DecidableEq, Repr

open I133 I133.I136

/-- The fixture uses the old projected matcher only for selection, then
reattaches its byte coordinates and joins a genuine row receipt. Not an
original-source decision procedure and not a replacement for the value wire. -/
def runAnchoredSelection (files : List OriginalFile) (q : OriginalOccurrence) :
    Option AnchoredSelection := do
  let proj ← scopedShape files q
  let .resolved (.role _ _ t) ← runPilot651 proj.files proj.occurrence | none
  let original ← reattachRoleTrace files proj t
  let h ← selectedOriginal proj.input original
  pure ⟨original, makeReceipt proj.input.argument h⟩

theorem selected_original_witness (p : InputRead) (trace : ScopedRoleTrace) (h : HeadRead)
    (recovered : selectedOriginal p trace = some h) :
    h ∈ p.loaded ∧ visibleBinder h ∧ ∃ s, trace.selected = some s ∧ headerAtSite s h := by
  obtain ⟨s,sel,only⟩ := (selected_original_exact _ _ _).mp recovered
  have m : h ∈ p.visible.filter (fun a => decide (headerAtSite s a)) := by
    rw [only]; simp
  obtain ⟨vis,hit⟩ := List.mem_filter.mp m
  have old := (visible_row_iff _ _).mp vis
  exact ⟨old.1,old.2,s,sel,of_decide_eq_true hit⟩

theorem anchored_selection_original (files : List OriginalFile) (q : OriginalOccurrence)
    (out : AnchoredSelection) (got : runAnchoredSelection files q = some out) :
    ∃ (p : InputRead) (r : ReadEntry) (s : OriginalFile × Block) (h : HeadRead) (chosen : FileSite), EntryReadWritten files q.path r ∧ ArgumentWritten r q p.argument ∧
      RosterWritten p.argument.nominal (sitesIn r) p.loaded ∧ s ∈ sitesIn r ∧
      RowHeaderAt p.argument.nominal s h ∧ FreshHead h ∧ visibleBinder h ∧
      out.trace.selected = some chosen ∧ headerAtSite chosen h ∧
      out.receipt = makeReceipt p.argument h := by
  unfold runAnchoredSelection at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨proj,projOK,ans,_,step⟩ := got
  cases ans with
  | staticRejected => contradiction
  | resolved ans =>
    cases ans with
    | role _ _ _ =>
      simp only [Option.bind_eq_some_iff] at step
      obtain ⟨orig,_,h,hOK,eq⟩ := step
      cases Option.some.inj eq
      obtain ⟨r,entry,arg,heads,fresh⟩ := (scoped_shape_source _ _ _ projOK).1
      obtain ⟨mem,vis,chosen,sel,coords⟩ := selected_original_witness _ _ _ hOK
      obtain ⟨s,listed,original⟩ := roster_head_written heads h mem
      exact ⟨proj.input,r,s,h,chosen,entry,arg,heads,listed,original,fresh h mem,vis,sel,coords,rfl⟩
    | upper => contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
