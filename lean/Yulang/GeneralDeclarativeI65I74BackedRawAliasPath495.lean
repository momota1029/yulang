import Yulang.GeneralDeclarativeI65I74IndexedWidthMaskRead495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeRecordSpine330 (Spine)
open GeneralNominalMaterialization (Mode)
open CommonNominalFullCarrier (Equivalent mask)
open Checker408 (Problem)

structure OriginalAliasHop495 where
  row : Nat
  next : Nat
  forward : Bool

def originalAliasHopRow495 (start : Nat) (hop : OriginalAliasHop495) : Equation :=
  if hop.forward then ⟨start,.variable hop.next⟩ else ⟨hop.next,.variable start⟩

def OriginalBackedAliasPath495 (s : GeneralDeclarativeHead320.State) (t : Table) :
    Nat → List OriginalAliasHop495 → Nat → Prop
  | start,[],finish => start = finish
  | start,hop::rest,finish =>
    s.equations[hop.row]? = some (originalAliasHopRow495 start hop) ∧
    originalAliasHopRow495 start hop ∈ GeneralDeclarativeWitnessOrigins350.visible t ∧
    OriginalBackedAliasPath495 s t hop.next rest finish

def checkOriginalBackedAliasPath495 (s : GeneralDeclarativeHead320.State) (t : Table) :
    Nat → List OriginalAliasHop495 → Nat → Bool
  | start,[],finish => decide (start = finish)
  | start,hop::rest,finish =>
    decide (s.equations[hop.row]? = some (originalAliasHopRow495 start hop)) &&
    (decide (originalAliasHopRow495 start hop ∈ GeneralDeclarativeWitnessOrigins350.visible t) &&
      checkOriginalBackedAliasPath495 s t hop.next rest finish)

theorem check_original_backed_alias_path_exact495 (s : GeneralDeclarativeHead320.State) (t : Table)
    (start finish : Nat) (wire : List OriginalAliasHop495) :
    checkOriginalBackedAliasPath495 s t start wire finish = true ↔
      OriginalBackedAliasPath495 s t start wire finish := by
  induction wire generalizing start with
  | nil => simp [checkOriginalBackedAliasPath495,OriginalBackedAliasPath495]
  | cons hop rest ih =>
    simp only [checkOriginalBackedAliasPath495,OriginalBackedAliasPath495,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem original_backed_alias_path_yields_a_real_alias495
    {s : GeneralDeclarativeHead320.State} {t : Table}
    (attached : Attached s t) {start finish : Nat} {wire : List OriginalAliasHop495}
    (actual : OriginalBackedAliasPath495 s t start wire finish) :
    GeneralDeclarativeLowerKnown321.Alias (restriction (support attached)) start finish := by
  induction wire generalizing start with
  | nil =>
    change start = finish at actual
    cases actual
    exact alias_refl _
  | cons hop rest ih =>
    obtain ⟨_,visible,routed⟩ := actual
    have known := (visible_iff attached _).mpr visible
    have one : GeneralDeclarativeLowerKnown321.Alias (restriction (support attached)) start hop.next := by
      cases direction : hop.forward
      · exact .backward (by simpa [originalAliasHopRow495,direction] using known)
      · exact .forward (by simpa [originalAliasHopRow495,direction] using known)
    exact .trans one (ih routed)

structure AliasLinkedWidthReceipt495 where
  edges : List OriginalAliasHop495
  owner : Nat
  width : IndexedWidthRead495

def linkedWidthEquation495 (w : AliasLinkedWidthReceipt495) : Equation :=
  ⟨w.owner,withTail w.width.fields (.primitive .emptyRecord [])⟩

def OriginalAliasLinkedWidth495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (table : Table) (w : AliasLinkedWidthReceipt495) : Prop :=
  a.atMode p mode ∧
  OriginalBackedAliasPath495 p.state.core.current.ordinary table (byMode a.tail mode) w.edges w.owner ∧
  p.state.core.current.ordinary.equations[w.width.row]? = some (linkedWidthEquation495 w) ∧
  linkedWidthEquation495 w ∈ GeneralDeclarativeWitnessOrigins350.visible table

def checkOriginalAliasLinkedWidth495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (table : Table) (w : AliasLinkedWidthReceipt495) : Bool :=
  a.checkAt p mode &&
    (checkOriginalBackedAliasPath495 p.state.core.current.ordinary table (byMode a.tail mode) w.edges w.owner &&
      (decide (p.state.core.current.ordinary.equations[w.width.row]? = some (linkedWidthEquation495 w)) &&
       decide (linkedWidthEquation495 w ∈ GeneralDeclarativeWitnessOrigins350.visible table)))

theorem check_original_linked_width_read_exact495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (table : Table) (w : AliasLinkedWidthReceipt495) :
    checkOriginalAliasLinkedWidth495 p a mode table w = true ↔
      OriginalAliasLinkedWidth495 p a mode table w := by
  simp only [checkOriginalAliasLinkedWidth495,OriginalAliasLinkedWidth495,Bool.and_eq_true,
    check_where_span_mode_exact494,check_original_backed_alias_path_exact495,decide_eq_true_eq]

theorem linked_width_tail_reads_at_the_original_name495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {table : Table}
    {w : AliasLinkedWidthReceipt495} (attached : Attached p.state.core.current.ordinary table)
    (checked : checkOriginalAliasLinkedWidth495 p a mode table w = true) :
    Spine (restriction (support attached)) (byMode a.tail mode) w.width.fields
      (.primitive .emptyRecord []) := by
  obtain ⟨_,path,_,seen⟩ := (check_original_linked_width_read_exact495 p a mode table w).mp checked
  exact .inline (original_backed_alias_path_yields_a_real_alias495 attached path) .width
    ((visible_iff attached _).mpr seen)

theorem alias_linked_width_mask_name_agrees_exactly_if_unshadowed495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {table : Table}
    {w : AliasLinkedWidthReceipt495} (attached : Attached p.state.core.current.ordinary table)
    (checked : checkOriginalAliasLinkedWidth495 p a mode table w = true)
    (m : I72.Model) (fit : Fits p.state m) :
    Equivalent (mask [a.label] (m.assignment (byMode a.root mode)).1)
      (m.assignment (byMode a.tail mode)).1 ↔ a.label ∉ w.width.fields.map Prod.fst :=
  actual_backed_width_tail_matches_parent_mask_iff495
    ((check_original_linked_width_read_exact495 p a mode table w).mp checked).1 _
    (linked_width_tail_reads_at_the_original_name495 attached checked) m fit

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
