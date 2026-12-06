import TapePlan668

namespace Dots.I137.C668
open Dots.I137.C666 Dots.I137.C667.Mask

/-- The lexical-packer ordinal identifies the input request. It is not
the ordinal used by parser recoveries. This table is not constructed
by the local terminal tape; it stands for separately verified site data. -/
structure LexicalSite where
  file : String
  ordinal : Nat
  window : Range
  deriving DecidableEq, Repr

structure OccurrenceQuery where
  file : String
  ordinal : Nat
  deriving DecidableEq, Repr

def sitesFor (sites : List LexicalSite) (q : OccurrenceQuery) : List LexicalSite :=
  sites.filter (fun s => s.file == q.file && s.ordinal == q.ordinal)

def sourceSite (sites : List LexicalSite) (q : OccurrenceQuery) : Option LexicalSite :=
  match sitesFor sites q with
  | [candidate] => some candidate
  | _ => none

theorem unique_source_site (sites : List LexicalSite) (q : OccurrenceQuery) (s : LexicalSite) :
    sourceSite sites q = some s ↔ sitesFor sites q = [s] := by
  unfold sourceSite
  cases h : sitesFor sites q with
  | nil => simp
  | cons a tail =>
    cases tail <;> simp

theorem site_owns_request (sites : List LexicalSite) (q : OccurrenceQuery) (s : LexicalSite)
    (h : sourceSite sites q = some s) :
    s ∈ sites ∧ s.file = q.file ∧ s.ordinal = q.ordinal := by
  have e := (unique_source_site _ _ _).mp h
  have mem : s ∈ sitesFor sites q := by simp [e]
  simpa [sitesFor,List.mem_filter,Bool.and_eq_true,beq_iff_eq] using mem

structure BoundOccurrence where
  lexicalSite : LexicalSite
  directRootOrdinal : Nat
  rawChildIndex : Nat
  plan : PhysicalPlan
  deriving DecidableEq, Repr

def bindOccurrence (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation) : Option BoundOccurrence := do
  let site ← sourceSite sites q
  let p ← alignTape q.file raw snap
  if site.window = p.window then
    let (child,root) ← RootOrdinal.select (snap.entries.map HeldRoot.mark)
    return ⟨site,root,child,p⟩
  else none

def BoundWritten (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation) (b : BoundOccurrence) : Prop :=
  sitesFor sites q = [b.lexicalSite] ∧ b.lexicalSite.window = b.plan.window ∧
  TapePlanWritten raw b.plan ∧
  (∃ triple, OriginalWindowGuard.OriginalWritten q.file raw snap triple ∧
       b.plan.spans = view triple) ∧
  RootOrdinal.Marked (snap.entries.map HeldRoot.mark) b.rawChildIndex ∧
  (∀ j, RootOrdinal.Marked (snap.entries.map HeldRoot.mark) j → j = b.rawChildIndex) ∧
  b.directRootOrdinal =
    RootOrdinal.nodeCount (((snap.entries.map HeldRoot.mark).map RootOrdinal.isNode).take b.rawChildIndex)

theorem binding_iff (sites : List LexicalSite) (q : OccurrenceQuery) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (b : BoundOccurrence) :
    bindOccurrence sites q raw snap = some b ↔ BoundWritten sites q raw snap b := by
  constructor
  · intro h
    unfold bindOccurrence at h
    cases so : sourceSite sites q with
    | none => simp [so] at h
    | some site =>
      cases al : alignTape q.file raw snap with
      | none => simp [so,al] at h
      | some p =>
        by_cases same : site.window = p.window
        · cases selected : RootOrdinal.select (snap.entries.map HeldRoot.mark) with
          | none => simp [so,al,selected] at h
          | some coords =>
            obtain ⟨child,root⟩ := coords
            have e : BoundOccurrence.mk site root child p = b := by simpa [so,al,same,selected] using h
            subst b
            obtain ⟨written,observed⟩ := (align_tape_exact _ _ _ _).mp al
            exact ⟨(unique_source_site _ _ _).mp so,same,written,observed,
              (RootOrdinal.selection_exact_unique_mark _ _ _).mp selected⟩
        · simp [so,al,same] at h
  · cases b with
    | mk site root child p =>
      rintro ⟨lex,w,plan,obs,hm,unique,count⟩
      have so := (unique_source_site _ _ _).mpr lex
      have al := (align_tape_exact _ _ _ _).mpr ⟨plan,obs⟩
      have selected := (RootOrdinal.selection_exact_unique_mark _ _ _).mpr
        ⟨hm,unique,count⟩
      have w2 : site.window = p.window := w
      simp [bindOccurrence,so,al,w2,selected]

/-- Numeric lexical ordinal only enters the unique site check; parser
recovery ownership is attached to the node-only root ordinal of the
selected marked CST node, independently of physical interference. -/
theorem binding_has_selected_root_safety (sites : List LexicalSite) (q : OccurrenceQuery)
    (raw : List UInt8) (snap : OriginalWindowGuard.Observation) (b : BoundOccurrence)
    (h : bindOccurrence sites q raw snap = some b) :
    b.lexicalSite.ordinal = q.ordinal ∧
    I137Observer662.RecoveryFree snap.recovery
      (HeldRoot.observeSpan ⟨b.plan.window.lo,b.plan.window.hi⟩) b.directRootOrdinal := by
  obtain ⟨lex,_,plan,⟨t,origin,eq⟩,hm,unique,count⟩ := (binding_iff _ _ _ _ _).mp h
  have num := (site_owns_request _ _ _ ((unique_source_site _ _ _).mpr lex)).2.2
  refine ⟨num,?_⟩
  obtain ⟨_,_,pre,line,shape,w⟩ := origin
  obtain ⟨child,rank,owner,en,_,cnt,_,safe⟩ := w
  have other : RootOrdinal.Marked (snap.entries.map HeldRoot.mark) child := by
    simp [RootOrdinal.Marked,List.getElem?_map,en,HeldRoot.mark]
  have same := unique child other
  subst child
  have rankEq : rank = b.directRootOrdinal := cnt.trans count.symm
  rw [rankEq] at safe
  have wnd := plan.2.1
  have exactWindow := (TerminalWindow.window_has_exact_raw_line raw pre.length (pre.length+line.length)).mpr
      ⟨pre,line,shape,rfl,rfl⟩
  have key := Option.some.inj (wnd.symm.trans exactWindow)
  obtain ⟨lo,hi⟩ := Prod.mk.inj key
  simpa [lo,hi] using safe

theorem rebased_request_does_not_bypass_declared_site (sites : List LexicalSite)
    (q : OccurrenceQuery) (raw : List UInt8) (snap : OriginalWindowGuard.Observation)
    (b : BoundOccurrence) (wrong : b.lexicalSite.ordinal ≠ q.ordinal) :
    bindOccurrence sites q raw snap ≠ some b := by
  intro h
  exact wrong (binding_has_selected_root_safety _ _ _ _ _ h).1

#print axioms unique_source_site
#print axioms site_owns_request
#print axioms binding_iff
#print axioms binding_has_selected_root_safety
#print axioms rebased_request_does_not_bypass_declared_site

end Dots.I137.C668
