import FixedField668

namespace Dots.I137.C668
open Dots.I137.C666 Dots.I137.C667.Mask

structure FieldPacket where
  window : Range
  zones : List Range
  opener : Nat
  mark : Nat
  proposal : FixedTailPlan
  deriving DecidableEq, Repr

/-- Same source-derived original window and opaque masks; opt-in wider
physical spelling oracle. A successful packet is not a syntactic parse. -/
def fixedSourcePlan (raw : List UInt8) : Option FieldPacket := do
  if !terminalMy raw then none else
  let (lo,hi) ← TerminalWindow.window raw
  let w : Range := ⟨lo,hi⟩
  let tagged ← maskTape raw
  let zone := tagged.map Zone.range
  let o ← onlyNat (openers raw w zone)
  let m ← onlyNat (scopedCandidates raw [41,46] w zone)
  let t ← fixedFieldAt raw w o m zone
  return ⟨w,zone,o,m,t⟩

def FixedSourceWritten (raw : List UInt8) (p : FieldPacket) : Prop :=
  terminalMy raw = true ∧ TerminalWindow.window raw = some (p.window.lo,p.window.hi) ∧
  (∃ zones, TapeWritten raw zones ∧ p.zones = zones.map Zone.range) ∧
  openers raw p.window p.zones = [p.opener] ∧
  scopedCandidates raw [41,46] p.window p.zones = [p.mark] ∧
  fixedFieldAt raw p.window p.opener p.mark p.zones = some p.proposal

theorem fixed_source_plan_exact (raw : List UInt8) (p : FieldPacket) :
    fixedSourcePlan raw = some p ↔ FixedSourceWritten raw p := by
  constructor
  · intro e
    unfold fixedSourcePlan at e
    by_cases head : terminalMy raw = true
    · cases wh : TerminalWindow.window raw with
      | none => simp [head,wh] at e
      | some w =>
        obtain ⟨lo,hi⟩ := w
        cases zh : maskTape raw with
        | none => simp [head,wh,zh] at e
        | some zs =>
          cases oh : onlyNat (openers raw ⟨lo,hi⟩ (zs.map Zone.range)) with
          | none => simp [head,wh,zh,oh] at e
          | some op =>
            cases mh : onlyNat (scopedCandidates raw [41,46] ⟨lo,hi⟩ (zs.map Zone.range)) with
            | none => simp [head,wh,zh,oh,mh] at e
            | some m =>
              cases sh : fixedFieldAt raw ⟨lo,hi⟩ op m (zs.map Zone.range) with
              | none => simp [head,wh,zh,oh,mh,sh] at e
              | some spans =>
                have eq : FieldPacket.mk ⟨lo,hi⟩ (zs.map Zone.range) op m spans = p := by
                  simpa [head,wh,zh,oh,mh,sh] using e
                subst p
                exact ⟨head,wh,⟨zs,(mask_tape_exact _ _).mp zh,rfl⟩,
                  (only_nat_iff _ _).mp oh,(only_nat_iff _ _).mp mh,sh⟩
    · have no : terminalMy raw = false := Bool.eq_false_iff.mpr head
      simp [no] at e
  · cases p with
    | mk w zs op m sp =>
      obtain ⟨lo,hi⟩ := w
      rintro ⟨head,win,t,openers',marks,guard⟩
      obtain ⟨tag,trace,e⟩ := t
      have hz : zs = tag.map Zone.range := e
      subst zs
      have z := (mask_tape_exact _ _).mpr trace
      have o' := (only_nat_iff _ _).mpr openers'
      have m' := (only_nat_iff _ _).mpr marks
      simp [fixedSourcePlan,head,win,z,o',m',guard]

def alignFixedSource (path : String) (raw : List UInt8) (s : OriginalWindowGuard.Observation) :
    Option FieldPacket := do
  let p ← fixedSourcePlan raw
  let t ← OriginalWindowGuard.inspectOriginal path raw s
  if p.proposal.spans = view t then some p else none

theorem align_fixed_source_exact (path : String) (raw : List UInt8)
    (s : OriginalWindowGuard.Observation) (p : FieldPacket) :
    alignFixedSource path raw s = some p ↔
    FixedSourceWritten raw p ∧
      ∃ t, OriginalWindowGuard.OriginalWritten path raw s t ∧ p.proposal.spans = view t := by
  constructor
  · intro h
    unfold alignFixedSource at h
    cases a : fixedSourcePlan raw with
    | none => simp [a] at h
    | some x =>
      cases b : OriginalWindowGuard.inspectOriginal path raw s with
      | none => simp [a,b] at h
      | some t =>
        by_cases e : x.proposal.spans = view t
        · have same : x = p := by simpa [a,b,e] using h
          subst x
          exact ⟨(fixed_source_plan_exact _ _).mp a,t,(OriginalWindowGuard.inspect_original_exact _ _ _ _).mp b,e⟩
        · simp [a,b,e] at h
  · rintro ⟨a,t,b,e⟩
    have ap := (fixed_source_plan_exact _ _).mpr a
    have bp := (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr b
    simp [alignFixedSource,ap,bp,e]

theorem wider_field_still_rejects_original_in_window_missing (path : String) (raw : List UInt8)
    (s : OriginalWindowGuard.Observation) (p : FieldPacket)
    (h : alignFixedSource path raw s = some p)
    (rs : List I137Observer662.Recovery) (reports : s.recovery = some rs)
    (q : Nat) (owner : Option Nat) (member : ⟨owner,⟨q,q⟩⟩ ∈ rs) :
    ¬(p.window.lo ≤ q ∧ q ≤ p.window.hi) := by
  intro atWindow
  obtain ⟨plan,t,origin,_⟩ := (align_fixed_source_exact _ _ _ _).mp h
  obtain ⟨_,_,pre,line,shape,w⟩ := origin
  obtain ⟨_,rank,_,_,_,_,_,free⟩ := w
  obtain ⟨sameList,read,safe⟩ := free
  have e := Option.some.inj (reports.symm.trans read)
  subst sameList
  have win := (TerminalWindow.window_has_exact_raw_line raw pre.length (pre.length+line.length)).mpr
    ⟨pre,line,shape,rfl,rfl⟩
  have dims := Option.some.inj (plan.2.1.symm.trans win)
  have ⟨lo,hi⟩ := Prod.mk.inj dims
  exact safe _ member (Or.inr (Or.inl ⟨rfl,lo ▸ atWindow.1,hi ▸ atWindow.2⟩))

theorem wider_field_cannot_borrow_different_source (p : FieldPacket) (path : String)
    (raw : List UInt8) (s : OriginalWindowGuard.Observation)
    (wrong : s.sourcePath ≠ path ∨ s.sourceBytes ≠ raw) :
    alignFixedSource path raw s ≠ some p := by
  intro h
  obtain ⟨_,t,origin,_⟩ := (align_fixed_source_exact _ _ _ _).mp h
  rcases wrong with x|y
  · exact x origin.1
  · exact y origin.2.1

#print axioms fixed_source_plan_exact
#print axioms align_fixed_source_exact
#print axioms wider_field_still_rejects_original_in_window_missing
#print axioms wider_field_cannot_borrow_different_source

end Dots.I137.C668
