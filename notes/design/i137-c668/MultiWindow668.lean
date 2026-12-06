import MultiLiteral668
import BindingHead667

namespace Dots.I137.C668
open Dots.I137.C667.Mask Dots.I137.C666

/-- An ASCII equals followed by an arbitrary horizontal byte gap and a
left parenthesis. The whole gap must be in the actual window and the
entire marker must be clear of the source-derived literal masks. -/
def openerAfter (raw : List UInt8) (win : Range) (zs : List Range)
    (i : Nat) : Option Nat :=
  let count := ((raw.drop (i+1)).takeWhile horizontalByte).length
  let p := i+1+count
  if raw[i]? = some 61 ∧ raw[p]? = some 40 ∧ win.lo ≤ i ∧ p < win.hi &&
       clearFor zs ⟨i,p+1⟩ then some p else none

def OpenerWritten (raw : List UInt8) (win : Range) (zs : List Range) (i p : Nat) : Prop :=
  p = i+1+((raw.drop (i+1)).takeWhile horizontalByte).length ∧
  raw[i]? = some 61 ∧ raw[p]? = some 40 ∧ win.lo ≤ i ∧ p < win.hi ∧
  ∀ z ∈ zs, disjoint z ⟨i,p+1⟩

theorem opener_exact (raw : List UInt8) (win : Range) (zs : List Range) (i p : Nat) :
    openerAfter raw win zs i = some p ↔ OpenerWritten raw win zs i p := by
  unfold openerAfter OpenerWritten
  dsimp
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro e
      cases e
      exact ⟨rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1,(clear_exact _ _).mp h.2.2.2.2⟩
    · intro e
      rw [e.1]
  · rename_i h
    constructor
    · simp
    · rintro ⟨rfl,x,y,l,u,sep⟩
      have ok := (clear_exact _ _).mpr sep
      simp [x,y,l,u,ok] at h

def openers (raw : List UInt8) (win : Range) (zs : List Range) : List Nat :=
  (List.range raw.length).filterMap (openerAfter raw win zs)

theorem openers_exact (raw : List UInt8) (win : Range) (zs : List Range) (p : Nat) :
    p ∈ openers raw win zs ↔ ∃ i < raw.length, OpenerWritten raw win zs i p := by
  simp [openers,List.mem_filterMap,List.mem_range,opener_exact]

def broadPlan (raw : List UInt8) : Option PhysicalPlan := do
  if !terminalMy raw then none else
  let (lo,hi) ← TerminalWindow.window raw
  let win := Range.mk lo hi
  let zs ← multiMasks raw
  let op ← onlyNat (openers raw win zs)
  let mark ← onlyNat (scopedCandidates raw [41,46] win zs)
  let spans ← guardedAt raw win op mark zs
  return ⟨win,zs,op,mark,spans⟩

def BroadWritten (raw : List UInt8) (p : PhysicalPlan) : Prop :=
    terminalMy raw = true ∧ TerminalWindow.window raw = some (p.window.lo,p.window.hi) ∧
    MultiWritten raw p.zones ∧ openers raw p.window p.zones = [p.opener] ∧
    scopedCandidates raw [41,46] p.window p.zones = [p.mark] ∧
    guardedAt raw p.window p.opener p.mark p.zones = some p.spans

theorem broad_plan_exact (raw : List UInt8) (p : PhysicalPlan) :
    broadPlan raw = some p ↔ BroadWritten raw p := by
  constructor
  · intro e
    unfold broadPlan at e
    by_cases head : terminalMy raw = true
    · cases wh : TerminalWindow.window raw with
      | none => simp [head,wh] at e
      | some w =>
        obtain ⟨lo,hi⟩ := w
        cases zh : multiMasks raw with
        | none => simp [head,wh,zh] at e
        | some zs =>
          cases oh : onlyNat (openers raw ⟨lo,hi⟩ zs) with
          | none => simp [head,wh,zh,oh] at e
          | some op =>
            cases mh : onlyNat (scopedCandidates raw [41,46] ⟨lo,hi⟩ zs) with
            | none => simp [head,wh,zh,oh,mh] at e
            | some m =>
              cases sh : guardedAt raw ⟨lo,hi⟩ op m zs with
              | none => simp [head,wh,zh,oh,mh,sh] at e
              | some spans =>
                have eq : PhysicalPlan.mk ⟨lo,hi⟩ zs op m spans = p := by
                  simpa [head,wh,zh,oh,mh,sh] using e
                subst p
                exact ⟨head,wh,(multi_masks_exact _ _).mp zh,
                  (only_nat_iff _ _).mp oh,(only_nat_iff _ _).mp mh,sh⟩
    · have no : terminalMy raw = false := Bool.eq_false_iff.mpr head
      simp [no] at e
  · cases p with
    | mk w zs o m sp =>
      obtain ⟨lo,hi⟩ := w
      rintro ⟨head,win,zones,openers',marks,guard⟩
      have z := (multi_masks_exact _ _).mpr zones
      have o' := (only_nat_iff _ _).mpr openers'
      have m' := (only_nat_iff _ _).mpr marks
      simp [broadPlan,head,win,z,o',m',guard]

/-- Width/ordering, masks, and exact physical witnesses are independent
of any candidate or elaboration result. This is just byte geometry. -/
theorem broad_geometry (raw : List UInt8) (p : PhysicalPlan)
    (h : broadPlan raw = some p) :
    IntendedWindow p.window p.spans ∧
    (∃ i < raw.length, OpenerWritten raw p.window p.zones i p.opener) ∧
    (occursAt raw [41,46] p.mark ∧ ∀ z ∈ p.zones,
      disjoint z (candidateRange [41,46] p.mark)) := by
  obtain ⟨_,_,_,opens,_,sh⟩ := (broad_plan_exact _ _).mp h
  have op : p.opener ∈ openers raw p.window p.zones := by simp [opens]
  exact ⟨guarded_preserves_physical_order _ _ _ _ _ _ sh,(openers_exact _ _ _ _).mp op,
    (clear_candidates_exact _ _ _ _).mp (guarded_reports_only_clear_delimiter _ _ _ _ _ _ sh)⟩

def broadAgreement (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) : Option PhysicalPlan := do
  let p ← broadPlan raw
  let t ← OriginalWindowGuard.inspectOriginal path raw snap
  if p.spans = view t then some p else none

theorem broad_agreement_exact (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan) :
    broadAgreement path raw snap = some p ↔
    BroadWritten raw p ∧
    ∃ t, OriginalWindowGuard.OriginalWritten path raw snap t ∧ p.spans = view t := by
  constructor
  · intro h
    unfold broadAgreement at h
    cases a : broadPlan raw with
    | none => simp [a] at h
    | some x =>
      cases b : OriginalWindowGuard.inspectOriginal path raw snap with
      | none => simp [a,b] at h
      | some t =>
        by_cases eq : x.spans = view t
        · have same : x = p := by simpa [a,b,eq] using h
          subst x
          exact ⟨(broad_plan_exact _ _).mp a,t,(OriginalWindowGuard.inspect_original_exact _ _ _ _).mp b,eq⟩
        · simp [a,b,eq] at h
  · rintro ⟨shape,t,source,spans⟩
    have a := (broad_plan_exact _ _).mpr shape
    have b := (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr source
    simp [broadAgreement,a,b,spans]

theorem broad_agreement_needs_original_observation (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan)
    (h : broadAgreement path raw snap = some p) :
    scopedAgreement path raw p.window p.opener p.mark p.zones snap = some p.spans := by
  obtain ⟨⟨_,wi,lex,_,_,sh⟩,t,cst,eq⟩ := (broad_agreement_exact _ _ _ _).mp h
  exact (scoped_agreement_exact _ _ _ _ _ _ _ _).mpr ⟨lex.1,wi,sh,t,cst,eq⟩

theorem broad_cannot_attest_recovered_in_window (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan)
    (h : broadAgreement path raw snap = some p) (rs : List I137Observer662.Recovery)
    (reports : snap.recovery = some rs) (q : Nat) (owner : Option Nat)
    (collect : ⟨owner,⟨q,q⟩⟩ ∈ rs) :
    ¬(p.window.lo ≤ q ∧ q ≤ p.window.hi) := by
  intro hc
  have a := broad_agreement_needs_original_observation _ _ _ _ h
  have b := zero_recovery_in_inclusive_terminal_window_blocks
    path raw p.window p.opener p.mark p.zones snap rs q owner reports collect hc
  rw [b] at a
  contradiction

#print axioms opener_exact
#print axioms openers_exact
#print axioms broad_plan_exact
#print axioms broad_geometry
#print axioms broad_agreement_exact
#print axioms broad_agreement_needs_original_observation
#print axioms broad_cannot_attest_recovered_in_window

end Dots.I137.C668
