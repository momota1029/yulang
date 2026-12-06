import ListedCompat669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666

/-- This includes bytes only from the physical terminal anchor through
the gap before the selected receiver's left parenthesis. -/
def bindingBytes (raw : Bytes) (p : FieldPacket) : Bytes :=
  originalSlice raw ⟨p.window.lo,p.opener⟩

def readBindingHead (s : Bytes) : Option Bytes := do
  match s with
  | 109::121::rest =>
    if (rest.takeWhile horizontalByte).isEmpty then none else
    let (name,tail) ← readWord (rest.dropWhile horizontalByte)
    match tail.dropWhile horizontalByte with
    | 61::space =>
      if space.all horizontalByte then some name else none
    | _ => none
  | _ => none

def BindingWritten (s name : Bytes) : Prop :=
  ∃ rest h core tail endGap after,
    s = 109::121::rest ∧ Gap rest h core ∧ h ≠ [] ∧ WordPrefix core name tail ∧
    Gap tail endGap (61::after) ∧ horizontalOnly after

theorem binding_head_exact (s name : Bytes) :
    readBindingHead s = some name ↔ BindingWritten s name := by
  constructor
  · intro h
    unfold readBindingHead at h
    split at h
    · rename_i rest
      split at h
      · contradiction
      · rename_i space
        obtain ⟨⟨w,tail⟩,chosen,after⟩ := Option.bind_eq_some_iff.mp h
        change (match tail.dropWhile horizontalByte with
        | 61::only => if only.all horizontalByte then some w else none
        | _ => none) = some name at after
        split at after
        · rename_i k only marker
          split at after
          · rename_i yes
            have g := Option.some.inj after
            subst w
            have has : rest.takeWhile horizontalByte ≠ [] := by
              intro z
              simp [z] at space
            exact ⟨rest,_,_,tail,_,only,rfl,(gap_exact _ _ _).mp ⟨rfl,rfl⟩,has,
              (word_prefix_exact _ _ _).mp chosen,(gap_exact _ _ _).mp ⟨rfl,marker⟩,
              List.all_eq_true.mp yes⟩
          · contradiction
        · contradiction
    · contradiction
  · rintro ⟨rest,h,core,tail,g,after,rfl,gap,ne,w,join,stop⟩
    have a := (gap_exact _ _ _).mpr gap
    have b := ((gap_exact _ _ _).mpr join).2
    have read := (word_prefix_exact _ _ _).mpr w
    simpa [readBindingHead,a.1,a.2,ne,read,b] using (show ∀ z ∈ after, horizontalByte z = true from stop)

inductive WholeReceiver where
  | localFixture (r : TinyReceiver)
  | listed (f x : Bytes)
  deriving DecidableEq, Repr

def readWholeReceiver (s : Bytes) : Option WholeReceiver :=
  match readExtended s with
  | some (.listed f x) => some (.listed f x)
  | _ => (readReceiver s).map .localFixture

def WholeReceiverWritten (s : Bytes) : WholeReceiver → Prop
  | .listed f x => ExtendedWritten s (.listed f x)
  | .localFixture r => (∀ f x, ¬ ExtendedWritten s (.listed f x)) ∧
      ReceiverWritten s r ∧ ∀ y, ReceiverWritten s y → y = r

theorem whole_receiver_exact (s : Bytes) (r : WholeReceiver) :
    readWholeReceiver s = some r ↔ WholeReceiverWritten s r := by
  constructor
  · intro h
    unfold readWholeReceiver at h
    split at h
    · rename_i x f z e
      cases h
      exact (extended_exact _ _).mp e
    · rename_i y no
      obtain ⟨v,a,rfl⟩ := Option.map_eq_some_iff.mp h
      have t := (read_receiver_exact _ _).mp a
      exact ⟨fun f z bad => no f z ((extended_exact _ _).mpr bad),t.1,t.2⟩
  · cases r with
    | listed f x =>
      intro h
      have e := (extended_exact s (.listed f x)).mpr (show ExtendedWritten s (.listed f x) from h)
      simp [readWholeReceiver,e]
    | localFixture r =>
      rintro ⟨no,w,e⟩
      have a := (read_receiver_exact _ _).mpr ⟨w,e⟩
      unfold readWholeReceiver
      split
      · rename_i x f g bad
        exact False.elim (no f g ((extended_exact _ _).mp bad))
      · simp [a]

structure FullCall where
  physical : FieldPacket
  binding : Bytes
  receiver : WholeReceiver
  method : Bytes
  argument : ExtendedArg
  deriving DecidableEq, Repr

def fullAt (raw : Bytes) (p : FieldPacket) : Option FullCall := do
  let n ← readBindingHead (bindingBytes raw p)
  let recv ← readWholeReceiver (originalSlice raw p.proposal.spans.receiver)
  let m ← readMethod (originalSlice raw p.proposal.spans.field)
  let arg ← readExtended (originalSlice raw p.proposal.spans.argument)
  return ⟨p,n,recv,m,arg⟩

def fullCall (raw : Bytes) : Option FullCall :=
  (fixedSourcePlan raw).bind (fullAt raw)

def AtWritten (raw : Bytes) (p : FieldPacket) (result : FullCall) : Prop :=
  p = result.physical ∧ BindingWritten (bindingBytes raw p) result.binding ∧
  WholeReceiverWritten (originalSlice raw p.proposal.spans.receiver) result.receiver ∧
  MethodWritten (originalSlice raw p.proposal.spans.field) result.method ∧
  ExtendedWritten (originalSlice raw p.proposal.spans.argument) result.argument

theorem full_at_exact (raw : Bytes) (p : FieldPacket) (out : FullCall) :
    fullAt raw p = some out ↔ AtWritten raw p out := by
  constructor
  · intro h
    unfold fullAt at h
    obtain ⟨n,b,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨recv,c,a⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨m,d,u⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨v,e,done⟩ := Option.bind_eq_some_iff.mp u
    cases done
    exact ⟨rfl,(binding_head_exact _ _).mp b,(whole_receiver_exact _ _).mp c,
      (method_exact _ _).mp d,(extended_exact _ _).mp e⟩
  · rintro ⟨rfl,b,c,d,e⟩
    simp [fullAt,(binding_head_exact _ _).mpr b,(whole_receiver_exact _ _).mpr c,
      (method_exact _ _).mpr d,(extended_exact _ _).mpr e]

def FullWritten (raw : Bytes) (out : FullCall) : Prop :=
  FixedSourceWritten raw out.physical ∧ AtWritten raw out.physical out

theorem full_call_exact (raw : Bytes) (out : FullCall) :
    fullCall raw = some out ↔ FullWritten raw out := by
  constructor
  · intro h
    unfold fullCall at h
    obtain ⟨p,scan,e⟩ := Option.bind_eq_some_iff.mp h
    have f := (full_at_exact _ _ _).mp e
    have eq := f.1
    subst p
    exact ⟨(fixed_source_plan_exact _ _).mp scan,f⟩
  · rintro ⟨scan,form⟩
    have a := (fixed_source_plan_exact _ _).mpr scan
    have b := (full_at_exact _ _ _).mpr form
    simp [fullCall,a,b]

def checkFullCall (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) : Option FullCall :=
  (alignFixedSource path raw snap).bind (fullAt raw)

theorem check_full_call_exact (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) (out : FullCall) :
    checkFullCall path raw snap = some out ↔ FullWritten raw out ∧
      ∃ t, OriginalWindowGuard.OriginalWritten path raw snap t ∧
        out.physical.proposal.spans = view t := by
  constructor
  · intro h
    unfold checkFullCall at h
    obtain ⟨p,check,r⟩ := Option.bind_eq_some_iff.mp h
    have w := (full_at_exact _ _ _).mp r
    have eq := w.1
    subst p
    obtain ⟨shape,tree⟩ := (align_fixed_source_exact _ _ _ _).mp check
    exact ⟨⟨shape,w⟩,tree⟩
  · rintro ⟨⟨shape,w⟩,tree⟩
    have p := (align_fixed_source_exact _ _ _ _).mpr ⟨shape,tree⟩
    have out' := (full_at_exact _ _ _).mpr w
    simp [checkFullCall,p,out']

#print axioms binding_head_exact
#print axioms whole_receiver_exact
#print axioms full_at_exact
#print axioms full_call_exact
#print axioms check_full_call_exact

end Dots.I137.C669
