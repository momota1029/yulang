import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Noninterference654
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperBytes643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure CallParts655 where
  binding : String
  receiver : String
  method : String
  argument : String
  deriving DecidableEq, Repr

def CallParts655.beforeReceiver (p : CallParts655) : String := "my " ++ p.binding ++ " = ("
def CallParts655.beforeMethod (p : CallParts655) : String := p.beforeReceiver ++ p.receiver ++ ")."
def CallParts655.beforeArgument (p : CallParts655) : String := p.beforeMethod ++ p.method ++ " ("
def CallParts655.emit (p : CallParts655) : String := p.beforeArgument ++ p.argument ++ ")"

def frameParts655 (s : String) : Option CallParts655 := do
  let (b,r) ← splitFirst (← unframe s "my " ")") " = ("
  let (x,r) ← splitFirst r ")."
  let (m,a) ← splitFirst r " ("
  return ⟨← ident b,x,← ident m,← ident a⟩

def parseParts655 (s : String) : Option CallParts655 :=
  (frameParts655 s).filter (fun p => p.emit == s)

def PartsWritten655 (s : String) (p : CallParts655) : Prop :=
  frameParts655 s = some p ∧ p.emit = s

theorem parse_parts_exact655 (s : String) (p : CallParts655) :
    parseParts655 s = some p ↔ PartsWritten655 s p := by
  simp [parseParts655,PartsWritten655,Option.filter_eq_some_iff]

inductive UpperReceiver655 where
  | field (w : FieldLit)
  | nominal (w : NomLit)
  deriving DecidableEq, Repr

def UpperReceiver655.emit : UpperReceiver655 → String
  | .field f => f.emit
  | .nominal n => n.emit

def UpperReceiver655.WellFormed : UpperReceiver655 → Prop
  | .field f => f.Lex
  | .nominal n => n.Lex

instance (r : UpperReceiver655) : Decidable r.WellFormed := by
  cases r <;> unfold UpperReceiver655.WellFormed <;> infer_instance

def parseUpperReceiver655 (s : String) : Option UpperReceiver655 :=
  if !(upperEnvelopeMarker s) then none else
    (if s.toList.head? == some '{' then (readField s).map UpperReceiver655.field
      else (readNom s).map UpperReceiver655.nominal).bind
        (fun u => if u.WellFormed ∧ u.emit = s then some u else none)

def UpperReceiverWritten655 (s : String) (u : UpperReceiver655) : Prop :=
  upperEnvelopeMarker s = true ∧ u.WellFormed ∧ u.emit = s ∧
  match u with
  | .field f => s.toList.head? = some '{' ∧ readField s = some f
  | .nominal v => s.toList.head? ≠ some '{' ∧ readNom s = some v

theorem upper_receiver_exact655 (s : String) (u : UpperReceiver655) :
    parseUpperReceiver655 s = some u ↔ UpperReceiverWritten655 s u := by
  constructor
  · intro h
    unfold parseUpperReceiver655 at h
    split at h
    · contradiction
    · rename_i valid
      have mark : upperEnvelopeMarker s = true := by
        cases e : upperEnvelopeMarker s <;> simp_all
      obtain ⟨r,read,g⟩ := Option.bind_eq_some_iff.mp h
      split at g
      · rename_i ok
        cases Option.some.inj g
        refine ⟨mark,ok.1,ok.2,?_⟩
        split at read
        · rename_i field
          obtain ⟨f,fr,eq⟩ := Option.map_eq_some_iff.mp read
          cases eq
          exact ⟨beq_iff_eq.mp field,fr⟩
        · rename_i nominal
          obtain ⟨v,vr,eq⟩ := Option.map_eq_some_iff.mp read
          cases eq
          exact ⟨fun h => nominal (beq_iff_eq.mpr h),vr⟩
      · contradiction
  · rintro ⟨mark,lex,emit,kind⟩
    cases u with
    | field f =>
      obtain ⟨shape,read⟩ := kind
      simp [parseUpperReceiver655,mark,shape,read,lex,emit]
    | nominal n =>
      obtain ⟨shape,read⟩ := kind
      have tested : (s.toList.head? == some '{') = false := by
        cases e : (s.toList.head? == some '{') <;> simp_all only [beq_iff_eq]
      simp [parseUpperReceiver655,mark,tested,read,lex,emit]

structure UpperTerminal655 where
  block : Block
  parts : CallParts655
  receiver : UpperReceiver655
  receiverAt : FileSite
  methodAt : FileSite
  argumentAt : FileSite
  deriving DecidableEq, Repr

def slots655 (b : Block) (p : CallParts655) (r : UpperReceiver655) : UpperTerminal655 :=
  ⟨b,p,r,tokenSite b p.beforeReceiver p.receiver,tokenSite b p.beforeMethod p.method,
    tokenSite b p.beforeArgument p.argument⟩

def TerminalWindows655 (f : OriginalFile) (t : UpperTerminal655) : Prop :=
  sliceWritten f t.receiverAt t.parts.receiver ∧
  sliceWritten f t.methodAt t.parts.method ∧
  sliceWritten f t.argumentAt t.parts.argument

def readTerminal655 (e : ReadEntry) (q : OriginalOccurrence) : Option UpperTerminal655 := do
  let b ← checkedCallBlock e q
  let p ← parseParts655 b.text
  let r ← parseUpperReceiver655 p.receiver
  let t := slots655 b p r
  if checkToken e.file t.receiverAt p.receiver && checkToken e.file t.methodAt p.method &&
      checkToken e.file t.argumentAt p.argument then some t else none

def TerminalWritten655 (e : ReadEntry) (q : OriginalOccurrence) (t : UpperTerminal655) : Prop :=
  CallWritten e q t.block ∧ PartsWritten655 t.block.text t.parts ∧
  UpperReceiverWritten655 t.parts.receiver t.receiver ∧
  t = slots655 t.block t.parts t.receiver ∧ TerminalWindows655 e.file t

theorem terminal_exact655 (e : ReadEntry) (q : OriginalOccurrence) (t : UpperTerminal655) :
    readTerminal655 e q = some t ↔ TerminalWritten655 e q t := by
  constructor
  · intro rd
    simp only [readTerminal655,Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
    obtain ⟨b,bw,p,pw,r,rw,rest⟩ := rd
    split at rest
    · rename_i win
      cases Option.some.inj rest
      have both := Bool.and_eq_true_iff.mp win
      have first := Bool.and_eq_true_iff.mp both.1
      exact ⟨(call_block_exact _ _ _).mp bw,(parse_parts_exact655 _ _).mp pw,
        (upper_receiver_exact655 _ _).mp rw,rfl,(check_token_exact _ _ _).mp first.1,
        (check_token_exact _ _ _).mp first.2,(check_token_exact _ _ _).mp both.2⟩
    · contradiction
  · rintro ⟨b,p,r,eq,recv,method,arg⟩
    have er := (call_block_exact _ _ _).mpr b
    have ep := (parse_parts_exact655 _ _).mpr p
    have eu := (upper_receiver_exact655 _ _).mpr r
    have a := (check_token_exact _ _ _).mpr recv
    have m := (check_token_exact _ _ _).mpr method
    have n := (check_token_exact _ _ _).mpr arg
    rw [eq] at a m n
    simp only [slots655] at a m n
    simpa [readTerminal655,er,ep,eu,slots655,a,m,n] using congrArg some eq.symm

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
