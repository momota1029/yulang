import Receiver669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666

inductive TinyReceiver where
  | expression (a : TinyArgument)
  | nominal (n : Nominal)
  | lambdaField (l : LambdaField)
  deriving DecidableEq, Repr

def receiverChoices (s : Bytes) : List TinyReceiver :=
  ((readArgument s).map .expression).toList ++
  ((readNominal s).map .nominal).toList ++ ((readLambdaField s).map .lambdaField).toList

def ReceiverWritten (s : Bytes) : TinyReceiver → Prop
  | .expression a => ∃ inside, s = 40::(inside++[41]) ∧ InnerWritten inside a
  | .nominal n => NominalWritten s n
  | .lambdaField f => LambdaFieldWritten s f

theorem receiver_choices_exact (s : Bytes) (x : TinyReceiver) :
    x ∈ receiverChoices s ↔ ReceiverWritten s x := by
  unfold receiverChoices
  cases e : readArgument s <;> cases f : readNominal s <;> cases g : readLambdaField s <;>
    cases x <;>
    simp [ReceiverWritten,← argument_exact,← nominal_exact,← lambda_field_exact,e,f,g,eq_comm]

theorem receiver_choices_no_duplicate_value (s : Bytes) : (receiverChoices s).Nodup := by
  unfold receiverChoices
  cases e : readArgument s <;> cases f : readNominal s <;> cases g : readLambdaField s <;>
    simp

def readReceiver (s : Bytes) : Option TinyReceiver :=
  match receiverChoices s with
  | [x] => some x
  | _ => none

theorem read_receiver_exact (s : Bytes) (x : TinyReceiver) :
    readReceiver s = some x ↔ ReceiverWritten s x ∧
      ∀ y, ReceiverWritten s y → y = x := by
  have a : readReceiver s = some x ↔ receiverChoices s = [x] := by
    unfold readReceiver
    cases receiverChoices s with
    | nil => simp
    | cons v t => cases t <;> simp
  rw [a,OwnerShape.singleton_mem_iff]
  simp [receiver_choices_exact,receiver_choices_no_duplicate_value]

/-- The spelling at the field position is read in a fixed name slot, not
as an ordinary argument keyword. Actual contextual stops still require
the separate real CST observation. -/
def readMethod (s : Bytes) : Option Bytes :=
  match s with
  | 46::t =>
    match fixedName t with
    | some (.identifier,p) => if p.rest.isEmpty then some p.owned else none
    | _ => none
  | _ => none

def MethodWritten (s name : Bytes) : Prop :=
  s = 46::name ∧ fixedAsciiIdentifier name = some ⟨name,[]⟩ ∧ fixedInteger name = none

theorem method_exact (s name : Bytes) :
    readMethod s = some name ↔ MethodWritten s name := by
  constructor
  · intro h
    unfold readMethod at h
    split at h
    · rename_i x t
      split at h
      · rename_i p a
        split at h
        · rename_i empty
          have none : p.rest = [] := List.isEmpty_iff.mp empty
          have exactName := Option.some.inj h
          have belongs := (fixed_name_boundary_bytes _ _ _ a).1
          rw [none,List.append_nil] at belongs
          have tEq : t = name := belongs.symm.trans exactName
          subst name
          subst t
          cases i : fixedInteger p.owned with
          | none =>
            have x := fixed_name_identifier_fallback p.owned i
            rw [a] at x
            obtain ⟨z,seen,eq⟩ := Option.map_eq_some_iff.mp x.symm
            have id : z = p := congrArg Prod.snd eq
            subst z
            exact ⟨rfl,by cases p; simp_all,i⟩
          | some v =>
            have x := fixed_name_integer_first _ _ i
            rw [a] at x
            have neq := congrArg Prod.fst (Option.some.inj x)
            contradiction
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨rfl,body,withoutInteger⟩
    simp [readMethod,fixed_name_identifier_fallback _ withoutInteger,body]

structure ScopedCall where
  argumentSite : ArgPacket
  receiver : TinyReceiver
  method : Bytes
  deriving DecidableEq, Repr

def fromArgSite (raw : Bytes) (p : ArgPacket) : Option ScopedCall := do
  let r ← readReceiver (originalSlice raw p.physical.proposal.spans.receiver)
  let m ← readMethod (originalSlice raw p.physical.proposal.spans.field)
  return ⟨p,r,m⟩

def readCall (raw : Bytes) : Option ScopedCall := do
  let a ← argumentSite raw
  fromArgSite raw a

def CallWritten (raw : Bytes) (out : ScopedCall) : Prop :=
  SiteWritten raw out.argumentSite ∧
  ReceiverWritten (originalSlice raw out.argumentSite.physical.proposal.spans.receiver) out.receiver ∧
  (∀ r, ReceiverWritten (originalSlice raw out.argumentSite.physical.proposal.spans.receiver) r →
    r = out.receiver) ∧
  MethodWritten (originalSlice raw out.argumentSite.physical.proposal.spans.field) out.method

theorem original_call_exact (raw : Bytes) (out : ScopedCall) :
    readCall raw = some out ↔ CallWritten raw out := by
  constructor
  · intro h
    unfold readCall at h
    obtain ⟨a,site,rest⟩ := Option.bind_eq_some_iff.mp h
    unfold fromArgSite at rest
    obtain ⟨r,receiver,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨m,method,ended⟩ := Option.bind_eq_some_iff.mp tail
    cases ended
    have pair := (read_receiver_exact _ _).mp receiver
    exact ⟨(site_exact _ _).mp site,pair.1,pair.2,(method_exact _ _).mp method⟩
  · cases out with
    | mk a r m =>
      rintro ⟨site,inside,one,field⟩
      have a' := (site_exact _ _).mpr site
      have r' := (read_receiver_exact _ _).mpr ⟨inside,one⟩
      have m' := (method_exact _ _).mpr field
      simp [readCall,a',fromArgSite,r',m']

def checkCall (path : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) : Option ScopedCall := do
  let a ← checkArgSite path raw snap
  fromArgSite raw a

theorem check_call_exact (path : String) (raw : Bytes) (snap : OriginalWindowGuard.Observation)
    (out : ScopedCall) :
    checkCall path raw snap = some out ↔ CallWritten raw out ∧
      ∃ t, OriginalWindowGuard.OriginalWritten path raw snap t ∧
        out.argumentSite.physical.proposal.spans = view t := by
  constructor
  · intro h
    unfold checkCall at h
    obtain ⟨a,site,body⟩ := Option.bind_eq_some_iff.mp h
    have w := (checked_arg_site_exact _ _ _ _).mp site
    unfold fromArgSite at body
    obtain ⟨r,receiver,tail⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨m,method,ended⟩ := Option.bind_eq_some_iff.mp tail
    cases ended
    have pair := (read_receiver_exact _ _).mp receiver
    exact ⟨⟨w.1,pair.1,pair.2,(method_exact _ _).mp method⟩,w.2⟩
  · cases out with
    | mk a r m =>
      rintro ⟨⟨site,inside,one,field⟩,observed⟩
      have a' := (checked_arg_site_exact _ _ _ _).mpr ⟨site,observed⟩
      have r' := (read_receiver_exact _ _).mpr ⟨inside,one⟩
      have m' := (method_exact _ _).mpr field
      simp [checkCall,a',fromArgSite,r',m']

#print axioms receiver_choices_exact
#print axioms receiver_choices_no_duplicate_value
#print axioms read_receiver_exact
#print axioms method_exact
#print axioms original_call_exact
#print axioms check_call_exact

end Dots.I137.C669
