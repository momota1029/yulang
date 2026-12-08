import Goal.ApplyPrincipal
import Goal.ChecksC705
import Goal.Main
import Goal.FieldDemand

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ChecksC706

def emptyEnv : Env := ⟨[],[]⟩
def yes : Expr := .lit (.bool true)
def count : Expr := .lit (.int 9)
def invalid : Expr := .app count count
def duplicate : Expr := .record [(7,yes),(7,count)]
def firstDuplicate : Expr := .field duplicate 7
def hiddenInvalid : Expr := .record [(7,yes),(7,invalid)]
def nested : Expr := .field (.field (.record [(2,.record [(4,count)])]) 2) 4

def succeeds (env : Env) (e : Expr) : Bool :=
  match Impl.infer env e with
  | .ok _ => true
  | .error _ => false

#guard succeeds emptyEnv (.record [])
#guard succeeds emptyEnv duplicate
#guard succeeds emptyEnv firstDuplicate
#guard succeeds emptyEnv nested
#guard !succeeds emptyEnv (.field duplicate 6)
#guard !succeeds emptyEnv hiddenInvalid
#guard !succeeds emptyEnv (.field hiddenInvalid 7)

theorem empty_record_at_entry :
    Impl.infer emptyEnv (.record []) = .ok Records.empty.scheme := by
  rw [Impl.infer_record_eq,Impl.inferFields]
  rfl

def boolPacket := Impl.literalScheme (.bool true)
def intPacket := Impl.literalScheme (.int 9)

def duplicatePacket : Records.Packet :=
  Records.extend 7 boolPacket (Records.extend 7 intPacket Records.empty)

theorem duplicate_at_entry : Impl.infer emptyEnv duplicate = .ok duplicatePacket.scheme := by
  unfold duplicate
  rw [Impl.infer_record_eq,Impl.inferFields]
  have boolEq : Impl.infer emptyEnv yes = .ok boolPacket := Impl.keepBase _ _ _ rfl
  have intEq : Impl.infer emptyEnv count = .ok intPacket := Impl.keepBase _ _ _ rfl
  rw [boolEq,Impl.inferFields,intEq,Impl.inferFields]
  rfl

theorem duplicate_first_at_entry :
    Impl.infer emptyEnv firstDuplicate = .ok boolPacket := by
  unfold firstDuplicate
  rw [Impl.infer_field_eq,duplicate_at_entry]
  rfl

theorem first_result_exact_bool (t : MonoTy) (actual : boolPacket.Instance t) : t = .bool :=
  (Impl.literal_instance_iff (.bool true) t).mp actual

/-- Hidden duplicates cannot make a bad expression type-check. This follows
from the actual record-entry iff, not from a rule that inspects only the
visible prefix. -/
theorem rejects_hidden_invalid :
    ¬ (∃ s, Impl.infer emptyEnv hiddenInvalid = .ok s) := by
  intro hit
  have every := (Impl.infer_record_accepts_iff emptyEnv [(7,yes),(7,invalid)]).mp hit
  have chosen := every (7,invalid) (by simp)
  obtain ⟨s,got⟩ := chosen
  have noBase : Impl.inferBase emptyEnv invalid = .error .untypable := rfl
  unfold invalid at got noBase
  rw [Impl.infer_app_after_base_error _ _ _ _ noBase,
    Impl.keepBase emptyEnv count intPacket rfl] at got
  change Except.error InferError.untypable = Except.ok s at got
  contradiction

def sharedId : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
def rankEnvironment : Env := ⟨[sharedId],[]⟩
def distinctInstances : Expr :=
  .record [(2,.app (.var 0) count),(3,.app (.var 0) yes)]

#guard succeeds rankEnvironment distinctInstances
#guard succeeds rankEnvironment (.field distinctInstances 2)
#guard succeeds rankEnvironment (.field distinctInstances 3)

def recordSignature : Signature :=
  ⟨1,.record [(3,.param 0),(3,.int),(5,.arrow (.param 0) (.param 0))]⟩

#guard succeeds ⟨[recordSignature],[]⟩ (.field (.var 0) 3)
#guard succeeds ⟨[recordSignature],[]⟩ (.field (.var 0) 5)
#guard !succeeds ⟨[recordSignature],[]⟩ (.field (.var 0) 4)

def takesRecord : Signature := ⟨0,.arrow (.record [(7,.bool)]) .int⟩
def takesBool : Signature := ⟨0,.arrow .bool .int⟩
def recordEnvironment : Env := ⟨[takesRecord,takesBool],[]⟩

#guard succeeds recordEnvironment (.app (.var 0) duplicate)
#guard !succeeds recordEnvironment (.app (.var 0) (.record []))
#guard !succeeds recordEnvironment (.app (.var 0) (.record [(7,count),(7,yes)]))
#guard succeeds recordEnvironment (.app (.var 1) firstDuplicate)
#guard succeeds emptyEnv (.app (.field (.record [(8,.lam (.var 0))]) 8) yes)

def recordReceiver : Scheme :=
  ⟨0,[],.arrow (.record (.cons 7 .bool .nil)) .int⟩

def recordApplicationScheme : Scheme := ⟨3, [
  .subtype (.arrow (.record (.cons 7 .bool .nil)) .int) (.arrow (.param 0) (.param 1)),
  .accepts (.record (.cons 7 .bool (.cons 7 .int .nil))) (.param 0)],
  .param 1⟩

theorem record_argument_returned :
    Impl.infer recordEnvironment (.app (.var 0) duplicate) = .ok recordApplicationScheme :=
  Impl.keepBase _ _ _ rfl

theorem record_argument_result_int : recordApplicationScheme.Instance .int :=
  LexicalWitness.guided_instance recordApplicationScheme rfl

def reader : Expr := .lam (.field (.var 0) 7)
def nestedReader : Expr := .lam (.field (.field (.var 0) 2) 4)

#guard succeeds emptyEnv reader
#guard succeeds emptyEnv nestedReader
#guard succeeds emptyEnv (.app reader duplicate)
#guard !succeeds emptyEnv (.app reader (.record []))

def readerScheme : Scheme := ⟨2,
  [.subtype (.param 1) (.record (.cons 7 (.param 0) .nil))],
  .arrow (.param 1) (.param 0)⟩

theorem reader_at_entry : Impl.infer emptyEnv reader = .ok readerScheme :=
  Impl.keepBase _ _ _ rfl

private def intReaderAssignment (p : Polarity) (i : Fin 2) : Ty Empty p :=
  if i.val = 0 then .int else .record (.cons 7 .int .nil)

theorem reader_integer_instance :
    readerScheme.Instance (.arrow (.record (.cons 7 .int .nil)) .int) := by
  refine ⟨intReaderAssignment,?_,?_,rfl⟩
  · intro i casts k q h
    by_cases id : i.val = 0
    · simp [intReaderAssignment,id] at h ⊢
      exact PolarView.demandView_guarantees (.int : MonoTy) casts k q h
    · simp [intReaderAssignment,id] at h ⊢
      exact PolarView.demandView_guarantees (.record (.cons 7 .int .nil)) casts k q h
  · intro b used
    change b ∈ [Bound.subtype (Ty.param (1 : Fin 2))
      (.record (.cons 7 (.param 0) .nil))] at used
    have same := List.mem_singleton.mp used
    subst b
    exact Order.subtype_refl (.record (.cons 7 .int .nil))

def packParameter : Expr := .lam (.record [(7,.var 0),(8,.var 0)])
def packProjection : Expr := .lam (.record [(4,.field (.var 0) 7)])

#guard succeeds emptyEnv packParameter
#guard succeeds emptyEnv packProjection
#guard succeeds emptyEnv (.lam (.record [(7,yes),(7,.var 0)]))
#guard !succeeds emptyEnv (.lam (.record [(7,yes),(7,.var 1)]))
#guard !succeeds emptyEnv (.lam (.record [(7,yes),(7,invalid)]))
#guard succeeds emptyEnv (.lam (.record [(7,.record [(8,.var 0)])]))

def packScheme : Scheme := ⟨2,[],
  .arrow (.inter (.param 0) (.param 1)) (.record (.cons 7 (.param 0) (.cons 8 (.param 1) .nil)))⟩

theorem pack_parameter_at_entry : Impl.infer emptyEnv packParameter = .ok packScheme :=
  Impl.keepBase _ _ _ rfl

theorem pack_parameter_bool :
    packScheme.Instance (.arrow (.inter .bool .bool) (.record (.cons 7 .bool (.cons 8 .bool .nil)))) := by
  refine ⟨fun _ _ => .bool,?_,?_,rfl⟩
  · intro i casts k q h
    exact PolarView.demandView_guarantees (.bool : MonoTy) casts k q h
  · intro b used
    exact False.elim ((List.not_mem_nil : b ∉ []) used)

def projectionCallEnv : Env := ⟨[takesBool],[]⟩

def callProjected : Expr := .lam (.app (.var 1) (.field (.var 0) 7))
def callNestedProjection : Expr := .lam (.app (.var 1) (.field (.field (.var 0) 2) 7))
def callProjectionScheme : Scheme :=
  ⟨5,[.subtype (.arrow .bool .int) (.arrow (.param 0) (.param 1))],
    .arrow (.record (.cons 7 (.param 0) .nil)) (.param 1)⟩

#guard succeeds projectionCallEnv callProjected
#guard succeeds projectionCallEnv callNestedProjection
#guard succeeds projectionCallEnv (.app callProjected duplicate)
#guard !succeeds projectionCallEnv (.app callProjected (.record [(7,count)]))
#guard !succeeds projectionCallEnv (.app callProjected (.record []))
#guard !succeeds emptyEnv callProjected
#guard succeeds projectionCallEnv
  (.lam (.record [(1,.field (.var 0) 7),(2,.app (.var 1) (.field (.var 0) 7))]))

theorem call_projection_at_entry :
    Impl.infer projectionCallEnv callProjected = .ok callProjectionScheme :=
  Impl.keepBase _ _ _ rfl

theorem call_projection_instance :
    callProjectionScheme.Instance (.arrow (.record (.cons 7 .bool .nil)) .int) :=
  LexicalWitness.guided_instance callProjectionScheme rfl

def returnedRecord : Expr := .app packParameter yes
def projectedReturn : Expr := .field returnedRecord 8
def bottomValue : Signature := ⟨0,.never⟩
def bottomEnv : Env := ⟨[bottomValue],[]⟩
def bottomScheme : Scheme := ⟨0,[],.never⟩

#guard succeeds emptyEnv returnedRecord
#guard succeeds emptyEnv projectedReturn
#guard !succeeds emptyEnv (.field returnedRecord 12)
#guard succeeds emptyEnv (.field
  (.app (.lam (.record [(1,.record [(2,.var 0)])])) count) 1)
#guard succeeds emptyEnv (.field (.field
  (.app (.lam (.record [(1,.record [(2,.var 0)])])) count) 1) 2)
#guard succeeds bottomEnv (.field (.var 0) 99)

def returnedRecordScheme : Scheme := ⟨4,[
  .subtype (.arrow (.inter (.param 2) (.param 3))
    (.record (.cons 7 (.param 2) (.cons 8 (.param 3) .nil))))
    (.arrow (.param 0) (.param 1)),
  .accepts .bool (.param 0)], .param 1⟩

theorem returned_record_at_entry :
    Impl.infer emptyEnv returnedRecord = .ok returnedRecordScheme :=
  Impl.keepBase _ _ _ rfl

theorem projection_of_result_at_entry :
    Impl.infer emptyEnv projectedReturn = .ok (Records.bounded returnedRecordScheme 8) := by
  unfold projectedReturn
  rw [Impl.infer_field_eq,returned_record_at_entry]
  rfl

theorem bottom_projection_at_entry :
    Impl.infer bottomEnv (.field (.var 0) 99) = .ok (Records.bounded bottomScheme 99) := by
  rw [Impl.infer_field_eq,Impl.keepBase bottomEnv (.var 0) bottomScheme rfl]
  rfl

theorem bottom_projection_covers (type : MonoTy) : (Records.bounded bottomScheme 99).Instance type :=
  Records.bounded_pack bottomScheme 99 .never type
    ⟨fun _ i => i.elim0,fun i => i.elim0,
      fun bound used => False.elim ((List.not_mem_nil : bound ∉ []) used),rfl⟩
    (Order.never_is_bottom _)

/-- These source forms force the composition path: the closed projected
argument is not a lexical binder path. -/
def bottomCall : Expr := .app (.var 0) firstDuplicate

def makeCallableRecord : Expr := .lam (.record [(8,.var 1)])
def callableRecord : Expr := .app makeCallableRecord (.lit .unit)
def projectCallable : Expr := .field callableRecord 8

#guard succeeds bottomEnv bottomCall
#guard succeeds projectionCallEnv (.app projectCallable firstDuplicate)
#guard !succeeds projectionCallEnv (.app projectCallable (.field
  (.record [(7,count),(7,yes)]) 7))
#guard !succeeds emptyEnv (.app (.field (.record [(7,count)]) 7) firstDuplicate)

theorem bottom_call_uses_bounded_packet :
    Impl.infer bottomEnv bottomCall = .ok (BoundedCall.packet bottomScheme boolPacket) := by
  have dup : Impl.infer bottomEnv duplicate = .ok duplicatePacket.scheme := by
    unfold duplicate
    rw [Impl.infer_record_eq,Impl.inferFields,Impl.keepBase bottomEnv yes boolPacket rfl,
      Impl.inferFields,Impl.keepBase bottomEnv count intPacket rfl,Impl.inferFields]
    rfl
  have first : Impl.infer bottomEnv firstDuplicate = .ok boolPacket := by
    unfold firstDuplicate
    rw [Impl.infer_field_eq,dup]
    rfl
  unfold bottomCall
  rw [Impl.infer_app_after_base_error _ _ _ _ rfl,Impl.keepBase bottomEnv (.var 0) bottomScheme rfl,first]
  rfl

theorem bottom_call_covers (t : MonoTy) :
    (BoundedCall.packet bottomScheme boolPacket).Instance t := by
  apply BoundedCall.pack _ _ .never .bool .bool t
  · exact ⟨fun _ i => i.elim0,fun i => i.elim0,(fun b h => False.elim ((List.not_mem_nil : b ∉ []) h)),rfl⟩
  · exact (Impl.literal_instance_iff _ _).mpr rfl
  · exact Order.never_is_bottom _
  · exact (GroundCheck.accepts_iff _ _).mp rfl

/-- The same literal-let rule works across a nested binder and in the
argument position of the public composition path. -/
def literalLet : Expr := .letE (.lit .unit) (.var 0)
def nestedLiteralLets : Expr :=
  .letE yes (.letE count (.record [(1,.var 1),(2,.var 0)]))
def captureLiteral : Expr := .letE count (.lam (.record [(1,.var 1),(2,.var 0)]))
def useLiteralLetArg : Expr := .app (.var 0) (.letE yes (.var 0))

#guard succeeds emptyEnv literalLet
#guard succeeds emptyEnv nestedLiteralLets
#guard succeeds emptyEnv captureLiteral
#guard succeeds emptyEnv (.field nestedLiteralLets 2)
#guard succeeds projectionCallEnv useLiteralLetArg
#guard !succeeds projectionCallEnv (.app (.var 0) (.letE count (.var 0)))
#guard !succeeds emptyEnv (.letE yes (.var 1))
#guard !succeeds emptyEnv (.letE (.app (.lam (.var 0)) (.lit .unit)) (.var 0))

theorem literal_let_at_entry :
    Impl.infer emptyEnv literalLet = .ok (Impl.literalScheme .unit) := by
  unfold literalLet
  rw [Impl.infer_literal_let]
  exact Impl.keepBase _ _ _ rfl

theorem literal_let_is_unit :
    (Impl.literalScheme .unit).Instance .unit :=
  (Impl.literal_instance_iff .unit .unit).mpr rfl

def unitToBool : Signature := ⟨0,.arrow .unit .bool⟩
def groundCallEnv : Env := ⟨[unitToBool],[]⟩
def groundCall : Expr := .app (.var 0) (.lit .unit)
def computedLet : Expr := .letE groundCall (.var 0)
def groundCallScheme : Scheme :=
  Apply.packet ⟨0,[],.arrow .unit .bool⟩ (Impl.literalScheme .unit) .unit .bool

#guard succeeds groundCallEnv computedLet
#guard succeeds groundCallEnv (.letE groundCall (.record [(1,.var 0),(2,.var 0)]))
#guard succeeds ⟨[takesBool,unitToBool],[]⟩
  (.app (.var 0) (.letE (.app (.var 1) (.lit .unit)) (.var 0)))
#guard !succeeds ⟨[takesRecord,unitToBool],[]⟩
  (.app (.var 0) (.letE (.app (.var 1) (.lit .unit)) (.var 0)))

def unitToRecord : Signature := ⟨0,.arrow .unit (.record [(7,.bool),(7,.int)])⟩
def unitToFunction : Signature := ⟨0,.arrow .unit (.arrow .bool .int)⟩

#guard succeeds ⟨[unitToRecord],[]⟩ (.letE groundCall (.field (.var 0) 7))
#guard !succeeds ⟨[unitToRecord],[]⟩ (.letE groundCall (.field (.var 0) 6))
#guard succeeds ⟨[unitToFunction],[]⟩ (.letE groundCall (.app (.var 0) yes))
#guard !succeeds ⟨[unitToFunction],[]⟩ (.letE groundCall (.app (.var 0) count))

theorem computed_closed_let_at_entry :
    Impl.infer groundCallEnv computedLet = .ok (Impl.literalScheme (.bool false)) := by
  unfold computedLet
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase groundCallEnv groundCall groundCallScheme rfl]
  exact Impl.keepBase _ _ _ rfl

theorem computed_closed_let_bool :
    Typing groundCallEnv computedLet .bool :=
  (Impl.implemented_returns_are_sound _ _ _ computed_closed_let_at_entry).2 _
    ((Impl.literal_instance_iff _ _).mpr rfl)

def reopensIdentity : Expr := .letE (.lam (.var 0)) distinctInstances
abbrev sharedIdScheme : Scheme := ⟨1,[],.arrow (.param 0) (.param 0)⟩
abbrev calledIdInt : Scheme := Apply.packet sharedIdScheme intPacket (.param 0) (.param 0)
abbrev calledIdBool : Scheme := Apply.packet sharedIdScheme boolPacket (.param 0) (.param 0)
def polyPair : Records.Packet :=
  Records.extend 2 calledIdInt (Records.extend 3 calledIdBool Records.empty)

#guard succeeds emptyEnv reopensIdentity
#guard succeeds emptyEnv (.field reopensIdentity 2)
#guard succeeds emptyEnv (.field reopensIdentity 3)
#guard succeeds emptyEnv (.letE (.lam (.var 0)) (.app (.var 0) (.var 0)))
#guard !succeeds emptyEnv (.letE LexicalWitness.selfApplication (.var 0))

theorem poly_let_at_entry :
    Impl.infer emptyEnv reopensIdentity = .ok polyPair.scheme := by
  unfold reopensIdentity
  rw [Impl.infer_value_let _ _ _ rfl, Impl.keepBase emptyEnv (.lam (.var 0)) sharedIdScheme rfl]
  change Impl.infer rankEnvironment distinctInstances = .ok polyPair.scheme
  unfold distinctInstances
  rw [Impl.infer_record_eq,Impl.inferFields,
    Impl.keepBase rankEnvironment (.app (.var 0) count) calledIdInt rfl,Impl.inferFields,
    Impl.keepBase rankEnvironment (.app (.var 0) yes) calledIdBool rfl,Impl.inferFields]
  rfl

private theorem intUse : calledIdInt.Instance .int := by
  refine ⟨fun _ _ => .int,?_,?_,rfl⟩
  · intro i casts k q h
    exact PolarView.demandView_guarantees (.int : MonoTy) casts k q h
  · intro b used
    change b ∈ [Bound.accepts .int (.param 0)] at used
    have only := List.mem_singleton.mp used
    subst b
    exact (GroundCheck.accepts_iff _ _).mp rfl

private theorem boolUse : calledIdBool.Instance .bool := by
  refine ⟨fun _ _ => .bool,?_,?_,rfl⟩
  · intro i casts k q h
    exact PolarView.demandView_guarantees (.bool : MonoTy) casts k q h
  · intro b used
    change b ∈ [Bound.accepts .bool (.param 0)] at used
    have only := List.mem_singleton.mp used
    subst b
    exact (GroundCheck.accepts_iff _ _).mp rfl

theorem polymorphic_uses_keep_distinct_types :
    polyPair.scheme.Instance (.record (.cons 2 .int (.cons 3 .bool .nil))) :=
  Records.extend_pack 2 calledIdInt _ .int _ intUse
    (Records.extend_pack 3 calledIdBool Records.empty .bool .nil boolUse Records.empty_has_model)


def oneWildcard : Expr := .caseE count [(.wildcard,yes)]
def oneBind : Expr := .caseE count [(.bind,.var 0)]

#guard succeeds emptyEnv oneWildcard
#guard succeeds emptyEnv oneBind
#guard succeeds projectionCallEnv (.app (.var 0) (.caseE yes [(.bind,.var 0)]))
#guard !succeeds emptyEnv (.caseE invalid [(.wildcard,yes)])
#guard !succeeds emptyEnv (.caseE count [(.bind,.var 1)])
#guard !succeeds emptyEnv (.caseE count [])

theorem singleton_wildcard_at_entry :
    Impl.infer emptyEnv oneWildcard = .ok boolPacket := by
  unfold oneWildcard
  rw [Impl.infer_wildcard_case,Impl.keepBase emptyEnv count intPacket rfl]
  exact Impl.keepBase _ _ _ rfl

theorem singleton_bind_at_entry :
    Impl.infer emptyEnv oneBind = .ok intPacket := by
  unfold oneBind
  rw [Impl.infer_bind_case,Impl.keepBase emptyEnv count intPacket rfl]
  exact Impl.keepBase _ _ _ rfl

theorem singleton_bind_int : Typing emptyEnv oneBind .int :=
  (Impl.implemented_returns_are_sound _ _ _ singleton_bind_at_entry).2 _
    ((Impl.literal_instance_iff _ _).mpr rfl)


end Yulang.Goal.ChecksC706
