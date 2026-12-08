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

end Yulang.Goal.ChecksC706
