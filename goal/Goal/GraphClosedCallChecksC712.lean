import Goal.ApplyPrincipal
import Goal.GraphFreeDemandChecksC712
import Goal.CaseArgumentChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphClosedCallChecksC712

open GraphRuntimeC712 (normalized_search_complete)

abbrev env := CaseArgumentChecksC711.env
def casesArg (last : Literal) : Expr :=
  .caseE (.lit .unit) [(.wildcard,.lit (.int 7)),(.wildcard,.lit last)]
def call (last : Literal) : Expr := .lam (.app (.var 1) (casesArg last))

theorem closed_call_source_typed (n : Int) : Typing env (call (.int n)) (.arrow .any .bool) := by
  let ctx : List Binding := .parameter .any::env.locals.map Binding.signature
  have f : LocalTyping [] ctx (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have arg : LocalTyping [] ctx (casesArg (.int n)) (.int : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.lit (.int 7)),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int 7))
        (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int n)) ArmsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app f (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

def raw (v : Literal) := SharedSourceChecksC711.raw env (call v)
def succeeds (v : Literal) : Bool :=
  match Impl.infer env (call v) with | .ok _ => true | .error _ => false

#guard (raw (.int 9)).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some true)
#guard (raw (.bool false)).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some false)
#guard succeeds (.int 9)
#guard !succeeds (.bool false)

-- A single fresh demand view must satisfy both domains. They do not
-- become independent alternative witnesses. Bottom can satisfy both.
def callsBoth (arg : MonoTy) : Scheme := ⟨2,
  [.subtype (.arrow .int .unit) (.arrow (.param 0) (.param 1)),
   .subtype (.arrow .bool .unit) (.arrow (.param 0) (.param 1)),
   .accepts (MonomorphicCtor.liftClosed arg) (.param 0)],.param 1⟩
#guard GraphNormalize.decision (callsBoth .never) == some true
#guard GraphNormalize.decision (callsBoth .int) == some false

-- Domain elimination must not choose a new producer view for a live slot.
def blockedCall : Scheme := ⟨2,
  [.subtype (.arrow .int .unit) (.arrow (.param 0) (.param 1)),
   .subtype (.param 0) .int],.param 1⟩
#guard GraphNormalize.decision blockedCall |>.isNone

#eval [raw (.int 9),raw (.bool false)].map (fun o => o.map (fun p =>
  (p.parameters,p.bounds.length,(GraphNormalize.view p).map (·.bounds.length),
    (GraphNormalize.working p).map (·.bounds.length),GraphNormalize.decision p)))

/-- This actual source used to require a witness heuristic: its
demand and producer constraints are separated only after safe erasure. -/
def selfAndClosedCall (last : Literal) : Expr :=
  .lam (.record [(0,.app (.var 0) (.var 0)),(1,.app (.var 1) (casesArg last))])

def selfAndClosedRaw (last : Literal) : Option (Nat × Nat × Option Bool) :=
  (SharedSourceChecksC711.raw env (selfAndClosedCall last)).map (fun s =>
    (s.parameters,s.bounds.length,GraphNormalize.decision s))

def selfAndClosedReturned (last : Literal) : Option Nat :=
  match Impl.infer env (selfAndClosedCall last) with
  | .ok s => some s.bounds.length
  | .error _ => none

#guard selfAndClosedRaw (.int 3) == some (7,3,some true)
#guard selfAndClosedRaw (.bool true) == some (7,3,some false)
#guard selfAndClosedReturned (.int 3) == some 3
#guard (GraphFreeDemand.shrink BottomCertificateC711.forcedCycle).bounds.length == 2

def duplicatedCallback : Expr :=
  .caseE (.lit .unit) [(.wildcard,.var 2),(.wildcard,.var 2)]
def callbackRecord : Expr := .record [(0,.app duplicatedCallback (.var 1))]
def delayedRecord : Expr := .lam (.app (.lam callbackRecord) (.lit .unit))
def expectedRecord : MonoTy := .record (.cons 0 .bool .nil)

theorem delayedRecord_body_typed :
    LocalTyping [] (.parameter (.int : Demand)::env.locals.map Binding.signature)
      (.app (.lam callbackRecord) (.lit .unit)) expectedRecord := by
  let ctx : List Binding := .parameter (.any : Demand):: .parameter (.int : Demand)::env.locals.map Binding.signature
  have readF : LocalTyping [] ctx (.var 2) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have readX : LocalTyping [] ctx (.var 1) (.int : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  have branch : LocalTyping [] ctx duplicatedCallback (.arrow .int .bool : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 2),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl readF (ArmsTyping.cons (locals := []) rfl readF ArmsTyping.nil))
  have body : LocalTyping [] ctx callbackRecord expectedRecord :=
    LocalTyping.record (.cons (LocalTyping.app branch readX) .nil)
  exact LocalTyping.app (LocalTyping.lam body)
    (LocalTyping.check (LocalTyping.lit (value := .unit)) (FunctionOrder.acceptsAny _ _))

theorem delayedRecord_typed : Typing env delayedRecord (.arrow .int expectedRecord) :=
  LocalTyping.lam delayedRecord_body_typed

def consumedRecord : Expr :=
  .lam (.field (.app (.lam callbackRecord) (.lit .unit)) 0)

theorem consumedRecord_typed : Typing env consumedRecord (.arrow .int .bool) :=
  LocalTyping.lam (LocalTyping.field delayedRecord_body_typed)

def consumedRecordAccepted : Bool :=
  match Impl.infer env consumedRecord with | .ok _ => true | .error _ => false

#guard (SharedSourceChecksC711.raw env consumedRecord).any
  (fun packet => packet.parameters == 8 && packet.bounds.length == 4 &&
    GraphNormalize.decision packet == some true)
#guard consumedRecordAccepted

def delayedRecordAccepted : Bool :=
  match Impl.infer env delayedRecord with | .ok _ => true | .error _ => false

#guard (SharedSourceChecksC711.raw env delayedRecord).any
  (fun packet => packet.parameters == 7 && packet.bounds.length == 3 &&
    GraphNormalize.decision packet == some true)
#guard delayedRecordAccepted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem consumedRecord_returns :
    ∃ result, Impl.infer env consumedRecord = .ok result := by
  have yes : consumedRecordAccepted = true := by cbv
  unfold consumedRecordAccepted at yes
  cases result : Impl.infer env consumedRecord with
  | ok s => exact ⟨s,rfl⟩
  | error why => simp [result] at yes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem delayedRecord_returns :
    ∃ result, Impl.infer env delayedRecord = .ok result := by
  have yes : delayedRecordAccepted = true := by cbv
  unfold delayedRecordAccepted at yes
  cases result : Impl.infer env delayedRecord with
  | ok s => exact ⟨s,rfl⟩
  | error why => simp [result] at yes

abbrev nestedCeilingUse : Scheme :=
  ⟨2,[.subtype (.record (.cons 0 (.param 0) .nil)) (.param 1),
    .accepts .bool (.record (.cons 0 (.param 1) .nil))],.param 1⟩

#guard (GraphFreeDemand.bridge nestedCeilingUse).isNone

-- A result slot constrained later is not a free ceiling.
abbrev usedRecordCeiling : Scheme :=
  ⟨2,[.subtype (.record (.cons 0 (.param 0) .nil)) (.param 1),
      .subtype (.param 1) .int],.param 1⟩
#guard (GraphFreeDemand.shrink usedRecordCeiling).bounds.length == 2

#print axioms delayedRecord_typed
#print axioms consumedRecord_typed
#print axioms delayedRecord_returns
#print axioms consumedRecord_returns

#print axioms closed_call_source_typed

end Yulang.Goal.GraphClosedCallChecksC712

namespace Yulang.Goal.IdentityProjection
abbrev idSig : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
abbrev env : Env := ⟨[idSig],[]⟩
abbrev ctx : List Binding := [.parameter .int,.signature idSig]
abbrev recordInt (label : Nat) : MonoTy := .record (.cons label .int .nil)
abbrev nestedInt : MonoTy := .record (.cons 0 (recordInt 1) .nil)
abbrev shallowValue : Expr := .record [(0,.var 0)]
abbrev nestedValue : Expr := .record [(0,.record [(1,.var 0)])]
abbrev chooseId : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
abbrev shallow : Expr := .lam (.field (.app chooseId shallowValue) 0)
abbrev nested : Expr := .lam (.field (.field (.app chooseId nestedValue) 0) 1)

theorem case_identity_typed_in (γ : List Binding) (inScope : γ[1]? = some (.signature idSig))
    (ty : MonoTy) :
    LocalTyping [] γ chooseId (.arrow (PolarView.demandView ty) ty : MonoTy) := by
  let a : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .producer => ty | .demand => PolarView.demandView ty
  have instantiated : Signature.Instance idSig (.arrow (PolarView.demandView ty) ty) := by
    exact ⟨a,fun _ => PolarView.demandView_guarantees ty,by simp [idSig],rfl⟩
  have child : LocalTyping [] γ (.var 1) (.arrow (PolarView.demandView ty) ty : MonoTy) :=
    LocalTyping.var inScope (BindingTyping.signature instantiated)
  exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
    (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := []) rfl child (ArmsTyping.cons (locals := []) rfl child ArmsTyping.nil))

theorem case_identity_typed (ty : MonoTy) :
    LocalTyping [] ctx chooseId (.arrow (PolarView.demandView ty) ty : MonoTy) :=
  case_identity_typed_in ctx rfl ty

theorem captured_int : LocalTyping [] ctx (.var 0) (.int : MonoTy) :=
  LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))

theorem shallow_typed : Typing env shallow (.arrow .int .int) := by
  have recordTyped : LocalTyping [] ctx shallowValue (recordInt 0) :=
    LocalTyping.record (FieldsTyping.cons captured_int FieldsTyping.nil)
  have arg : LocalTyping [] ctx shallowValue (PolarView.demandView (recordInt 0)) :=
    LocalTyping.check recordTyped ((GroundCheck.accepts_iff _ _).mp rfl)
  exact LocalTyping.lam (LocalTyping.field (LocalTyping.app (case_identity_typed (recordInt 0)) arg))

theorem nested_typed : Typing env nested (.arrow .int .int) := by
  have recordTyped : LocalTyping [] ctx nestedValue nestedInt :=
    LocalTyping.record (FieldsTyping.cons
      (LocalTyping.record (FieldsTyping.cons captured_int FieldsTyping.nil)) FieldsTyping.nil)
  have arg : LocalTyping [] ctx nestedValue (PolarView.demandView nestedInt) :=
    LocalTyping.check recordTyped ((GroundCheck.accepts_iff _ _).mp rfl)
  exact LocalTyping.lam (LocalTyping.field
    (LocalTyping.field (LocalTyping.app (case_identity_typed nestedInt) arg)))

def accepted (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

/-- The original linked packet is now accepted. The shape preparation
does not replace the scheme that callers instantiate. -/
theorem shallow_returns_principal :
    ∃ s, Impl.infer env shallow = .ok s ∧
      ∀ t, Typing env shallow t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted shallow = true := by cbv
  cases ret : Impl.infer env shallow with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [accepted,ret] at ok

theorem nested_returns_principal :
    ∃ s, Impl.infer env nested = .ok s ∧
      ∀ t, Typing env nested t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted nested = true := by cbv
  cases ret : Impl.infer env nested with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [accepted,ret] at ok

def wrongLabel : Expr := .lam (.field (.app chooseId shallowValue) 1)

#guard (SharedSourceChecksC711.raw env shallow).any (fun p => GraphNormalize.decision p == some true)
#guard (SharedSourceChecksC711.raw env nested).any (fun p => GraphNormalize.decision p == some true)
#guard (SharedSourceChecksC711.raw env wrongLabel).any (fun p =>
  GraphNormalize.decision p == some false)
#guard !accepted wrongLabel

abbrev labelledCycle : Scheme :=
  ⟨1,[.subtype (.param 0) (.record (.cons 0 (.param 0) .nil))],.param 0⟩

abbrev coupledProjection : Scheme :=
  ⟨2,[.accepts (.record (.cons 0 (.param 0) .nil)) (.param 0),
      .subtype (.param 0) (.record (.cons 0 (.param 1) .nil))],.param 1⟩

#guard (ProjectionGraph.SignedPaths.prepare labelledCycle).isNone
#guard (ProjectionGraph.SignedPaths.prepare coupledProjection).isNone

#print axioms shallow_returns_principal
#print axioms nested_returns_principal
#print axioms ProjectionGraph.SignedPaths.prepare_equisatisfiable
#print axioms shallow_typed
#print axioms nested_typed


abbrev pairTy : MonoTy := .record (.cons 0 .int (.cons 1 .bool .nil))
abbrev pairRhs : Expr := .app chooseId (.record [(0,.var 0),(1,.lit (.bool true))])
abbrev bothFields : Expr :=
  .record [(0,.field (.var 0) 0),(1,.field (.var 0) 1)]
abbrev forked : Expr := .lam (.letE pairRhs bothFields)

theorem forked_typed : Typing env forked (.arrow .int pairTy) := by
  have valueTyped : LocalTyping [] ctx
      (.record [(0,.var 0),(1,.lit (.bool true))]) pairTy :=
    LocalTyping.record (FieldsTyping.cons captured_int
      (FieldsTyping.cons (LocalTyping.lit (value := .bool true)) FieldsTyping.nil))
  have input := LocalTyping.check valueTyped
    ((GroundCheck.accepts_iff pairTy (PolarView.demandView pairTy)).mp rfl)
  have lhs : LocalTyping [] ctx pairRhs pairTy :=
    LocalTyping.app (case_identity_typed pairTy) input
  let localCtx := .mono pairTy :: ctx
  have full : LocalTyping [] localCtx (.var 0) pairTy :=
    LocalTyping.var rfl BindingTyping.mono
  have first : Subtype pairTy (recordInt 0) :=
    RecordOrder.singletonProjection _ 0 .int rfl
  have second : Subtype pairTy (.record (.cons 1 .bool .nil)) :=
    RecordOrder.singletonProjection _ 1 .bool rfl
  have left := LocalTyping.field (LocalTyping.subsume full first)
  have right := LocalTyping.field (LocalTyping.subsume full second)
  exact LocalTyping.lam (LocalTyping.letMono lhs (LocalTyping.record
    (FieldsTyping.cons left (FieldsTyping.cons right FieldsTyping.nil))))

theorem forked_returns_principal :
    ∃ s, Impl.infer env forked = .ok s ∧
      ∀ t, Typing env forked t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted forked = true := by cbv
  cases ret : Impl.infer env forked with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [accepted,ret] at ok

#guard (SharedSourceChecksC711.raw env forked).any (fun p => GraphNormalize.decision p == some true)
#print axioms forked_returns_principal
#print axioms forked_typed


abbrev intToBool : Signature := ⟨0,.arrow .int .bool⟩
abbrev callEnv : Env := ⟨[idSig,intToBool],[]⟩
abbrev callScope : List Binding := [.parameter .int,.signature idSig,.signature intToBool]

abbrev useHead (argument : Expr) : Expr :=
  .lam (.app (.var 2) (.field (.app chooseId (.record [(0,argument)])) 0))

theorem headed_projection_typed :
    Typing callEnv (useHead (.var 0)) (.arrow .int .bool) := by
  have x : LocalTyping [] callScope (.var 0) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have extended : LocalTyping [] callScope (.record [(0,.var 0)]) (recordInt 0) :=
    LocalTyping.record (FieldsTyping.cons x FieldsTyping.nil)
  have arg := LocalTyping.check extended
    ((GroundCheck.accepts_iff (recordInt 0) (PolarView.demandView (recordInt 0))).mp rfl)
  have picked := LocalTyping.app (case_identity_typed_in callScope rfl (recordInt 0)) arg
  have visible : LocalTyping [] callScope (.field (.app chooseId (.record [(0,.var 0)])) 0)
      (.int : MonoTy) := LocalTyping.field picked
  have readF : LocalTyping [] callScope (.var 2) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam
    (LocalTyping.app readF (LocalTyping.check visible ((GroundCheck.accepts_iff _ _).mp rfl)))

def headedAccepted : Bool :=
  match Impl.infer callEnv (useHead (.var 0)) with | .ok _ => true | .error _ => false

theorem headed_projection_returns_principal :
    ∃ s, Impl.infer callEnv (useHead (.var 0)) = .ok s ∧
      ∀ t, Typing callEnv (useHead (.var 0)) t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : headedAccepted = true := by cbv
  cases ret : Impl.infer callEnv (useHead (.var 0)) with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [headedAccepted,ret] at ok

theorem bool_payload_has_no_type :
    ¬ ∃ t, Typing callEnv (useHead (.lit (.bool true))) t := by
  apply MixedMono.inspectLexical_impossible
  cbv

theorem bool_payload_is_rejected :
    Impl.infer callEnv (useHead (.lit (.bool true))) = .error .untypable := by
  cases ret : Impl.infer callEnv (useHead (.lit (.bool true))) with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨has,typed⟩ := Impl.implemented_returns_are_sound callEnv _ s ret
    obtain ⟨t,inst⟩ := has
    exact False.elim (bool_payload_has_no_type ⟨t,typed t inst⟩)

#guard (SharedSourceChecksC711.raw callEnv (useHead (.var 0))).any
  (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw callEnv (useHead (.lit (.bool true)))).any
  (fun s => GraphNormalize.decision s == some false)

#print axioms headed_projection_typed
#print axioms headed_projection_returns_principal
#print axioms bool_payload_has_no_type
#print axioms bool_payload_is_rejected

end Yulang.Goal.IdentityProjection
open Yulang.Goal
open IdentityProjection (idSig chooseId case_identity_typed_in)
namespace Yulang.Goal.SignedClash

abbrev intFn : Signature := ⟨0,.arrow .int .unit⟩
abbrev boolFn : Signature := ⟨0,.arrow .bool .unit⟩
abbrev env : Env := ⟨[idSig,intFn,boolFn],[]⟩
abbrev scope : List Binding := [.parameter .never,.signature idSig,.signature intFn,.signature boolFn]
abbrev fieldNever : MonoTy := .record (.cons 0 .never .nil)
abbrev returnTy : MonoTy := .record (.cons 0 .unit (.cons 1 .unit .nil))
abbrev value (x : Expr) : Expr := .record [(0,x)]
abbrev rhs (x : Expr) : Expr := .app chooseId (value x)
abbrev body : Expr := .record [(0,.app (.var 3) (.field (.var 0) 0)),
    (1,.app (.var 4) (.field (.var 0) 0))]
abbrev term (x : Expr) : Expr := .lam (.letE (rhs x) body)

theorem clash_typed : Typing env (term (.var 0)) (.arrow .never returnTy) := by
  have bottom : LocalTyping [] scope (.var 0) (.never : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.never : MonoTy)))
  have recordTyped : LocalTyping [] scope (value (.var 0)) fieldNever :=
    LocalTyping.record (FieldsTyping.cons bottom FieldsTyping.nil)
  have input := LocalTyping.check recordTyped
    ((GroundCheck.accepts_iff fieldNever (PolarView.demandView fieldNever)).mp rfl)
  have computed : LocalTyping [] scope (rhs (.var 0)) fieldNever :=
    LocalTyping.app (case_identity_typed_in scope rfl fieldNever) input
  let localCtx := .mono fieldNever :: scope
  have picked : LocalTyping [] localCtx (.field (.var 0) 0) (.never : MonoTy) :=
    LocalTyping.field (LocalTyping.var rfl BindingTyping.mono)
  have f : LocalTyping [] localCtx (.var 3) (.arrow .int .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have g : LocalTyping [] localCtx (.var 4) (.arrow .bool .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.letMono computed (LocalTyping.record (FieldsTyping.cons
    (LocalTyping.app f (LocalTyping.check picked (Order.never_accepts_all_demands _ _)))
    (FieldsTyping.cons (LocalTyping.app g (LocalTyping.check picked (Order.never_accepts_all_demands _ _)))
      FieldsTyping.nil))))

def accepted (t : Expr) : Bool :=
  match Impl.infer env t with | .ok _ => true | .error _ => false

theorem signed_clash_returns_principal :
    ∃ s, Impl.infer env (term (.var 0)) = .ok s ∧
      ∀ t, Typing env (term (.var 0)) t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted (term (.var 0)) = true := by cbv
  cases ret : Impl.infer env (term (.var 0)) with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [accepted,ret] at ok

theorem signed_clash_closed_int_has_no_type :
    ¬ ∃ t, Typing env (term (.lit (.int 9))) t := by
  apply MixedMono.inspectLexical_impossible
  cbv

theorem signed_clash_closed_int_rejects :
    Impl.infer env (term (.lit (.int 9))) = .error .untypable := by
  cases ret : Impl.infer env (term (.lit (.int 9))) with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨nonempty,all⟩ := Impl.implemented_returns_are_sound env _ s ret
    obtain ⟨t,existsType⟩ := nonempty
    exact False.elim (signed_clash_closed_int_has_no_type ⟨t,all t existsType⟩)

#guard (SharedSourceChecksC711.raw env (term (.var 0))).any
  (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw env (term (.lit (.int 9)))).any
  (fun s => GraphNormalize.decision s == some false)

#print axioms clash_typed
#print axioms signed_clash_returns_principal
#print axioms signed_clash_closed_int_has_no_type
#print axioms signed_clash_closed_int_rejects

end Yulang.Goal.SignedClash
namespace Yulang.Goal.ArrowEndpoint
abbrev idSig : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
abbrev endResult : AnnotationTy (Fin 0) := .unit
abbrev expected : AnnotationTy (Fin 0) := .arrow .int .bool
abbrev broad : AnnotationTy (Fin 0) := .arrow .any .bool
abbrev outerSig (reversed : Bool) : Signature :=
  ⟨0,.arrow (if reversed then broad else expected) endResult⟩
abbrev argSig (reversed : Bool) : Signature :=
  ⟨0,if reversed then expected else broad⟩
abbrev env (reversed : Bool) : Env :=
  ⟨[outerSig reversed, idSig,argSig reversed],[]⟩
abbrev pick : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
abbrev arg : Expr := .app (.var 2) (.var 3)
abbrev term : Expr := .lam (.app pick arg)
def accepted (variant : Bool) : Bool :=
  match Impl.infer (env variant) term with | .ok _ => true | .error _ => false

abbrev scope : List Binding := .parameter .any :: (env false).locals.map Binding.signature
abbrev requested : MonoTy := .arrow .int .bool
abbrev available : MonoTy := .arrow .any .bool
abbrev goalType : MonoTy := .arrow .any .unit

theorem arrow_endpoint_typed : Typing (env false) term goalType := by
  let a : (p : Polarity) → Fin 1 → Ty Empty p := fun mode _ =>
    match mode with
    | .producer => requested
    | .demand => PolarView.demandView requested
  have instanceAt : Signature.Instance idSig (.arrow (PolarView.demandView requested) requested) :=
    ⟨a,fun _ => PolarView.demandView_guarantees requested,by simp [idSig],rfl⟩
  have id : LocalTyping [] scope (.var 2)
      (.arrow (PolarView.demandView requested) requested : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature instanceAt)
  have g : LocalTyping [] scope (.var 3) available :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have argNow : LocalTyping [] scope arg requested :=
    LocalTyping.app id (LocalTyping.check g ((GroundCheck.accepts_iff _ _).mp rfl))
  have one : LocalTyping [] scope (.var 1)
      (.arrow (PolarView.demandView requested) .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have called : LocalTyping [] scope pick (.arrow (PolarView.demandView requested) .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl one (ArmsTyping.cons (locals := []) rfl one ArmsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app called
    (LocalTyping.check argNow ((GroundCheck.accepts_iff _ _).mp rfl)))

theorem arrow_endpoint_returns_principal :
    ∃ s, Impl.infer (env false) term = .ok s ∧
      ∀ t, Typing (env false) term t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted false = true := by cbv
  cases ret : Impl.infer (env false) term with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error err => simp [accepted,ret] at ok

theorem reverse_arrow_endpoint_untypable :
    ¬ ∃ t, Typing (env true) term t := by
  apply MixedMono.inspectLexical_impossible
  cbv

theorem reverse_arrow_endpoint_rejected :
    Impl.infer (env true) term = .error .untypable := by
  cases ret : Impl.infer (env true) term with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨nonempty,all⟩ := Impl.implemented_returns_are_sound (env true) _ s ret
    obtain ⟨t,atType⟩ := nonempty
    exact False.elim (reverse_arrow_endpoint_untypable ⟨t,all t atType⟩)

#guard (SharedSourceChecksC711.raw (env false) term).any (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw (env true) term).any (fun s => GraphNormalize.decision s == some false)

#print axioms arrow_endpoint_typed
#print axioms arrow_endpoint_returns_principal
#print axioms reverse_arrow_endpoint_untypable
#print axioms reverse_arrow_endpoint_rejected

end Yulang.Goal.ArrowEndpoint
namespace Yulang.Goal.NominalApply

abbrev decl : EnumDecl := ⟨[[.int],[.bool,.nominal 0]]⟩
abbrev nominee : Signature := ⟨0,.nominal 0⟩
abbrev function : Signature := ⟨0,.arrow .bool .unit⟩
abbrev env : Env := ⟨[nominee,function],[decl]⟩
abbrev context := env.locals.map Binding.signature
abbrev make : Expr := .app (.ctor 0 0) (.lit (.int 3))
abbrev calls : List (Pattern × Expr) :=
  [(.ctor 0 0 1,.var 3),(.bind,.lam (.lit .unit))]
abbrev args : List (Pattern × Expr) :=
  [(.ctor 0 0 1,.var 1),(.ctor 0 1 2,.var 2),(.bind,.var 0)]
abbrev source : Expr := .app (.lam (.caseE (.var 0) calls)) (.caseE make args)
abbrev chosenType : MonoTy := .arrow .bool .unit

theorem nominal_application_typed : Typing env source chosenType := by
  have ctor : LocalTyping env.enums context (.ctor 0 0) (.arrow .int (.nominal 0) : MonoTy) :=
    LocalTyping.ctor (decl := decl) (args := [.int]) rfl rfl
  have value : LocalTyping env.enums context make (.nominal 0 : MonoTy) :=
    LocalTyping.app ctor (LocalTyping.check (LocalTyping.lit (value := .int 3))
      ((GroundCheck.accepts_iff _ _).mp rfl))
  have headA : LocalTyping env.enums (.mono .int :: context) (.var 1) (.nominal 0 : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have headB : LocalTyping env.enums (.mono .bool :: .mono (.nominal 0) :: context) (.var 2)
      (.nominal 0 : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have headDefault : LocalTyping env.enums (.mono (.nominal 0) :: context) (.var 0) (.nominal 0 : MonoTy) :=
    LocalTyping.var rfl BindingTyping.mono
  have incoming : LocalTyping env.enums context (.caseE make args) (.nominal 0 : MonoTy) := by
    apply ClosedCase.localTypingOfArms env context make 0 args _ rfl value
    exact ArmsTyping.cons (locals := [.int]) ⟨rfl,decl,[.int],rfl,rfl,rfl,rfl⟩ headA
      (ArmsTyping.cons (locals := [.bool,.nominal 0])
        ⟨rfl,decl,[.bool,.nominal 0],rfl,rfl,rfl,rfl⟩ headB
        (ArmsTyping.cons (locals := [.nominal 0]) rfl headDefault ArmsTyping.nil))
  let bodyCtx := .parameter (.nominal 0) :: context
  have observed : LocalTyping env.enums bodyCtx (.var 0) (.nominal 0 : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.nominal 0 : MonoTy)))
  have selected : LocalTyping env.enums (.mono .int :: bodyCtx) (.var 3) chosenType :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have defaultFn : LocalTyping env.enums (.mono (.nominal 0) :: bodyCtx)
      (.lam (.lit .unit)) chosenType := LocalTyping.lam (LocalTyping.lit (value := .unit))
  have body : LocalTyping env.enums bodyCtx (.caseE (.var 0) calls) chosenType := by
    apply ClosedCase.localTypingOfArms env bodyCtx (.var 0) 0 calls _ rfl observed
    exact ArmsTyping.cons (locals := [.int]) ⟨rfl,decl,[.int],rfl,rfl,rfl,rfl⟩ selected
      (ArmsTyping.cons (locals := [.nominal 0]) rfl defaultFn ArmsTyping.nil)
  exact LocalTyping.app (LocalTyping.lam body)
    (LocalTyping.check incoming ((GroundCheck.accepts_iff _ _).mp rfl))

def accepted : Bool := match Impl.infer env source with | .ok _ => true | .error _ => false

theorem nominal_application_returns_principal :
    ∃ s, Impl.infer env source = .ok s ∧
      ∀ t, Typing env source t → ∃ u, s.Instance u ∧ Subtype u t := by
  have yes : accepted = true := by cbv
  cases returned : Impl.infer env source with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ returned⟩
  | error why => simp [accepted,returned] at yes

#guard (SharedSourceChecksC711.raw env source).any (fun s => GraphNormalize.decision s == some true)
#print axioms nominal_application_returns_principal
#print axioms nominal_application_typed

end Yulang.Goal.NominalApply
namespace Yulang.Goal.CalledResult

abbrev nominalArrow : MonoTy := .arrow (.nominal 0) (.nominal 0)
abbrev factory : Signature := ⟨0,.arrow .unit (.arrow (.nominal 0) (.nominal 0))⟩
abbrev enums : List EnumDecl := [⟨[[.int]]⟩]
abbrev env : Env := ⟨[factory],enums⟩
abbrev ctx : List Binding := [.parameter .any,.signature factory]
abbrev build : Expr := .app (.ctor 0 0) (.lit (.int 3))
abbrev pick : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
abbrev term (last : Expr) : Expr := .lam (.app (.app pick (.lit .unit)) last)

theorem called_result_typed : Typing env (term build) (.arrow .any (.nominal 0)) := by
  have read : LocalTyping enums ctx (.var 1) (.arrow .unit nominalArrow : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have branch : LocalTyping enums ctx pick (.arrow .unit nominalArrow : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl read (ArmsTyping.cons (locals := []) rfl read ArmsTyping.nil))
  have first : LocalTyping enums ctx (.app pick (.lit .unit)) nominalArrow :=
    LocalTyping.app branch (LocalTyping.check (LocalTyping.lit (value := .unit))
      ((GroundCheck.accepts_iff _ _).mp rfl))
  have creator : LocalTyping enums ctx (.ctor 0 0) (.arrow .int (.nominal 0) : MonoTy) :=
    LocalTyping.ctor (decl := ⟨[[.int]]⟩) (args := [.int]) rfl rfl
  have last : LocalTyping enums ctx build (.nominal 0 : MonoTy) :=
    LocalTyping.app creator (LocalTyping.check (LocalTyping.lit (value := .int 3))
      ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.lam (LocalTyping.app first
    (LocalTyping.check last ((GroundCheck.accepts_iff _ _).mp rfl)))

def accepted (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

theorem called_result_returns_principal :
    ∃ s, Impl.infer env (term build) = .ok s ∧
      ∀ t, Typing env (term build) t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : accepted (term build) = true := by cbv
  cases ret : Impl.infer env (term build) with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ ret⟩
  | error why => simp [accepted,ret] at ok

theorem bad_argument_to_result_untypable :
    ¬ ∃ t, Typing env (term (.lit (.bool true))) t := by
  apply MixedMono.inspectLexical_impossible
  cbv

#guard (SharedSourceChecksC711.raw env (term build)).any (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw env (term (.lit (.bool true)))).any (fun s => GraphNormalize.decision s == some false)

theorem bad_argument_to_result_rejected :
    Impl.infer env (term (.lit (.bool true))) = .error .untypable := by
  cases ret : Impl.infer env (term (.lit (.bool true))) with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨nonempty,all⟩ := Impl.implemented_returns_are_sound env _ s ret
    obtain ⟨t,seen⟩ := nonempty
    exact False.elim (bad_argument_to_result_untypable ⟨t,all t seen⟩)

-- Different (not just repeated) output seeds must both constrain the
-- unchanged scheme. An argument must satisfy both incoming callables.
def differentSeeds (domain : Demand) : Scheme :=
  ⟨3,[.subtype (.arrow (.nominal 0) (.nominal 0)) (.param 0),
      .subtype (.arrow (MonomorphicCtor.liftClosed domain) .int) (.param 0),
      .subtype (.param 0) (.arrow (.param 1) (.param 2)),
      .accepts (.nominal 0) (.param 1)],.param 2⟩

#guard GraphNormalize.decision (differentSeeds (.nominal 0)) == some true
#guard GraphNormalize.decision (differentSeeds .bool) == some false

#print axioms called_result_typed
#print axioms called_result_returns_principal
#print axioms bad_argument_to_result_untypable
#print axioms bad_argument_to_result_rejected

end Yulang.Goal.CalledResult
namespace Yulang.Goal.ClosedRecordBoundary
abbrev idSig : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
abbrev pairArg : AnnotationTy (Fin 0) := .record [(0,.int),(1,.arrow .bool .int)]
abbrev pairF : Signature := ⟨0,.arrow pairArg .unit⟩
abbrev env : Env := ⟨[pairF,idSig],[]⟩
abbrev pick : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
abbrev r : Expr := .record [(0,.lit (.int 1)),(1,.lam (.lit (.int 7)))]
abbrev term : Expr := .lam (.app pick (.app (.var 2) r))
def accepted (e:Expr) : Bool := match Impl.infer env e with | .ok _ => true | .error _ => false

theorem record_endpoint_typed : Typing env term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any::env.locals.map Binding.signature
  let row : MonoTy := .record (.cons 0 .int (.cons 1 (.arrow .bool .int) .nil))
  let picked : MonoTy := .arrow (PolarView.demandView row) .unit
  let a : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .producer => row | .demand => PolarView.demandView row
  have idInst : Signature.Instance idSig (.arrow (PolarView.demandView row) row) :=
    ⟨a,fun _ => PolarView.demandView_guarantees row,by simp [idSig],rfl⟩
  have f : LocalTyping [] ctx (.var 1) picked :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have many : LocalTyping [] ctx pick picked :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have identity : LocalTyping [] ctx (.var 2) (.arrow (PolarView.demandView row) row : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature idInst)
  have inner : LocalTyping [] ctx r row :=
    LocalTyping.record (FieldsTyping.cons (LocalTyping.lit (value := .int 1))
      (FieldsTyping.cons (LocalTyping.lam (LocalTyping.lit (value := .int 7))) FieldsTyping.nil))
  have used := LocalTyping.app identity (LocalTyping.check inner
    ((GroundCheck.accepts_iff row (PolarView.demandView row)).mp rfl))
  exact LocalTyping.lam (LocalTyping.app many (LocalTyping.check used
    ((GroundCheck.accepts_iff row (PolarView.demandView row)).mp rfl)))


/-- The executable entry returns a principal scheme through the same source
whose independent proof above uses a record with a function field. -/
theorem record_endpoint_returns_principal :
    ∃ s, Impl.infer env term = .ok s ∧
      ∀ t, Typing env term t → ∃ u, s.Instance u ∧ Subtype u t := by
  have yes : accepted term = true := by cbv
  cases result : Impl.infer env term with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ result⟩
  | error why => simp [accepted,result] at yes

theorem record_endpoint_decided_on_actual_packet :
    (SharedSourceChecksC711.raw env term).map GraphNormalize.decision = some (some true) := by cbv

private abbrev bad : Expr := .lam (.app pick (.app (.var 2) (.record [(0,.lit (.int 1)),
  (1,.lam (.lit (.bool true)))])))

/-- A wrong result type in a visible function field is a negative in the
actual packet, not just a failed witness proposal. -/
theorem record_endpoint_wrong_field_not_typable : ¬ ∃ t, Typing env bad t := by
  apply MixedMono.inspectLexical_impossible
  cbv

theorem record_endpoint_wrong_field_rejected : Impl.infer env bad = .error .untypable := by
  cases result : Impl.infer env bad with
  | error why => cases why; rfl
  | ok s =>
    obtain ⟨nonempty,typed⟩ := Impl.implemented_returns_are_sound env bad s result
    obtain ⟨t,instanceAt⟩ := nonempty
    exact False.elim (record_endpoint_wrong_field_not_typable ⟨t,typed t instanceAt⟩)

/-- A ground negative can still cross a signed alias. Retain the actual
written terminal, so a collapsed empty record is not the type Any. -/
private def signed (source : Ty (Fin 2) .producer) (demand : Ty (Fin 2) .demand) : Scheme :=
  ⟨2,[.accepts (.param 0) demand,.subtype (.param 1) (.param 0),.accepts source (.param 1)],.unit⟩

private abbrev nilRow : Ty (Fin 2) .demand := .record .nil
private abbrev duplicate : Ty (Fin 2) .demand :=
  .record (.cons 4 (.record .nil) (.cons 4 .bool (.cons 6 .any .nil)))
private abbrev additive : Ty (Fin 2) .demand :=
  .record (.cons 4 (.inter .int .bool) .nil)

#guard GraphNormalize.decision (signed (.record .nil) nilRow) == some true
#guard GraphNormalize.decision (signed .unit nilRow) == some false
#guard GraphNormalize.decision
  (signed (.record (.cons 4 (.record .nil) (.cons 6 .unit .nil))) duplicate) == some true
#guard GraphNormalize.decision
  (signed (.record (.cons 4 .bool (.cons 4 (.record .nil) (.cons 6 .unit .nil)))) duplicate) == some false
#guard GraphNormalize.decision (signed (.record (.cons 4 .never .nil)) additive) == some true
#guard GraphNormalize.decision (signed (.record (.cons 4 .int .nil)) additive) == some false

#print axioms record_endpoint_typed
#print axioms record_endpoint_returns_principal
#print axioms record_endpoint_decided_on_actual_packet
#print axioms record_endpoint_wrong_field_not_typable
#print axioms record_endpoint_wrong_field_rejected

end Yulang.Goal.ClosedRecordBoundary

namespace Yulang.Goal.ClosedRecordBranches

private abbrev strongArg (disjoint : Bool) : AnnotationTy (Fin 0) :=
  .record [(0,.int),(1,.arrow (if disjoint then .unit else .any) .int)]
private abbrev weakArg : AnnotationTy (Fin 0) :=
  .record [(1,.arrow .bool .int)]
private abbrev stronger (disjoint : Bool) : Signature := ⟨0,.arrow (strongArg disjoint) .unit⟩
private abbrev weaker : Signature := ⟨0,.arrow weakArg .unit⟩
private abbrev env (disjoint : Bool) : Env := ⟨[weaker,stronger disjoint,ClosedRecordBoundary.idSig],[]⟩
private abbrev strong : MonoTy := .record (.cons 0 .int (.cons 1 (.arrow .any .int) .nil))
private abbrev weak : Demand := .record (.cons 1 (.arrow .bool .int) .nil)
private abbrev chosen : MonoTy := .arrow (PolarView.demandView strong) .unit
private abbrev recordValue : Expr :=
  .record [(0,.lit (.int 1)),(1,.lam (.lit (.int 7)))]
private abbrev pick (reverse : Bool) : Expr :=
  if reverse then .caseE (.lit .unit) [(.wildcard,.var 2),(.wildcard,.var 1)]
  else .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 2)]
private abbrev term (reverse : Bool) : Expr :=
  .lam (.app (pick reverse) (.app (.var 3) recordValue))

/-- The branches may demand different fields and different strengths at
the same field. Swapping the branches must not affect typability. -/
theorem different_closed_records_type (disjoint reverse : Bool) :
    Typing (env disjoint) (term reverse) (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env disjoint).locals.map Binding.signature
  have weakBranch : LocalTyping [] ctx (.var 1) (.arrow weak .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have strongBranch : LocalTyping [] ctx (.var 2) chosen := by
    cases disjoint
    · exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
    · let wanted : Demand := .record (.cons 0 .int (.cons 1 (.arrow .unit .int) .nil))
      have raw : LocalTyping [] ctx (.var 2) (.arrow wanted .unit : MonoTy) :=
        LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
      exact LocalTyping.subsume raw (FunctionOrder.arrow_domain .unit
        (fun k q seen => PolarView.demandView_guarantees strong CastTable.empty k q
          ((GroundCheck.accepts_iff strong wanted).mp rfl k q seen)))
  have weakBranch' : LocalTyping [] ctx (.var 1) chosen :=
    LocalTyping.subsume weakBranch (FunctionOrder.arrow_domain .unit
      (fun k q seen => PolarView.demandView_guarantees strong CastTable.empty k q
        ((GroundCheck.accepts_iff strong weak).mp rfl k q seen)))
  have selected : LocalTyping [] ctx (pick reverse) chosen := by
    cases reverse
    · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
        (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
        (ArmsTyping.cons (locals := []) rfl weakBranch'
          (ArmsTyping.cons (locals := []) rfl strongBranch ArmsTyping.nil))
    · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
        (.inl ⟨(.wildcard,.var 2),List.mem_cons_self,rfl⟩)
        (ArmsTyping.cons (locals := []) rfl strongBranch
          (ArmsTyping.cons (locals := []) rfl weakBranch' ArmsTyping.nil))
  let substId : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .producer => strong | .demand => PolarView.demandView strong
  have useId : Signature.Instance ClosedRecordBoundary.idSig (.arrow (PolarView.demandView strong) strong) :=
    ⟨substId,fun _ => PolarView.demandView_guarantees strong,by simp [ClosedRecordBoundary.idSig],rfl⟩
  have ident : LocalTyping [] ctx (.var 3) (.arrow (PolarView.demandView strong) strong : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature useId)
  have recTyped : LocalTyping [] ctx recordValue strong :=
    LocalTyping.record (FieldsTyping.cons (LocalTyping.lit (value := .int 1))
      (FieldsTyping.cons (LocalTyping.lam (LocalTyping.lit (value := .int 7))) FieldsTyping.nil))
  have fits := (GroundCheck.accepts_iff strong (PolarView.demandView strong)).mp rfl
  exact LocalTyping.lam (LocalTyping.app selected
    (LocalTyping.check (LocalTyping.app ident (LocalTyping.check recTyped fits)) fits))

private def decision (disjoint reverse : Bool) : Bool :=
  (SharedSourceChecksC711.raw (env disjoint) (term reverse)).any (fun s => GraphNormalize.decision s == some true)

theorem different_closed_records_decided (disjoint reverse : Bool) :
    decision disjoint reverse = true := by cases disjoint <;> cases reverse <;> cbv

theorem different_closed_records_return_principal (disjoint reverse : Bool) :
    ∃ s, Impl.infer (env disjoint) (term reverse) = .ok s ∧
      ∀ t, Typing (env disjoint) (term reverse) t → ∃ u, s.Instance u ∧ Subtype u t := by
  have returned : (match Impl.infer (env disjoint) (term reverse) with
      | .ok _ => true | .error _ => false) = true := by
    cases disjoint <;> cases reverse <;> cbv
  cases actual : Impl.infer (env disjoint) (term reverse) with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ actual⟩
  | error _ => rw [actual] at returned; contradiction

#print axioms different_closed_records_type
#print axioms different_closed_records_decided
#print axioms different_closed_records_return_principal

end Yulang.Goal.ClosedRecordBranches

namespace Yulang.Goal.ClosedCallbackOutputs

private abbrev fieldArg (a b : AnnotationTy (Fin 0)) : AnnotationTy (Fin 0) :=
  .record [(1,.arrow a b)]
private abbrev env (last : AnnotationTy (Fin 0)) : Env :=
  ⟨[⟨0,.arrow (fieldArg .bool .int) .unit⟩,
    ⟨0,.arrow (fieldArg .unit .bool) .unit⟩,
    ClosedRecordBoundary.idSig,⟨0,.arrow .any last⟩],[]⟩
private abbrev pick : Expr :=
  .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 2)]
private abbrev argument : Expr := .app (.var 3) (.record [(1,.var 4)])
private abbrev term : Expr := .lam (.app pick argument)
private abbrev common : MonoTy := .record (.cons 1 (.arrow .any .never) .nil)

/-- Neither branch's original callback suffices as the shared callback.
The source carries a callable, not an uninhabited record. Only its
result is bottom. This derivation does not use the solver. -/
theorem differing_callback_results_typed : Typing (env .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env .never).locals.map Binding.signature
  let first : Demand := .record (.cons 1 (.arrow .bool .int) .nil)
  let second : Demand := .record (.cons 1 (.arrow .unit .bool) .nil)
  let out : MonoTy := .arrow (PolarView.demandView common) .unit
  have branch {n : Nat} {need : Demand}
      (read : LocalTyping [] ctx (.var n) (.arrow need .unit : MonoTy))
      (fits : Accepts CastTable.empty common need) :
      LocalTyping [] ctx (.var n) out :=
    LocalTyping.subsume read (FunctionOrder.arrow_domain .unit
      (fun k q seen => PolarView.demandView_guarantees common CastTable.empty k q (fits k q seen)))
  have F : LocalTyping [] ctx (.var 1) (.arrow first .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have G : LocalTyping [] ctx (.var 2) (.arrow second .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have choose : LocalTyping [] ctx pick out :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (branch F ((GroundCheck.accepts_iff _ _).mp rfl))
        (ArmsTyping.cons (locals := []) rfl (branch G ((GroundCheck.accepts_iff _ _).mp rfl)) ArmsTyping.nil))
  let a : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .producer => common | .demand => PolarView.demandView common
  have idAt : Signature.Instance ClosedRecordBoundary.idSig (.arrow (PolarView.demandView common) common) :=
    ⟨a,fun _ => PolarView.demandView_guarantees common,by simp [ClosedRecordBoundary.idSig],rfl⟩
  have ident : LocalTyping [] ctx (.var 3)
      (.arrow (PolarView.demandView common) common : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature idAt)
  have callback : LocalTyping [] ctx (.var 4) (.arrow .any .never : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have field : LocalTyping [] ctx (.record [(1,.var 4)]) common :=
    LocalTyping.record (FieldsTyping.cons callback FieldsTyping.nil)
  have ok := (GroundCheck.accepts_iff common (PolarView.demandView common)).mp rfl
  exact LocalTyping.lam (LocalTyping.app choose
    (LocalTyping.check (LocalTyping.app ident (LocalTyping.check field ok)) ok))

theorem differing_callback_results_return_principal :
    ∃ s, Impl.infer (env .never) term = .ok s ∧
      ∀ t, Typing (env .never) term t → ∃ u, s.Instance u ∧ Subtype u t := by
  have yes : (Impl.infer (env .never) term).isOk = true := by cbv
  cases got : Impl.infer (env .never) term with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ got⟩
  | error _ => rw [got] at yes; contradiction

theorem differing_callback_control_not_typable : ¬ ∃ t, Typing (env .int) term t := by
  apply MixedMono.inspectLexical_impossible
  cbv

#guard (SharedSourceChecksC711.raw (env .never) term).any
  (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw (env .int) term).any
  (fun s => GraphNormalize.decision s == some false)
#guard !(Impl.infer (env .int) term).isOk

#print axioms differing_callback_results_typed
#print axioms differing_callback_results_return_principal
#print axioms differing_callback_control_not_typable

end Yulang.Goal.ClosedCallbackOutputs

namespace Yulang.Goal.CallbackRecordCycle

private abbrev contract : Signature :=
  ⟨1,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0))]) .unit⟩
private abbrev seed (allows : Bool) : Signature :=
  ⟨0,.record [(9,if allows then .never else .int)]⟩
private abbrev env (allows : Bool) : Env := ⟨[contract,seed allows],[]⟩
private abbrev callback : Expr := .lam (.field (.var 0) 9)
private abbrev argument : Expr := .record [(0,.var 2),(1,callback)]
private abbrev chooser : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev body (branch : Bool) : Expr := .app (if branch then chooser else .var 1) argument
private abbrev term (branch : Bool) : Expr := .lam (body branch)
private abbrev seedType : MonoTy := .record (.cons 9 .never .nil)

/-- To type the callback at α→α, projecting its field must return below
α. The real seed with a bottom field does that without a recursive
type: instantiate α by that finite record. -/
theorem callback_record_cycle_typed (branch : Bool) :
    Typing (env true) (term branch) (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env true).locals.map Binding.signature
  let produced := seedType
  let needed := PolarView.demandView produced
  let row : MonoTy := .record (.cons 0 produced (.cons 1 (.arrow needed produced) .nil))
  let request : Demand := .record (.cons 0 needed (.cons 1 (.arrow produced needed) .nil))
  let a : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .producer => produced | .demand => needed
  have use : Signature.Instance contract (.arrow request .unit) :=
    ⟨a,fun _ => PolarView.demandView_guarantees produced,by simp [contract],rfl⟩
  have f : LocalTyping [] ctx (.var 1) (.arrow request .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have chosen : LocalTyping [] ctx (if branch then chooser else .var 1) (.arrow request .unit : MonoTy) := by
    cases branch
    · exact f
    · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
        (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
        (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have low : LocalTyping [] ctx (.var 2) produced :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have x : LocalTyping [] (.parameter needed::ctx) (.var 0) produced :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees produced))
  have read : LocalTyping [] (.parameter needed::ctx) (.field (.var 0) 9) (Ty.never : MonoTy) :=
    LocalTyping.field x
  have chooseField : LocalTyping [] ctx callback (.arrow needed produced : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume read (Order.never_is_bottom produced))
  have pack : LocalTyping [] ctx argument row :=
    LocalTyping.record (FieldsTyping.cons low (FieldsTyping.cons chooseField FieldsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app chosen
    (LocalTyping.check pack ((GroundCheck.accepts_iff row request).mp rfl)))

theorem callback_record_cycle_returns_principal :
    ∃ s, Impl.infer (env true) (term true) = .ok s ∧
      ∀ t, Typing (env true) (term true) t → ∃ u, s.Instance u ∧ Subtype u t := by
  have ok : (Impl.infer (env true) (term true)).isOk = true := by cbv
  cases read : Impl.infer (env true) (term true) with
  | ok s => exact ⟨s,rfl,ApplyPrincipal.returned_is_principal _ _ _ read⟩
  | error _ => rw [read] at ok; contradiction

theorem callback_record_cycle_int_not_typable : ¬ ∃ t, Typing (env false) (term true) t := by
  apply MixedMono.inspectLexical_impossible
  cbv

#guard (SharedSourceChecksC711.raw (env true) (term true)).any
  (fun s => GraphNormalize.decision s == some true)
#guard (SharedSourceChecksC711.raw (env false) (term true)).any
  (fun s => GraphNormalize.decision s == some false)

#print axioms callback_record_cycle_typed
#print axioms callback_record_cycle_returns_principal
#print axioms callback_record_cycle_int_not_typable

end Yulang.Goal.CallbackRecordCycle

namespace Yulang.Goal.CallbackRecordTerminal

private abbrev contract : Signature :=
  ⟨1,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) .int)]) .unit⟩
private abbrev input (inner outer : AnnotationTy (Fin 0)) : Signature :=
  ⟨0,.record [(9,inner),(10,outer)]⟩
private abbrev env (inner outer : AnnotationTy (Fin 0)) : Env := ⟨[contract,input inner outer],[]⟩
private abbrev callBody (branch : Bool) : Expr :=
  .app (if branch then .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)] else .var 1)
    (.record [(0,.var 2),(1,.lam (.field (.var 0) 9)),(2,.lam (.field (.var 0) 10))])
private abbrev call (branch : Bool) : Expr := .lam (callBody branch)
private abbrev node (terminal : AnnotationTy (Fin 0)) : AnnotationTy (Fin 0) :=
  .record [(9,.never),(10,terminal)]

/-- The returned scheme is sound and principal for the actual computed
program, not just for an independently supplied constraint packet. -/
theorem closed_leaf_cycle_returns_principal (branch : Bool) :
    ∃ s, Impl.infer (env .never .int) (call branch) = .ok s ∧
      (∃ u, s.Instance u) ∧
      (∀ u, s.Instance u → Typing (env .never .int) (call branch) u) ∧
      ∀ t, Typing (env .never .int) (call branch) t → ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer (env .never .int) (callBody branch)
    (by cases branch <;> cbv)
  obtain ⟨inhabited,all⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,inhabited,all,ApplyPrincipal.returned_is_principal _ _ _ got⟩

/-- The outer data field has the right head. Only after following next
and the signed alias back around the cycle does the Bool cause failure. -/
theorem nested_bad_leaf_has_no_type (branch : Bool) :
    ¬ ∃ t, Typing (env (node .bool) .int) (call branch) t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · apply (MixedMono.plainCheck_exact _ _ _).mp
    cases branch <;> cbv
  · cases branch <;> cbv

#guard (SharedSourceChecksC711.raw (env .never .int) (call true)).bind GraphNormalize.decision == some true
#guard (SharedSourceChecksC711.raw (env (node .int) .int) (call true)).bind GraphNormalize.decision == some true
#guard (SharedSourceChecksC711.raw (env .never .bool) (call true)).bind GraphNormalize.decision == some false
#guard (SharedSourceChecksC711.raw (env (node .bool) .int) (call true)).bind GraphNormalize.decision == some false
#guard !(Impl.infer (env (node .bool) .int) (call true)).isOk
#guard (Impl.infer (env (node .int) .int) (call true)).isOk

#print axioms closed_leaf_cycle_returns_principal
#print axioms nested_bad_leaf_has_no_type


private abbrev pairedContract : Signature :=
  ⟨1,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0)),
    (2,.arrow (.param 0) (.arrow .bool .int)), (3,.arrow (.param 0) (.arrow .unit .bool))]) .unit⟩

private abbrev pairedEnv (result : AnnotationTy (Fin 0)) : Env :=
  ⟨[pairedContract,input .never (.arrow .any result)],[]⟩

private abbrev pairedBody : Expr :=
  .app (.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)])
    (.record [(0,.var 2),(1,.lam (.field (.var 0) 9)),
      (2,.lam (.field (.var 0) 10)),(3,.lam (.field (.var 0) 10))])
private abbrev pairedCall : Expr := .lam pairedBody

set_option maxHeartbeats 1000000 in
/-- The same field must serve both higher-order terminals reachable in
the cycle. The solution has a bottom result, not a bottom function. -/
theorem arrow_leaf_cycle_returns_principal :
    ∃ s, Impl.infer (pairedEnv .never) pairedCall = .ok s ∧
      ∀ t, Typing (pairedEnv .never) pairedCall t → ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_raw_reaches_infer (pairedEnv .never) pairedBody (by cbv)
  exact ⟨s,got,ApplyPrincipal.returned_is_principal _ _ _ got⟩

theorem arrow_leaf_cycle_bad_result_has_no_type :
    ¬ ∃ t, Typing (pairedEnv .int) pairedCall t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · cbv

#guard (SharedSourceChecksC711.raw (pairedEnv .never) pairedCall).bind GraphNormalize.decision == some true
#guard (SharedSourceChecksC711.raw (pairedEnv .int) pairedCall).bind GraphNormalize.decision == some false
#guard !(Impl.infer (pairedEnv .int) pairedCall).isOk

#print axioms arrow_leaf_cycle_returns_principal
#print axioms arrow_leaf_cycle_bad_result_has_no_type

end Yulang.Goal.CallbackRecordTerminal

namespace Yulang.Goal.OpenArrowCycle
/-- Close the source-level obligation for this exact graph grammar:
recognition covers success of the real inference and principal
coverage by the unchanged scheme that it returns. -/
theorem exact_output_lambda_returns_principal (env : Env) (body : Expr) (type : MonoTy)
    (plain : MixedMono.Plain env [] (.lam body)) (typed : Typing env (.lam body) type)
    (belongs : ∀ residual, (SharedSourceChecksC711.raw env (.lam body)).bind GraphNormalize.working = some residual →
      GraphNormalize.exactOutputGrammar residual = true) :
    ∃ s, Impl.infer env (.lam body) = .ok s ∧ (∃ u, s.Instance u) ∧
      (∀ u, s.Instance u → Typing env (.lam body) u) ∧
      ∀ t, Typing env (.lam body) t → ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨s,returned⟩ := GraphRuntimeC712.complete_output_graph_lambda env body type plain typed belongs
  obtain ⟨has,good⟩ := Impl.implemented_returns_are_sound _ _ _ returned
  exact ⟨s,returned,has,good,ApplyPrincipal.returned_is_principal _ _ _ returned⟩

#print axioms exact_output_lambda_returns_principal

private abbrev contract (recResult : Bool) : Signature :=
  ⟨2,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0)),
    (2,.arrow (.param 0) (.arrow (.param 1) (if recResult then .param 0 else .int))),
    (3,.param 1)]) .unit⟩

private abbrev initial (allows : Bool) : Signature :=
  ⟨0,.record [(9,.never),(10,.arrow (if allows then .any else .int) .never)]⟩

private abbrev env (recResult allows : Bool) : Env := ⟨[contract recResult,initial allows],[]⟩

private abbrev callback : Expr := .lam (.field (.var 0) 9)
private abbrev reader : Expr := .lam (.field (.var 0) 10)
private abbrev argument : Expr := .record [(0,.var 2),(1,callback),(2,reader),(3,.lit (.bool true))]
private abbrev choose : Expr := .caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev callBody (branch : Bool) : Expr := .app (if branch then choose else .var 1) argument
private abbrev term (branch : Bool) : Expr := .lam (callBody branch)

private abbrev seedType : MonoTy :=
  .record (.cons 9 .never (.cons 10 (.arrow .any .never) .nil))

/-- Explicit independent typing of the real positive source, not a
source-inference or successful-search assumption. -/
theorem typed_open_arrow (branch recur : Bool) :
    Typing (env recur true) (term branch) (.arrow .any .unit) := by
  let e := env recur true
  let ctx : List Binding := .parameter .any :: e.locals.map Binding.signature
  let p := seedType
  let d := PolarView.demandView p
  let want : Demand := if recur then d else .int
  let bounds : Demand := .record (.cons 0 d (.cons 1 (.arrow p d)
    (.cons 2 (.arrow p (.arrow .bool want)) (.cons 3 .bool .nil))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow .any .never)) (.cons 3 .bool .nil))))
  let assign : (q : Polarity) → Fin 2 → Ty Empty q := fun q i => match q with
    | .producer => if i.val = 0 then p else .bool
    | .demand => if i.val = 0 then d else .bool
  have coherent : Intro.Compatible assign := by
    intro i c k q read
    by_cases h : i=0
    · have hp : q.holdsAt c k p := by simpa [assign,h] using read
      simpa [assign,h,d] using PolarView.demandView_guarantees p c k q hp
    · cases k <;> cases q <;> simp [assign,h,Probe.holdsAt,Probe.step] at read ⊢ <;> exact read
  have use : Signature.Instance (contract recur) (.arrow bounds .unit) := by
    refine ⟨assign,coherent,?_,?_⟩
    · intro b mem; exact False.elim (List.not_mem_nil mem)
    · cases recur <;> rfl
  have f : LocalTyping [] ctx (.var 1) (.arrow bounds .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have chosen : LocalTyping [] ctx (if branch then choose else .var 1) (.arrow bounds .unit : MonoTy) := by
    cases branch
    · exact f
    · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
        (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
        (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have v : LocalTyping [] ctx (.var 2) p :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have readNext : LocalTyping [] (.parameter d::ctx) (.field (.var 0) 9) (.never : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl))
  have map : LocalTyping [] ctx callback (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume readNext (Order.never_is_bottom _))
  have readData : LocalTyping [] ctx reader (.arrow d (.arrow .any .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have built : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons v (FieldsTyping.cons map
      (FieldsTyping.cons readData (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil))))
  have checked : GroundCheck.accepts actual bounds = true := by cases recur <;> rfl
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check built ((GroundCheck.accepts_iff _ _).mp checked)))

#print axioms typed_open_arrow


private abbrev wrongResultEnv : Env :=
  ⟨[contract true,⟨0,.record [(9,.never),(10,.arrow .any .int)]⟩],[]⟩

#guard (Impl.infer (env true true) (term true)).isOk
#guard (Impl.infer (env false true) (term true)).isOk
#guard (Impl.infer (env false true) (term false)).isOk
#guard (Impl.infer (env true true) (term false)).isOk
#guard !(Impl.infer (env true false) (term true)).isOk
#guard !(Impl.infer wrongResultEnv (term true)).isOk


private abbrev splitArgument := Expr.caseE (.lit .unit)
  [(.wildcard,.lit (.bool true)),(.wildcard,.lit (.int 2))]
private abbrev splitTerm : Expr :=
  .lam (.app choose (.record [(0,.var 2),(1,callback),(2,reader),(3,splitArgument)]))
private abbrev splitEnv (domain result : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract true,⟨0,.record [(9,.never),(10,.arrow domain result)]⟩],[]⟩

#guard (Impl.infer (splitEnv .any .never) splitTerm).isOk
#guard (SharedSourceChecksC711.raw (splitEnv .bool .never) splitTerm).bind GraphNormalize.decision == some false
#guard (SharedSourceChecksC711.raw (splitEnv .int .never) splitTerm).bind GraphNormalize.decision == some false

private abbrev doubleContract : Signature :=
  ⟨3,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0)),
    (2,.arrow (.param 0) (.arrow (.param 1) (.param 0))),(3,.param 1),
    (4,.arrow (.param 0) (.arrow (.param 2) (.param 0))),(5,.param 2)]) .unit⟩
private abbrev doubleTerm : Expr :=
  .lam (.app choose (.record [(0,.var 2),(1,callback),(2,reader),(3,.lit (.bool true)),
    (4,reader),(5,.lit (.int 2))]))
private abbrev doubleEnv (domain result : AnnotationTy (Fin 0)) : Env :=
  ⟨[doubleContract,⟨0,.record [(9,.never),(10,.arrow domain result)]⟩],[]⟩

private def doubleDecision (domain result : AnnotationTy (Fin 0)) : Option Bool := do
  let raw ← SharedSourceChecksC711.raw (doubleEnv domain result) doubleTerm
  let normal ← GraphNormalize.working raw
  FiniteRecordNetwork.checkFixedOutputs (GroundedPort.groundPorts normal.parameters normal)

#guard doubleDecision .any .never == some true
#guard doubleDecision .int .never == some false
#guard doubleDecision .bool .never == some false
#guard doubleDecision .any .int == some false
#guard (Impl.infer (doubleEnv .any .never) doubleTerm).isOk
#guard !(Impl.infer (doubleEnv .any .int) doubleTerm).isOk

/-- Two closed callback types have incomparable inputs and results.
Their common call observations combine the input fields and retain
only the common result field. The source still uses both callbacks. -/
private abbrev callbackLeft : AnnotationTy (Fin 0) :=
  .arrow (.record [(50,.int)]) (.record [(60,.int),(61,.bool)])
private abbrev callbackRight : AnnotationTy (Fin 0) :=
  .arrow (.record [(51,.bool)]) (.record [(60,.int),(62,.unit)])
private abbrev commonCallback : AnnotationTy (Fin 0) :=
  .arrow (.record [(50,.int),(51,.bool)]) (.record [(60,.int)])

private abbrev callbackPairEnv (r : AnnotationTy (Fin 0)) : Env :=
  ⟨[doubleContract,⟨0,.record [(9,.never),(10,.arrow commonCallback r)]⟩,
    ⟨0,callbackLeft⟩,⟨0,callbackRight⟩],[]⟩
private abbrev callbackPairTerm : Expr :=
  .lam (.app choose (.record [(0,.var 2),(1,callback),(2,reader),(3,.var 3),
    (4,reader),(5,.var 4)]))

#guard (Impl.infer (callbackPairEnv .never) callbackPairTerm).isOk
#guard !(Impl.infer (callbackPairEnv .int) callbackPairTerm).isOk

/-- The same inferred parameter is a call argument and its result,
so closing only isolated arguments cannot decide this source. -/
private abbrev ownStateContract : Signature :=
  ⟨1,.arrow (.record [(0,.param 0),(1,.arrow (.param 0) (.param 0)),
    (2,.arrow (.param 0) (.arrow (.param 0) (.param 0)))]) .unit⟩

private abbrev ownStateEnv (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[ownStateContract,⟨0,.record [(9,.never),(10,.arrow d r)]⟩],[]⟩
private abbrev ownStateTerm : Expr :=
  .lam (.app choose (.record [(0,.var 2),(1,callback),(2,reader)]))

#guard (Impl.infer (ownStateEnv (.record []) .never) ownStateTerm).isOk
#guard !(Impl.infer (ownStateEnv (.record []) .int) ownStateTerm).isOk
#guard !(Impl.infer (ownStateEnv (.record [(11,.bool)]) .never) ownStateTerm).isOk

end Yulang.Goal.OpenArrowCycle


namespace Yulang.Goal.MixedArrowCycle
private inductive ArgumentShape where
  | bare | boxed | paired

private abbrev decorate {α : Type} (shape : ArgumentShape) (t : AnnotationTy α) : AnnotationTy α :=
  match shape with
  | .bare => t
  | .boxed => .record [(42,t)]
  | .paired => .record [(42,t),(43,t)]

private abbrev decorateType {p : Polarity} (shape : ArgumentShape) (t : Ty Empty p) : Ty Empty p :=
  match shape with
  | .bare => t
  | .boxed => .record (.cons 42 t .nil)
  | .paired => .record (.cons 42 t (.cons 43 t .nil))

private abbrev contract (wrapped : ArgumentShape) : Signature := ⟨1,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (decorate wrapped (.param 0)) (.param 0))),
  (3,.arrow (.param 0) (.arrow .bool (.param 0)))]) .unit⟩
private abbrev env (wrapped : ArgumentShape) (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract wrapped,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow .bool .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra)]
private abbrev body : Expr := .app choose argument
private abbrev term : Expr := .lam body

private abbrev domain (wrapped : ArgumentShape) : AnnotationTy (Fin 0) :=
  decorate wrapped (.record [])
private abbrev writtenDomain (wrapped : ArgumentShape) : Demand :=
  decorateType wrapped (.record .nil)
private abbrev seedType (wrapped : ArgumentShape) : MonoTy :=
  .record (.cons 9 .never (.cons 10 (.arrow (writtenDomain wrapped) .never)
    (.cons 11 (.arrow .bool .never) .nil)))

theorem mixed_self_state_independently_typed (wrapped : ArgumentShape) :
    Typing (env wrapped (domain wrapped) .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env wrapped (domain wrapped) .never).locals.map Binding.signature
  let p := seedType wrapped
  let d := PolarView.demandView p
  let parameter : MonoTy := decorateType wrapped p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow parameter d)) (.cons 3 (.arrow p (.arrow .bool d)) .nil))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow (writtenDomain wrapped) .never)) (.cons 3 (.arrow d (.arrow .bool .never)) .nil))))
  let assignment : (q : Polarity) → Fin 1 → Ty Empty q := fun q _ => match q with
    | .producer => p | .demand => d
  have use : Signature.Instance (contract wrapped) (.arrow bound .unit) := by
    refine ⟨assignment,fun _ => PolarView.demandView_guarantees p,?_,?_⟩
    · intro z hz; exact False.elim (List.not_mem_nil hz)
    · cases wrapped <;> rfl
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p := by
    cases wrapped with
    | bare => exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
        (.record [(9,.never),(10,.arrow (domain .bare) .never),(11,.arrow .bool .never)])))
    | boxed => exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
        (.record [(9,.never),(10,.arrow (domain .boxed) .never),(11,.arrow .bool .never)])))
    | paired => exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
        (.record [(9,.never),(10,.arrow (domain .paired) .never),(11,.arrow .bool .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow (writtenDomain wrapped) .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow .bool .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp (by cases wrapped <;> rfl))))

private def residualFor (wrapped : ArgumentShape) (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env wrapped d r) term).bind GraphNormalize.working

private def frontier (wrapped : ArgumentShape) : Option (Nat × Nat × Nat × Bool × Bool × Bool) := do
  let residual ← residualFor wrapped (domain wrapped) .never
  let edges ← OpenOutputTrace.readPacket residual
  let fixed := edges.any (fun e => match e with | .call _ arg _ => !arg.isOpen | _ => false)
  let box := edges.any (fun e => match e with | .call _ a _ => (match a.written with | .record _ => a.isOpen | _ => false) | _ => false)
  return (residual.parameters,residual.bounds.length,edges.length,fixed,box,
    GraphNormalize.exactOutputGrammar residual)

#guard frontier .bare == some (11,17,17,true,false,true)
#guard frontier .boxed == some (11,17,17,true,true,true)
#guard frontier .paired == some (11,17,17,true,true,true)
#guard (residualFor .bare (domain .bare) .never).bind FiniteRecordNetwork.checkFixedOutputs == none
#guard (residualFor .boxed (domain .boxed) .never).bind FiniteRecordNetwork.checkFixedOutputs == none
#guard (residualFor .paired (domain .paired) .never).bind FiniteRecordNetwork.checkFixedOutputs == none

set_option maxRecDepth 8192 in
/-- The real inference entry returns an inhabited, sound, principal
scheme for a direct self-state call, a record-wrapped state, and
a record carrying the state in two places. All programs also have a
separately closed call. -/
theorem mixed_state_source_returns_sound_principal (wrapped : ArgumentShape) :
    ∃ s, Impl.infer (env wrapped (domain wrapped) .never) term = .ok s ∧ (∃ u, s.Instance u) ∧
      (∀ u, s.Instance u → Typing (env wrapped (domain wrapped) .never) term u) ∧
      ∀ t, Typing (env wrapped (domain wrapped) .never) term t → ∃ u, s.Instance u ∧ Subtype u t := by
  have shape : (residualFor wrapped (domain wrapped) .never).any GraphNormalize.exactOutputGrammar = true := by
    cases wrapped <;> cbv
  have plain : MixedMono.Plain (env wrapped (domain wrapped) .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cases wrapped <;> cbv)
  refine OpenArrowCycle.exact_output_lambda_returns_principal
    (env wrapped (domain wrapped) .never) body _ plain (mixed_self_state_independently_typed wrapped) ?_
  intro residual seen
  have h : residualFor wrapped (domain wrapped) .never = some residual := seen
  simpa [h,Option.any] using shape

private theorem lifts_trace_residual (e : Env) (source : Expr) (v : Bool)
    (res : ((SharedSourceChecksC711.raw e source).bind GraphNormalize.working).bind
      OpenOutputTrace.decision = some v) :
    (SharedSourceChecksC711.raw e source).bind GraphNormalize.decision = some v := by
  cases h : SharedSourceChecksC711.raw e source with
  | none => simp [h] at res
  | some packet =>
    cases h' : GraphNormalize.working packet with
    | none => simp [h,h'] at res
    | some residual =>
      have verdict : OpenOutputTrace.decision residual = some v := by
        simpa only [h,h',Option.bind_some] using res
      have full : GraphNormalize.residualDecision residual = some v := by
        cases earlier : FiniteRecordNetwork.checkFixedOutputs residual with
        | none => simp only [GraphNormalize.residualDecision,earlier,verdict,Option.orElse_none,Option.orElse_some]
        | some w =>
          have agrees := (FiniteRecordNetwork.check_fixed_outputs_exact _ _ earlier).trans
            (OpenOutputTrace.decision_exact _ _ verdict).symm
          have equal : w = v := by cases w <;> cases v <;> simp_all
          simp only [GraphNormalize.residualDecision,earlier,equal,Option.orElse_some]
      simp only [Option.bind_some,GraphNormalize.decision_from_working packet residual v h' full]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem mixed_state_wrong_result_has_no_type (wrapped : ArgumentShape) :
    ¬ ∃ t, Typing (env wrapped (domain wrapped) .int) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cases wrapped <;> cbv)
  · exact lifts_trace_residual _ _ false (by cases wrapped <;> cbv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem boxed_state_wrong_field_type_has_no_type :
    ¬ ∃ t, Typing (env .boxed (.record [(42,.int)]) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by cbv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem paired_state_wrong_second_field_has_no_type :
    ¬ ∃ t, Typing (env .paired (.record [(42,.record []),(43,.int)]) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by cbv)

#print axioms mixed_self_state_independently_typed
#print axioms mixed_state_source_returns_sound_principal
#print axioms mixed_state_wrong_result_has_no_type
#print axioms boxed_state_wrong_field_type_has_no_type
#print axioms paired_state_wrong_second_field_has_no_type

private def blankStateCall (required : Demand) : Scheme :=
  ⟨3,[.subtype (MonomorphicCtor.liftClosed (.arrow required .never : MonoTy)) (.param 0),
    .accepts (.param 0) (.arrow (.record (.cons 42 (.param 1) .nil)) (.param 2))],.unit⟩

/-- No value reaches slot 1, but passing {box : Never} to an Int
function is still invalid. An empty input test with no anchor would
incorrectly accept this graph. -/
theorem empty_state_does_not_erase_record_head :
    ¬ ∃ t, (blankStateCall .int).Instance t := by
  have verdict : OpenOutputTrace.decision (blankStateCall .int) = some false := by cbv
  exact fun yes => Bool.false_ne_true ((OpenOutputTrace.decision_exact _ _ verdict).mpr yes)

theorem empty_state_can_fill_a_required_record_field :
    ∃ t, (blankStateCall (.record (.cons 42 .int .nil))).Instance t := by
  have verdict : OpenOutputTrace.decision (blankStateCall (.record (.cons 42 .int .nil))) =
      some true := by cbv
  exact (OpenOutputTrace.decision_exact _ _ verdict).mp rfl

#print axioms empty_state_does_not_erase_record_head
#print axioms empty_state_can_fill_a_required_record_field

namespace HigherOrder
private abbrev contract (shared : Bool) : Signature := ⟨2,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (.arrow (.param 1) .unit) (.param 0))),
  (3,.arrow (.param 0) (.arrow (if shared then .param 1 else .bool) (.param 0)))]) .unit⟩
private abbrev env (shared : Bool) (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract shared,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow (if shared then .int else .bool) .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra)]
private abbrev body : Expr := .app choose argument
private abbrev term : Expr := .lam body

private abbrev domain (shared : Bool) : AnnotationTy (Fin 0) :=
  .arrow (if shared then .int else .any) .unit
private abbrev innerDemand (shared : Bool) : Demand :=
  .arrow (if shared then .int else .any) .unit
private abbrev seedType (shared : Bool) : MonoTy := .record (.cons 9 .never (.cons 10 (.arrow (innerDemand shared) .never) (.cons 11 (.arrow (if shared then .int else .bool) .never) .nil)))

theorem higher_order_state_independently_typed (shared : Bool) :
    Typing (env shared (domain shared) .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env shared (domain shared) .never).locals.map Binding.signature
  let p := seedType shared
  let d := PolarView.demandView p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow (.arrow (if shared then .int else .any) .unit) d)) (.cons 3 (.arrow p (.arrow (if shared then .int else .bool) d)) .nil))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow (innerDemand shared) .never)) (.cons 3 (.arrow d (.arrow (if shared then .int else .bool) .never)) .nil))))
  let a (i : Fin 2) : MonoTy := if i.val = 0 then p else if shared then .int else .any
  let assignment : (q : Polarity) → Fin 2 → Ty Empty q := fun q i => match q with
    | .producer => a i | .demand => PolarView.demandView (a i)
  have use : Signature.Instance (contract shared) (.arrow bound .unit) := by
    refine ⟨assignment,fun i => PolarView.demandView_guarantees (a i),?_,?_⟩
    · intro z hz; exact False.elim (List.not_mem_nil hz)
    · cases shared <;> rfl
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p := by
    cases shared with
    | false => exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
        (.record [(9,.never),(10,.arrow (domain false) .never),(11,.arrow .bool .never)])))
    | true => exact LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
        (.record [(9,.never),(10,.arrow (domain true) .never),(11,.arrow .int .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow (innerDemand shared) .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow (if shared then .int else .bool) .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp (by cases shared <;> rfl))))



private def residualFor (shared : Bool) (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env shared d r) term).bind GraphNormalize.working

private def frontier (shared : Bool) : Option (Bool × Bool × Bool) := do
  let residual ← residualFor shared (domain shared) .never
  let es ← OpenOutputTrace.readPacket residual
  let backward := es.any (fun e => match e with | .call _ arg _ => arg.hasOpenArrow | _ => false)
  let openUse := es.any (fun e => match e with | .call _ ⟨.param _⟩ _ => true | _ => false)
  return (backward,openUse,GraphNormalize.exactOutputGrammar residual)

#guard frontier false == some (true,false,true)
#guard frontier true == some (true,true,true)

set_option maxRecDepth 8192 in
/-- In the shared case, the parameter of the function argument is
also passed as an ordinary argument. It is not grounded separately. -/
theorem higher_order_source_returns_sound_principal (shared : Bool) :
    ∃ s, Impl.infer (env shared (domain shared) .never) term = .ok s ∧ (∃ u, s.Instance u) ∧
      (∀ u, s.Instance u → Typing (env shared (domain shared) .never) term u) ∧
      ∀ t, Typing (env shared (domain shared) .never) term t → ∃ u, s.Instance u ∧ Subtype u t := by
  have shape : (residualFor shared (domain shared) .never).any GraphNormalize.exactOutputGrammar = true := by
    cases shared <;> cbv
  have plain : MixedMono.Plain (env shared (domain shared) .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cases shared <;> cbv)
  refine OpenArrowCycle.exact_output_lambda_returns_principal (env shared (domain shared) .never)
    body _ plain (higher_order_state_independently_typed shared) ?_
  intro residual seen
  have h : residualFor shared (domain shared) .never = some residual := seen
  simpa [h,Option.any] using shape

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- A Bool arrives from the negative occurrence, but the same slot
would then also have to serve an Int-only ordinary call. -/
theorem higher_order_incompatible_shared_argument_has_no_type :
    ¬ ∃ t, Typing (env true (.arrow .bool .unit) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem higher_order_bad_fixed_result_has_no_type :
    ¬ ∃ t, Typing (env false (.arrow .any .never) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms higher_order_state_independently_typed
#print axioms higher_order_source_returns_sound_principal
#print axioms higher_order_incompatible_shared_argument_has_no_type
#print axioms higher_order_bad_fixed_result_has_no_type

end HigherOrder

namespace TwoPort
private abbrev contract : Signature := ⟨3,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (.arrow (.param 1) (.param 2)) (.param 0))),
  (3,.arrow (.param 0) (.arrow (.param 1) (.param 0))),(4,.param 2)]) .unit⟩
private abbrev env (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow .int .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra),(4,.lit .unit)]
private abbrev lambdaBody : Expr := .app choose argument
private abbrev term : Expr := .lam lambdaBody

private abbrev domain : AnnotationTy (Fin 0) := .arrow .int .unit
private abbrev innerDemand : Demand := .arrow .int .unit
private abbrev seedType : MonoTy := .record (.cons 9 .never (.cons 10 (.arrow innerDemand .never) (.cons 11 (.arrow .int .never) .nil)))

theorem open_result_higher_order_independently_typed :
    Typing (env domain .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env domain .never).locals.map Binding.signature
  let p := seedType
  let d := PolarView.demandView p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow (.arrow .int .unit) d)) (.cons 3 (.arrow p (.arrow .int d)) (.cons 4 .unit .nil)))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow innerDemand .never)) (.cons 3 (.arrow d (.arrow .int .never)) (.cons 4 .unit .nil)))))
  let a (i : Fin 3) : MonoTy := if i.val = 0 then p else if i.val = 1 then .int else .unit
  let assignment : (q : Polarity) → Fin 3 → Ty Empty q := fun q i => match q with
    | .producer => a i | .demand => PolarView.demandView (a i)
  have use : Signature.Instance contract (.arrow bound .unit) := by
    refine ⟨assignment,fun i => PolarView.demandView_guarantees (a i),?_,rfl⟩
    intro z hz; exact False.elim (List.not_mem_nil hz)
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
      (.record [(9,.never),(10,.arrow domain .never),(11,.arrow .int .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow innerDemand .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow .int .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate (FieldsTyping.cons (LocalTyping.lit (value := .unit)) FieldsTyping.nil)))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp rfl)))



private def residualFor (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env d r) term).bind GraphNormalize.working

#guard (residualFor domain .never).any GraphNormalize.exactOutputGrammar
#guard (residualFor domain .never).bind OpenOutputTrace.decision == some true
#guard (residualFor (.arrow .int .bool) .never).bind OpenOutputTrace.decision == some false
#guard (Impl.infer (env domain .never) term).isOk

set_option maxRecDepth 8192 in
theorem both_open_ports_return_a_sound_principal_scheme :
    ∃ s, Impl.infer (env domain .never) term = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing (env domain .never) term u) ∧
      ∀ t, Typing (env domain .never) term t → ∃ u,s.Instance u ∧ Subtype u t := by
  have shape : (residualFor domain .never).any GraphNormalize.exactOutputGrammar = true := by cbv
  have plain : MixedMono.Plain (env domain .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  have cond : ∀ r, (SharedSourceChecksC711.raw (env domain .never) term).bind GraphNormalize.working = some r →
      GraphNormalize.exactOutputGrammar r = true := by
    intro r seen
    have joined : residualFor domain .never = some r := seen
    simpa [joined,Option.any] using shape
  obtain ⟨s,got⟩ := GraphRuntimeC712.complete_output_graph_lambda (env domain .never)
    lambdaBody _ plain open_result_higher_order_independently_typed cond
  obtain ⟨has,good⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,good,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seeded_unit_cannot_satisfy_the_bool_result_requirement :
    ¬ ∃ t, Typing (env (.arrow .int .bool) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms open_result_higher_order_independently_typed
#print axioms both_open_ports_return_a_sound_principal_scheme
#print axioms seeded_unit_cannot_satisfy_the_bool_result_requirement

private def sameVariable (mustReturn : Demand) : Scheme :=
  ⟨3,[
    .accepts (MonomorphicCtor.liftClosed (.arrow (.arrow .int mustReturn) .never : MonoTy)) (.param 0),
    .accepts (.param 0) (.arrow (.arrow (.param 1) (.param 1)) (.param 2))],
    .param 1⟩

/-- The input pressure comes from the caller, not a preselected
argument type; the accepted packet still exports its original slot. -/
theorem coupled_port_check_is_positive : ∃ t, (sameVariable .int).Instance t := by
  have decided : OpenOutputTrace.decision (sameVariable .int) = some true := by cbv
  exact (OpenOutputTrace.decision_exact _ _ decided).mp rfl

theorem same_slot_cannot_receive_int_and_supply_bool :
    ¬ ∃ t, (sameVariable .bool).Instance t := by
  have decided : OpenOutputTrace.decision (sameVariable .bool) = some false := by cbv
  exact fun h => Bool.false_ne_true ((OpenOutputTrace.decision_exact _ _ decided).mpr h)

#print axioms coupled_port_check_is_positive
#print axioms same_slot_cannot_receive_int_and_supply_bool

end TwoPort

namespace NestedOpenArrow
private abbrev contract : Signature := ⟨3,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (.record [(42,.arrow (.param 1) (.param 2))]) (.param 0))),
  (3,.arrow (.param 0) (.arrow (.param 1) (.param 0))),(4,.param 2)]) .unit⟩
private abbrev env (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow .int .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra),(4,.lit .unit)]
private abbrev lambdaBody : Expr := .app choose argument
private abbrev term : Expr := .lam lambdaBody

private abbrev domain : AnnotationTy (Fin 0) := .record [(42,.arrow .int .unit)]
private abbrev innerDemand : Demand := .record (.cons 42 (.arrow .int .unit) .nil)
private abbrev seedType : MonoTy := .record (.cons 9 .never (.cons 10 (.arrow innerDemand .never) (.cons 11 (.arrow .int .never) .nil)))

theorem nested_record_function_argument_independently_typed :
    Typing (env domain .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env domain .never).locals.map Binding.signature
  let p := seedType
  let d := PolarView.demandView p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow (.record (.cons 42 (.arrow .int .unit) .nil)) d)) (.cons 3 (.arrow p (.arrow .int d)) (.cons 4 .unit .nil)))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow innerDemand .never)) (.cons 3 (.arrow d (.arrow .int .never)) (.cons 4 .unit .nil)))))
  let a (i : Fin 3) : MonoTy := if i.val = 0 then p else if i.val = 1 then .int else .unit
  let assignment : (q : Polarity) → Fin 3 → Ty Empty q := fun q i => match q with
    | .producer => a i | .demand => PolarView.demandView (a i)
  have use : Signature.Instance contract (.arrow bound .unit) := by
    refine ⟨assignment,fun i => PolarView.demandView_guarantees (a i),?_,rfl⟩
    intro z hz; exact False.elim (List.not_mem_nil hz)
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
      (.record [(9,.never),(10,.arrow domain .never),(11,.arrow .int .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow innerDemand .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow .int .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate (FieldsTyping.cons (LocalTyping.lit (value := .unit)) FieldsTyping.nil)))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp rfl)))


private def residualFor (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env d r) term).bind GraphNormalize.working

#guard (residualFor domain .never).any GraphNormalize.exactOutputGrammar
#guard (residualFor domain .never).bind OpenOutputTrace.decision == some true
#guard (residualFor (.record [(42,.arrow .int .bool)]) .never).bind OpenOutputTrace.decision == some false
#guard (Impl.infer (env domain .never) term).isOk

set_option maxRecDepth 8192 in
theorem record_with_open_arrow_returns_sound_principal :
    ∃ s, Impl.infer (env domain .never) term = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing (env domain .never) term u) ∧
      ∀ t, Typing (env domain .never) term t → ∃ u,s.Instance u ∧ Subtype u t := by
  have shape : (residualFor domain .never).any GraphNormalize.exactOutputGrammar = true := by cbv
  have plain : MixedMono.Plain (env domain .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  have cond : ∀ r, (SharedSourceChecksC711.raw (env domain .never) term).bind GraphNormalize.working = some r →
      GraphNormalize.exactOutputGrammar r = true := by
    intro r seen
    have joined : residualFor domain .never = some r := seen
    simpa [joined,Option.any] using shape
  obtain ⟨s,got⟩ := GraphRuntimeC712.complete_output_graph_lambda (env domain .never)
    lambdaBody _ plain nested_record_function_argument_independently_typed cond
  obtain ⟨has,good⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,good,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_with_open_arrow_bad_result_has_no_typing :
    ¬ ∃ t, Typing (env (.record [(42,.arrow .int .bool)]) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms nested_record_function_argument_independently_typed
#print axioms record_with_open_arrow_returns_sound_principal
#print axioms record_with_open_arrow_bad_result_has_no_typing


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem record_field_cannot_send_bool_into_a_separate_int_call :
    ¬ ∃ t, Typing (env (.record [(42,.arrow .bool .unit)]) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms record_field_cannot_send_bool_into_a_separate_int_call

end NestedOpenArrow

namespace ClosedDomainOpenResult
private abbrev contract : Signature := ⟨3,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (.arrow .int (.param 2)) (.param 0))),
  (3,.arrow (.param 0) (.arrow (.param 1) (.param 0))),(4,.param 2)]) .unit⟩
private abbrev env (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow .int .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra),(4,.lit .unit)]
private abbrev lambdaBody : Expr := .app choose argument
private abbrev term : Expr := .lam lambdaBody

private abbrev domain : AnnotationTy (Fin 0) := .arrow .int .unit
private abbrev innerDemand : Demand := .arrow .int .unit
private abbrev seedType : MonoTy := .record (.cons 9 .never (.cons 10 (.arrow innerDemand .never) (.cons 11 (.arrow .int .never) .nil)))

theorem closed_domain_open_result_independently_typed :
    Typing (env domain .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env domain .never).locals.map Binding.signature
  let p := seedType
  let d := PolarView.demandView p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow (.arrow .int .unit) d)) (.cons 3 (.arrow p (.arrow .int d)) (.cons 4 .unit .nil)))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow innerDemand .never)) (.cons 3 (.arrow d (.arrow .int .never)) (.cons 4 .unit .nil)))))
  let a (i : Fin 3) : MonoTy := if i.val = 0 then p else if i.val = 1 then .int else .unit
  let assignment : (q : Polarity) → Fin 3 → Ty Empty q := fun q i => match q with
    | .producer => a i | .demand => PolarView.demandView (a i)
  have use : Signature.Instance contract (.arrow bound .unit) := by
    refine ⟨assignment,fun i => PolarView.demandView_guarantees (a i),?_,rfl⟩
    intro z hz; exact False.elim (List.not_mem_nil hz)
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
      (.record [(9,.never),(10,.arrow domain .never),(11,.arrow .int .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow innerDemand .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow .int .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate (FieldsTyping.cons (LocalTyping.lit (value := .unit)) FieldsTyping.nil)))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp rfl)))


private def residualFor (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env d r) term).bind GraphNormalize.working

#guard (residualFor domain .never).any GraphNormalize.exactOutputGrammar
#guard (residualFor domain .never).bind OpenOutputTrace.decision == some true
#guard (residualFor (.arrow .int .bool) .never).bind OpenOutputTrace.decision == some false
#guard (Impl.infer (env domain .never) term).isOk

set_option maxRecDepth 8192 in
theorem closed_domain_open_result_returns_sound_principal :
    ∃ s, Impl.infer (env domain .never) term = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing (env domain .never) term u) ∧
      ∀ t, Typing (env domain .never) term t → ∃ u,s.Instance u ∧ Subtype u t := by
  have shape : (residualFor domain .never).any GraphNormalize.exactOutputGrammar = true := by cbv
  have plain : MixedMono.Plain (env domain .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  have cond : ∀ r, (SharedSourceChecksC711.raw (env domain .never) term).bind GraphNormalize.working = some r →
      GraphNormalize.exactOutputGrammar r = true := by
    intro r seen
    have joined : residualFor domain .never = some r := seen
    simpa [joined,Option.any] using shape
  obtain ⟨s,got⟩ := GraphRuntimeC712.complete_output_graph_lambda (env domain .never)
    lambdaBody _ plain closed_domain_open_result_independently_typed cond
  obtain ⟨has,good⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,good,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem closed_domain_open_result_bad_result_has_no_typing :
    ¬ ∃ t, Typing (env (.arrow .int .bool) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms closed_domain_open_result_independently_typed
#print axioms closed_domain_open_result_returns_sound_principal
#print axioms closed_domain_open_result_bad_result_has_no_typing


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_int_domain_cannot_receive_bool :
    ¬ ∃ t, Typing (env (.arrow .bool .unit) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms fixed_int_domain_cannot_receive_bool

end ClosedDomainOpenResult

namespace CompoundNegativeArgument
private abbrev contract : Signature := ⟨3,.arrow (.record [(0,.param 0),
  (1,.arrow (.param 0) (.param 0)),(2,.arrow (.param 0) (.arrow (.arrow (.arrow .int (.param 1)) (.param 2)) (.param 0))),
  (3,.arrow (.param 0) (.arrow (.param 1) (.param 0))),(4,.param 2)]) .unit⟩
private abbrev env (d r : AnnotationTy (Fin 0)) : Env :=
  ⟨[contract,⟨0,.record [(9,.never),(10,.arrow d r),(11,.arrow .bool .never)]⟩],[]⟩
private abbrev map := Expr.lam (.field (.var 0) 9)
private abbrev reader := Expr.lam (.field (.var 0) 10)
private abbrev extra := Expr.lam (.field (.var 0) 11)
private abbrev choose := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev argument := Expr.record [(0,.var 2),(1,map),(2,reader),(3,extra),(4,.lit .unit)]
private abbrev lambdaBody : Expr := .app choose argument
private abbrev term : Expr := .lam lambdaBody

private abbrev domain : AnnotationTy (Fin 0) := .arrow (.arrow .int .bool) .unit
private abbrev innerDemand : Demand := .arrow (.arrow .int .bool) .unit
private abbrev seedType : MonoTy := .record (.cons 9 .never (.cons 10 (.arrow innerDemand .never) (.cons 11 (.arrow .bool .never) .nil)))

theorem compound_negative_function_argument_independently_typed :
    Typing (env domain .never) term (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: (env domain .never).locals.map Binding.signature
  let p := seedType
  let d := PolarView.demandView p
  let bound : Demand := .record (.cons 0 d (.cons 1 (.arrow p d) (.cons 2 (.arrow p (.arrow (.arrow (.arrow .int .bool) .unit) d)) (.cons 3 (.arrow p (.arrow .bool d)) (.cons 4 .unit .nil)))))
  let actual : MonoTy := .record (.cons 0 p (.cons 1 (.arrow d p)
    (.cons 2 (.arrow d (.arrow innerDemand .never)) (.cons 3 (.arrow d (.arrow .bool .never)) (.cons 4 .unit .nil)))))
  let a (i : Fin 3) : MonoTy := if i.val = 0 then p else if i.val = 1 then .bool else .unit
  let assignment : (q : Polarity) → Fin 3 → Ty Empty q := fun q i => match q with
    | .producer => a i | .demand => PolarView.demandView (a i)
  have use : Signature.Instance contract (.arrow bound .unit) := by
    refine ⟨assignment,fun i => PolarView.demandView_guarantees (a i),?_,rfl⟩
    intro z hz; exact False.elim (List.not_mem_nil hz)
  have f : LocalTyping [] ctx (.var 1) (.arrow bound .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature use)
  have selected : LocalTyping [] ctx choose (.arrow bound .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have initial : LocalTyping [] ctx (.var 2) p :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance
      (.record [(9,.never),(10,.arrow domain .never),(11,.arrow .bool .never)])))
  have x : LocalTyping [] (.parameter d::ctx) (.var 0) p :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees p))
  have stepped : LocalTyping [] ctx map (.arrow d p : MonoTy) :=
    LocalTyping.lam (LocalTyping.subsume
      (LocalTyping.field (LocalTyping.subsume x (RecordOrder.singletonProjection _ 9 .never rfl)))
      (Order.never_is_bottom _))
  have opened : LocalTyping [] ctx reader (.arrow d (.arrow innerDemand .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 10 _ rfl)))
  have separate : LocalTyping [] ctx extra (.arrow d (.arrow .bool .never) : MonoTy) :=
    LocalTyping.lam (LocalTyping.field
      (LocalTyping.subsume x (RecordOrder.singletonProjection _ 11 _ rfl)))
  have constructed : LocalTyping [] ctx argument actual :=
    LocalTyping.record (FieldsTyping.cons initial
      (FieldsTyping.cons stepped (FieldsTyping.cons opened (FieldsTyping.cons separate (FieldsTyping.cons (LocalTyping.lit (value := .unit)) FieldsTyping.nil)))))
  exact LocalTyping.lam (LocalTyping.app selected (LocalTyping.check constructed
    ((GroundCheck.accepts_iff _ _).mp rfl)))


private def residualFor (d r : AnnotationTy (Fin 0)) : Option Scheme :=
  (SharedSourceChecksC711.raw (env d r) term).bind GraphNormalize.working

#guard (residualFor domain .never).any GraphNormalize.exactOutputGrammar
#guard (residualFor domain .never).bind OpenOutputTrace.decision == some true
#guard (residualFor (.arrow (.arrow .int .bool) .bool) .never).bind OpenOutputTrace.decision == some false
#guard (Impl.infer (env domain .never) term).isOk

set_option maxRecDepth 8192 in
theorem compound_negative_function_argument_returns_sound_principal :
    ∃ s, Impl.infer (env domain .never) term = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing (env domain .never) term u) ∧
      ∀ t, Typing (env domain .never) term t → ∃ u,s.Instance u ∧ Subtype u t := by
  have shape : (residualFor domain .never).any GraphNormalize.exactOutputGrammar = true := by cbv
  have plain : MixedMono.Plain (env domain .never) [] term :=
    (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  have cond : ∀ r, (SharedSourceChecksC711.raw (env domain .never) term).bind GraphNormalize.working = some r →
      GraphNormalize.exactOutputGrammar r = true := by
    intro r seen
    have joined : residualFor domain .never = some r := seen
    simpa [joined,Option.any] using shape
  obtain ⟨s,got⟩ := GraphRuntimeC712.complete_output_graph_lambda (env domain .never)
    lambdaBody _ plain compound_negative_function_argument_independently_typed cond
  obtain ⟨has,good⟩ := Impl.implemented_returns_are_sound _ _ _ got
  exact ⟨s,got,has,good,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compound_negative_bad_result_has_no_typing :
    ¬ ∃ t, Typing (env (.arrow (.arrow .int .bool) .bool) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms compound_negative_function_argument_independently_typed
#print axioms compound_negative_function_argument_returns_sound_principal
#print axioms compound_negative_bad_result_has_no_typing


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twice_reversed_flow_meets_the_same_bool_use :
    ¬ ∃ t, Typing (env (.arrow (.arrow .int .int) .unit) .never) term t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · exact lifts_trace_residual _ _ false (by set_option cbv.maxSteps 1000000 in cbv)

#print axioms twice_reversed_flow_meets_the_same_bool_use

end CompoundNegativeArgument

end Yulang.Goal.MixedArrowCycle

namespace Yulang.Goal.SignedCallChecksC712

private def front : List (Bound (Fin 3)) :=
  [.subtype .bool (.param 0),
   .subtype (.arrow .int .unit) (.param 2),
   .subtype (.param 2) (.arrow (.param 0) (.param 1))]

private def exampleScheme (extra : List (Bound (Fin 3))) : Scheme :=
  ⟨3,front ++ extra,.param 1⟩

/-- Bool is a lower only of the producer view of slot 0. It is not
an argument that must be supplied to the Int-input function. -/
theorem producer_only_bool_does_not_force_a_call :
    ∃ t, (exampleScheme []).Instance t :=
  (OpenOutputTrace.decision_exact _ true (by cbv)).mp rfl

theorem int_can_enter_the_demand_port_despite_a_bool_producer_lower :
    ∃ t, (exampleScheme [.accepts .int (.param 0)]).Instance t :=
  (OpenOutputTrace.decision_exact _ true (by cbv)).mp rfl

theorem bool_in_the_actual_demand_port_is_rejected :
    ¬ ∃ t, (exampleScheme [.accepts .bool (.param 0)]).Instance t := by
  intro model
  have wrong := (OpenOutputTrace.decision_exact (exampleScheme _) false (by cbv)).mpr model
  contradiction

theorem subtype_call_return_is_checked_at_the_producer_port :
    ¬ ∃ t, (exampleScheme [.accepts (.param 1) .int]).Instance t := by
  intro model
  have wrong := (OpenOutputTrace.decision_exact (exampleScheme _) false (by cbv)).mpr model
  contradiction

#guard OpenOutputTrace.decision (exampleScheme [.accepts (.param 1) .unit]) == some true

private def signedExample : List (OpenOutputTrace.Edge 3) :=
  [.seed 0 .bool false,.seed 0 .int true,.seed 2 (.arrow .int .unit) false,.subCall 2 0 1]
#guard (OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.pos 0)).contains .bool
#guard !(OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.neg 0)).contains .bool
#guard (OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.neg 0)).contains .int
#guard (OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.pos 0)).contains .int
#guard (OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.pos 1)).contains .unit
#guard !(OpenOutputTrace.finiteTrace signedExample (OpenOutputTrace.neg 1)).contains .unit

#print axioms producer_only_bool_does_not_force_a_call
#print axioms int_can_enter_the_demand_port_despite_a_bool_producer_lower
#print axioms bool_in_the_actual_demand_port_is_rejected
#print axioms subtype_call_return_is_checked_at_the_producer_port

end Yulang.Goal.SignedCallChecksC712

namespace Yulang.Goal.SymbolicCopyActualC712
private abbrev contract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .int)]) .unit⟩
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev constInt := Expr.lam (.lit (.int 1))
private abbrev observe := Expr.lam (.app (.var 0) (.lit (.int 0)))
private abbrev payload := Expr.record [(0,idExpr),(1,constInt),(2,idExpr),(3,observe)]
private abbrev source := Expr.lam (.app select payload)
private abbrev sigma : MonoTy := .arrow .int .int
private abbrev delta : Demand := .arrow .int .int
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem both_open_arrow_seeds_are_independently_typable :
    Typing env source (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: env.locals.map Binding.signature
  have inst : Signature.Instance contract (.arrow requested .unit) := by
    let a (p : Polarity) (_ : Fin 1) : Ty Empty p :=
      match p with | .producer => sigma | .demand => delta
    refine ⟨a,fun _ => PolarView.demandView_guarantees sigma,?_,rfl⟩
    intro b empty
    exact False.elim (List.not_mem_nil empty)
  have f : LocalTyping [] ctx (.var 1) (.arrow requested .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature inst)
  have chosen : LocalTyping [] ctx select (.arrow requested .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have i : LocalTyping [] ctx idExpr sigma :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy))))
  have c : LocalTyping [] ctx constInt sigma := LocalTyping.lam LocalTyping.lit
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.app target (LocalTyping.check LocalTyping.lit
      ((GroundCheck.accepts_iff _ _).mp rfl)))
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

private def residual : Option Scheme := (SharedSourceChecksC711.raw env source).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem unannotated_consumer_returns_original_principal_scheme :
    ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env source u) ∧
      ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t := by
  have passed : residual.bind GraphNormalize.residualDecision = some true := by cbv
  cases r : residual with
  | none => simp [r] at passed
  | some packet =>
    have ok : GraphNormalize.residualDecision packet = some true := by simpa [r] using passed
    obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_working_raw_reaches_infer env (.app select payload)
      packet r ok
    obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
    exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard residual.bind OpenOutputTrace.decision == some true
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard (Impl.infer env source).isOk
#print axioms both_open_arrow_seeds_are_independently_typable
#print axioms unannotated_consumer_returns_original_principal_scheme

private abbrev boolContract : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) .bool)]) .unit⟩
private abbrev badEnv : Env := ⟨[boolContract],[]⟩
private abbrev constBool := Expr.lam (.lit (.bool true))
private abbrev badPayload := Expr.record [(0,idExpr),(1,constBool),(2,idExpr),(3,observe)]
private abbrev badSource := Expr.lam (.app select badPayload)
private def badResidual : Option Scheme :=
  (SharedSourceChecksC711.raw badEnv badSource).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem observed_copy_result_cannot_turn_int_into_bool : ¬ ∃ t, Typing badEnv badSource t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard badResidual.bind OpenOutputTrace.decision == some false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
#guard !(Impl.infer badEnv badSource).isOk

#print axioms observed_copy_result_cannot_turn_int_into_bool

end Yulang.Goal.SymbolicCopyActualC712


namespace Yulang.Goal.RecordCopySourceC722
private abbrev contractFor (result : AnnotationTy (Fin 1)) : Signature := ⟨1,.arrow (.record [
  (0,.param 0),(1,.param 0),(2,.arrow (.param 0) (.param 0)),(3,.arrow (.param 0) result)]) .unit⟩
private abbrev contract := contractFor .int
private abbrev env : Env := ⟨[contract],[]⟩
private abbrev select := Expr.caseE (.lit .unit) [(.wildcard,.var 1),(.wildcard,.var 1)]
private abbrev idExpr := Expr.lam (.var 0)
private abbrev wrapId := Expr.lam (.record [(7,.var 0)])
private abbrev constInt := Expr.lam (.record [(7,.lit (.int 1))])
private abbrev observe := Expr.lam (.field (.app (.var 0) (.lit (.int 0))) 7)
private abbrev makePayload (peer : Expr) := Expr.record [(0,wrapId),(1,peer),(2,idExpr),(3,observe)]
private abbrev payload := makePayload constInt
private abbrev source := Expr.lam (.app select payload)
private abbrev valueRecord : MonoTy := .record (.cons 7 .int .nil)
private abbrev requiredRecord : Demand := .record (.cons 7 .int .nil)
private abbrev sigma : MonoTy := .arrow .int valueRecord
private abbrev delta : Demand := .arrow .int requiredRecord
private abbrev requested : Demand := .record (.cons 0 delta (.cons 1 delta
  (.cons 2 (.arrow sigma delta) (.cons 3 (.arrow sigma .int) .nil))))
private abbrev actual : MonoTy := .record (.cons 0 sigma (.cons 1 sigma
  (.cons 2 (.arrow delta sigma) (.cons 3 (.arrow delta .int) .nil))))

theorem record_wrapped_identity_is_independently_typable :
    Typing env source (.arrow .any .unit) := by
  let ctx : List Binding := .parameter .any :: env.locals.map Binding.signature
  have inst : Signature.Instance contract (.arrow requested .unit) := by
    let a (p : Polarity) (_ : Fin 1) : Ty Empty p :=
      match p with | .producer => sigma | .demand => delta
    refine ⟨a,fun _ => PolarView.demandView_guarantees sigma,?_,rfl⟩
    intro b empty
    exact False.elim (List.not_mem_nil empty)
  have f : LocalTyping [] ctx (.var 1) (.arrow requested .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature inst)
  have chosen : LocalTyping [] ctx select (.arrow requested .unit : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 1),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl f (ArmsTyping.cons (locals := []) rfl f ArmsTyping.nil))
  have i : LocalTyping [] ctx wrapId sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons
      (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy))))
      FieldsTyping.nil))
  have c : LocalTyping [] ctx constInt sigma :=
    LocalTyping.lam (LocalTyping.record (FieldsTyping.cons LocalTyping.lit FieldsTyping.nil))
  have step : LocalTyping [] ctx idExpr (.arrow delta sigma : MonoTy) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma)))
  have target : LocalTyping [] (.parameter delta::ctx) (.var 0) sigma :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees sigma))
  have obs : LocalTyping [] ctx observe (.arrow delta .int : MonoTy) :=
    LocalTyping.lam (LocalTyping.field (LocalTyping.app target (LocalTyping.check LocalTyping.lit
      ((GroundCheck.accepts_iff _ _).mp rfl))))
  have arg : LocalTyping [] ctx payload actual :=
    LocalTyping.record (FieldsTyping.cons i (FieldsTyping.cons c (FieldsTyping.cons step (FieldsTyping.cons obs FieldsTyping.nil))))
  exact LocalTyping.lam (LocalTyping.app chosen (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

private def residual : Option Scheme := (SharedSourceChecksC711.raw env source).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem record_wrapped_identity_reaches_principal_inference :
    ∃ s, Impl.infer env source = .ok s ∧ (∃ u,s.Instance u) ∧
      (∀ u,s.Instance u → Typing env source u) ∧
      ∀ t, Typing env source t → ∃ u,s.Instance u ∧ Subtype u t := by
  have passed : residual.bind GraphNormalize.residualDecision = some true := by
    set_option cbv.maxSteps 1000000 in cbv
  cases seen : residual with
  | none => simp [seen] at passed
  | some packet =>
    have ok : GraphNormalize.residualDecision packet = some true := by simpa [seen] using passed
    obtain ⟨s,got⟩ := GraphRuntimeC712.accepted_working_raw_reaches_infer env (.app select payload)
      packet seen ok
    obtain ⟨has,valid⟩ := Impl.implemented_returns_are_sound _ _ _ got
    exact ⟨s,got,has,valid,ApplyPrincipal.returned_is_principal _ _ _ got⟩

#guard residual.bind OpenOutputTrace.decision == some true
#guard (Impl.infer env source).isOk
#print axioms record_wrapped_identity_is_independently_typable
#print axioms record_wrapped_identity_reaches_principal_inference
private abbrev badEnv : Env := ⟨[contractFor .bool],[]⟩
private abbrev constBool := Expr.lam (.record [(7,.lit (.bool true))])
private abbrev badSource := Expr.lam (.app select (makePayload constBool))
private def badResidual := (SharedSourceChecksC711.raw badEnv badSource).bind GraphNormalize.working

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem record_projection_cannot_change_int_to_bool :
    ¬ ∃ t, Typing badEnv badSource t := by
  apply GraphRuntimeC712.rejected_raw_has_no_typing
  · exact (MixedMono.plainCheck_exact _ _ _).mp (by cbv)
  · set_option cbv.maxSteps 1000000 in cbv

#guard badResidual.bind OpenOutputTrace.decision == some false
#guard !(Impl.infer badEnv badSource).isOk
#print axioms record_projection_cannot_change_int_to_bool

end Yulang.Goal.RecordCopySourceC722
namespace Yulang.Goal.MixedCopyReturnsC722

/-- The qualifier of the record field is deliberately separated from the
call output by a signed alias; the same binder also flows through a
bare copy. Neither branch may be treated as a fresh binder. -/
private def packet (wanted : Demand) (label : Nat := 7) : Scheme := ⟨8,[
  .accepts (.arrow (.param 0) (.record (.cons 7 (.param 0) .nil))) (.param 1),
  .accepts (.arrow (.param 0) (.param 0)) (.param 2),
  .subtype (.param 1) (.arrow (.param 3) (.param 4)),
  .subtype (.param 2) (.arrow (.param 3) (.param 5)),
  .accepts .int (.param 3),
  .accepts (.param 4) (.param 7),
  .subtype (.param 7) (.record (.cons label (.param 6) .nil)),
  .accepts (.param 6) (MonomorphicCtor.liftClosed wanted),
  .accepts (.param 5) .int], .unit⟩

set_option maxRecDepth 8192 in
theorem bare_and_wrapped_copies_share_one_model : ∃ t, (packet .int).Instance t :=
  (OpenOutputTrace.decision_exact _ true (by cbv)).mp rfl

set_option maxRecDepth 8192 in
theorem one_field_conflict_refutes_the_mixed_packet :
    ¬ ∃ t, (packet .bool).Instance t := by
  intro impossible
  have wrong := (OpenOutputTrace.decision_exact (packet .bool) false (by cbv)).mpr impossible
  contradiction

-- A projection of a different label is not evidence that the copied
-- value arrived there. This certificate route must abstain here.
#guard OpenOutputTrace.decision (packet .bool 23) == none

#print axioms bare_and_wrapped_copies_share_one_model
#print axioms one_field_conflict_refutes_the_mixed_packet
end Yulang.Goal.MixedCopyReturnsC722
