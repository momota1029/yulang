/-!
# Statement-first pure core

This frozen module fixes the declarative judgment and states the three
obligations for any candidate inference function.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

/-- The three literal forms admitted by this fragment, with their contents. -/
inductive Literal where
  | int : Int → Literal
  | bool : Bool → Literal
  | unit

/-- A flat constructor pattern introduces one slot for each payload position.
The resolver reserves the slot even if that position is a wildcard. -/
inductive Pattern where
  | wildcard
  | bind
  | ctor (family tag arity : Nat)

/-- Untyped, name-resolved syntax. Local references are de Bruijn indices, and
constructor family and tag indices are resolved declaration identities.
Case arms retain source order. Let right-hand sides are outside their binder. -/
inductive Expr where
  | var (index : Nat)
  | lit (value : Literal)
  | lam (body : Expr)
  | app (fn arg : Expr)
  | letE (rhs body : Expr)
  | record (fields : List (Nat × Expr))
  | field (source : Expr) (label : Nat)
  | ctor (family tag : Nat)
  | caseE (scrutinee : Expr) (arms : List (Pattern × Expr))

mutual
  /-- The syntactic value restriction for this pure fragment. -/
  def Expr.isValue : Expr → Bool
    | .var _ | .lit _ | .lam _ | .ctor _ _ => true
    | .record fields => fieldsAreValues fields
    | .app _ _ | .letE _ _ | .field _ _ | .caseE _ _ => false

  private def fieldsAreValues : List (Nat × Expr) → Bool
    | [] => true
    | (_, value) :: rest => value.isValue && fieldsAreValues rest
end

/-- Producer types describe outputs. Demand types describe requirements. -/
inductive Polarity where
  | producer
  | demand

/-- Reverse an occurrence's polarity when entering a function domain. -/
def Polarity.flip : Polarity → Polarity
  | .producer => .demand
  | .demand => .producer

mutual
  /-- Finite pure types indexed by occurrence polarity. Arrows reverse polarity
  in their domain. Record fields have the polarity of the record. -/
  inductive Ty (α : Type) : Polarity → Type where
    | param {p} (name : α) : Ty α p
    | int {p} : Ty α p
    | bool {p} : Ty α p
    | unit {p} : Ty α p
    | never {p} : Ty α p
    | any {p} : Ty α p
    | arrow {p} (domain : Ty α p.flip) (codomain : Ty α p) : Ty α p
    | union (left right : Ty α .producer) : Ty α .producer
    | inter (left right : Ty α .demand) : Ty α .demand
    | record {p} (fields : RecordTy α p) : Ty α p
    | nominal {p} (family : Nat) : Ty α p

  /-- A spine of required record fields, in source order. -/
  inductive RecordTy (α : Type) : Polarity → Type where
    | nil {p} : RecordTy α p
    | cons {p} (label : Nat) (field : Ty α p) (rest : RecordTy α p) : RecordTy α p
end

/-- Closed producer types assigned to expressions. -/
abbrev MonoTy := Ty Empty .producer

/-- Closed requirements on values, including function domains. -/
abbrev Demand := Ty Empty .demand

mutual
  /-- Substitute parameters simultaneously, preserving each occurrence's polarity. -/
  def Ty.subst {α β : Type} (assign : (p : Polarity) → α → Ty β p) {p : Polarity} :
      Ty α p → Ty β p
    | .param name => assign p name
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .arrow domain codomain => .arrow (domain.subst assign) (codomain.subst assign)
    | .union left right => .union (left.subst assign) (right.subst assign)
    | .inter left right => .inter (left.subst assign) (right.subst assign)
    | .record fields => .record (fields.subst assign)
    | .nominal family => .nominal family

  /-- Substitute parameters in every field of a record spine. -/
  def RecordTy.subst {α β : Type} {p : Polarity}
      (assign : (p : Polarity) → α → Ty β p) : RecordTy α p → RecordTy β p
    | .nil => .nil
    | .cons label field rest => .cons label (field.subst assign) (rest.subst assign)
end

/-- Base and nominal heads that can participate in an implicit cast. -/
inductive Head where
  | int
  | bool
  | unit
  | nominal (family : Nat)

/-- Direct implicit casts from source heads to expected heads. Identical heads
are accepted without a cast. -/
abbrev CastTable := Head → Head → Prop

/-- The cast table used for demand checks in the declaration-free core. -/
def CastTable.empty : CastTable := fun _ _ => False

/-- Observable pure requirements. A call tests the result at its given
argument. Field observations follow the first occurrence of a label. -/
inductive Probe where
  | trivial
  | int
  | bool
  | unit
  | records
  | field (label : Nat) (payload : Probe)
  | nominal (family : Nat)
  | call (argument : MonoTy) (result : Probe)

@[simp] private def Probe.acceptsHead (casts : CastTable) (source : Head) : Probe → Prop
  | .int => source = .int ∨ casts source .int
  | .bool => source = .bool ∨ casts source .bool
  | .unit => source = .unit ∨ casts source .unit
  | .nominal family => source = .nominal family ∨ casts source (.nominal family)
  | _ => False

mutual
  /-- Interpret a pure observation using the supplied cast table and comparison
  for call arguments. Every branch of a producer union must pass the probe. -/
  def Probe.step (casts : CastTable) (argumentFits : {p : Polarity} → MonoTy → Ty Empty p → Prop)
      {p : Polarity} : Ty Empty p → Probe → Prop
    | _, .trivial => True
    | .param name, _ => nomatch name
    | .never, _ => True
    | .union left right, probe => Probe.step casts argumentFits left probe ∧ Probe.step casts argumentFits right probe
    | .inter left right, probe => Probe.step casts argumentFits left probe ∨ Probe.step casts argumentFits right probe
    | .int, probe => probe.acceptsHead casts .int
    | .bool, probe => probe.acceptsHead casts .bool
    | .unit, probe => probe.acceptsHead casts .unit
    | .record _, .records => True
    | .record fields, .field label payload => probeFields casts argumentFits fields label payload
    | .nominal family, probe => probe.acceptsHead casts (.nominal family)
    | .arrow domain codomain, .call argument result =>
        argumentFits argument domain ∧ Probe.step casts argumentFits codomain result
    | _, _ => False

  private def probeFields (casts : CastTable) (argumentFits : {p : Polarity} → MonoTy → Ty Empty p → Prop)
      {p : Polarity} : RecordTy Empty p → Nat → Probe → Prop
    | .nil, _, _ => False
    | .cons label field rest, required, payload =>
        if label = required then Probe.step casts argumentFits field payload
        else probeFields casts argumentFits rest required payload
end

/-- Interpret one pure observation in the given cast table at a given
argument-comparison depth. Each argument comparison tests inclusion at the
preceding depth. The expected domain is read without casts. -/
def Probe.holdsAt (casts : CastTable) : Nat → {p : Polarity} → Ty Empty p → Probe → Prop
  | 0, _, type, probe => Probe.step casts (fun _ _ => True) type probe
  | depth + 1, _, type, probe => Probe.step casts (fun argument domain =>
      ∀ test, holdsAt CastTable.empty depth domain test → holdsAt casts depth argument test) type probe

/-- In the given cast table, the available type guarantees every pure
observation of the required type. -/
private def Guarantees (casts : CastTable) {p q : Polarity}
    (available : Ty Empty p) (required : Ty Empty q) : Prop :=
  ∀ depth probe, Probe.holdsAt casts depth required probe → Probe.holdsAt casts depth available probe

/-- In the given cast table, a producer satisfies all observations of a demand.
The demand itself is read without casts, so an expected head requires its own
head observation even when casts out of that head are available. -/
def Accepts (casts : CastTable) (producer : MonoTy) (demand : Demand) : Prop :=
  ∀ depth probe, Probe.holdsAt CastTable.empty depth demand probe →
    Probe.holdsAt casts depth producer probe

/-- In every cast table, the source accepts every demand the target accepts
in that same table. -/
def Subtype (source target : MonoTy) : Prop :=
  ∀ (casts : CastTable) (demand : Demand), Accepts casts target demand → Accepts casts source demand

/-- A finite constraint on a producer against either a producer or a demand. -/
inductive Bound (α : Type) where
  | subtype (source target : Ty α .producer)
  | accepts (source : Ty α .producer) (demand : Ty α .demand)

/-- A rank-one result scheme with finitely many parameters and polar bounds.
Parameters that occur only in the bounds are hidden from the result type. -/
structure Scheme where
  parameters : Nat
  bounds : List (Bound (Fin parameters))
  body : Ty (Fin parameters) .producer

/-- An instance uses one polarity-preserving assignment for the body and all
bounds. A parameter's demand view guarantees its producer view in every cast
table. Demand bounds are checked in the core's empty cast table. -/
def Scheme.Instance (scheme : Scheme) (type : MonoTy) : Prop :=
  ∃ assign : (p : Polarity) → Fin scheme.parameters → Ty Empty p,
    (∀ name casts, Guarantees casts (assign .demand name) (assign .producer name)) ∧
    (∀ bound ∈ scheme.bounds, match bound with
      | .subtype source target => Subtype (source.subst assign) (target.subst assign)
      | .accepts source demand => Accepts CastTable.empty (source.subst assign) (demand.subst assign)) ∧
    scheme.body.subst assign = type

/-- Annotation syntax in the pure core, with finite records and monomorphic
nominal heads. Each constructor can be used in either polarity. -/
inductive AnnotationTy (α : Type) where
  | param (name : α)
  | int
  | bool
  | unit
  | never
  | any
  | arrow (domain codomain : AnnotationTy α)
  | record (fields : List (Nat × AnnotationTy α))
  | nominal (family : Nat)

mutual
  /-- Embed an annotation at the requested polarity. -/
  def AnnotationTy.toTy {α : Type} (p : Polarity) : AnnotationTy α → Ty α p
    | .param name => .param name
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .arrow domain codomain => .arrow (domain.toTy p.flip) (codomain.toTy p)
    | .record fields => .record (annotationFields p fields)
    | .nominal family => .nominal family

  private def annotationFields {α : Type} (p : Polarity) :
      List (Nat × AnnotationTy α) → RecordTy α p
    | [] => .nil
    | (label, field) :: rest => .cons label (field.toTy p) (annotationFields p rest)
end

/-- An input signature quantifies finitely many annotation variables. -/
structure Signature where
  parameters : Nat
  body : AnnotationTy (Fin parameters)

/-- Instantiate an input signature with the same parameter discipline as a
result scheme and an empty list of bounds. -/
def Signature.Instance (signature : Signature) (type : MonoTy) : Prop :=
  Scheme.Instance ⟨signature.parameters, [], signature.body.toTy .producer⟩ type

/-- Closed constructor payload annotations for a nominal enum, ordered by tag
index. Each constructor's arguments are ordered as written. -/
structure EnumDecl where
  constructors : List (List (AnnotationTy Empty))

/-- The finite input environment of an already resolved expression.
The head of `locals` is index zero. Enum declarations are indexed by family.
The core has no cast declarations, so its demand checks use `CastTable.empty`. -/
structure Env where
  locals : List Signature
  enums : List EnumDecl

/-- A local variable has a produced type, a parameter's input demand, an input
signature, or a value right-hand side with its captured binding context. -/
inductive Binding where
  | mono (type : MonoTy)
  | parameter (input : Demand)
  | signature (scheme : Signature)
  | poly (rhs : Expr) (captured : List Binding)

private def Pattern.binds (enums : List EnumDecl) (type : MonoTy) :
    Pattern → List MonoTy → Prop
  | .wildcard, types => types = []
  | .bind, types => types = [type]
  | .ctor family tag arity, types =>
      type = .nominal family ∧
        ∃ decl args, enums[family]? = some decl ∧ decl.constructors[tag]? = some args ∧
          types = args.map (AnnotationTy.toTy .producer) ∧ args.length = arity

private def Pattern.isDefault : Pattern → Bool
  | .wildcard | .bind => true
  | .ctor _ _ _ => false

private def Pattern.hasTag (family tag : Nat) : Pattern → Bool
  | .ctor actualFamily actualTag _ => family == actualFamily && tag == actualTag
  | .wildcard | .bind => false

private def covered (enums : List EnumDecl) (type : MonoTy) (arms : List (Pattern × Expr)) :
    Prop :=
  (∃ arm ∈ arms, arm.1.isDefault = true) ∨
    ∃ family decl, type = .nominal family ∧ enums[family]? = some decl ∧
      ∀ tag, tag < decl.constructors.length →
        ∃ arm ∈ arms, arm.1.hasTag family tag = true

private def Literal.type : Literal → MonoTy
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

mutual
  /-- Independent declarative typing under fixed enum declarations and local
  bindings. A producer judgment assigns a type and a demand judgment checks a
  requirement. A value let reopens its right-hand side in its captured context
  at each use. A computed let shares a single type. -/
  inductive LocalTyping (enums : List EnumDecl) :
      List Binding → Expr → {p : Polarity} → Ty Empty p → Prop where
    | var {p ctx index binding} {type : Ty Empty p} : ctx[index]? = some binding → BindingTyping enums binding type →
        LocalTyping enums ctx (.var index) type
    | lit {ctx value} : LocalTyping enums ctx (.lit value) (Literal.type value)
    | lam {ctx input output body} : LocalTyping enums (.parameter input :: ctx) body output →
        LocalTyping enums ctx (.lam body) (Ty.arrow (p := .producer) input output)
    | app {ctx fn arg} {input : Demand} {output : MonoTy} : LocalTyping enums ctx fn (Ty.arrow (p := .producer) input output) → LocalTyping enums ctx arg input →
        LocalTyping enums ctx (.app fn arg) output
    | letValue {p ctx rhs} {type : MonoTy} {body} {output : Ty Empty p} : rhs.isValue = true → LocalTyping enums ctx rhs type →
        LocalTyping enums (.poly rhs ctx :: ctx) body output →
        LocalTyping enums ctx (.letE rhs body) output
    | letMono {p ctx rhs type body} {output : Ty Empty p} : LocalTyping enums ctx rhs type →
        LocalTyping enums (.mono type :: ctx) body output →
        LocalTyping enums ctx (.letE rhs body) output
    | record {ctx fields type} : FieldsTyping enums ctx fields type →
        LocalTyping enums ctx (.record fields) (.record type)
    | field {ctx source label type} : LocalTyping enums ctx source (.record (.cons label type .nil)) →
        LocalTyping enums ctx (.field source label) type
    | ctor {ctx family tag decl args} : enums[family]? = some decl → decl.constructors[tag]? = some args →
        LocalTyping enums ctx (.ctor family tag) (args.foldr (fun arg result => Ty.arrow (p := .producer) (arg.toTy .demand) result) (.nominal family))
    | caseE {ctx scrutinee input arms output} : LocalTyping enums ctx scrutinee input → arms ≠ [] →
        covered enums input arms → ArmsTyping enums ctx input arms output →
        LocalTyping enums ctx (.caseE scrutinee arms) output
    | subsume {ctx expr type target} : LocalTyping enums ctx expr type → Subtype type target →
        LocalTyping enums ctx expr target
    | check {ctx expr source demand} : LocalTyping enums ctx expr source → Accepts CastTable.empty source demand →
        LocalTyping enums ctx expr demand

  /-- Read the type of a binding, use observations guaranteed by a parameter,
  instantiate a signature, or recheck a value in its original context. Parameter
observations must be guaranteed in every cast table. -/
  inductive BindingTyping (enums : List EnumDecl) :
      Binding → {p : Polarity} → Ty Empty p → Prop where
    | mono {type} : BindingTyping enums (.mono type) type
    | parameter {p input} {type : Ty Empty p} : (∀ casts, Guarantees casts input type) →
        BindingTyping enums (.parameter input) type
    | signature {scheme type} : Signature.Instance scheme type → BindingTyping enums (.signature scheme) type
    | poly {p captured rhs} {type : Ty Empty p} : LocalTyping enums captured rhs type → BindingTyping enums (.poly rhs captured) type

  /-- Record fields assemble their producer types in written order. -/
  inductive FieldsTyping (enums : List EnumDecl) :
      List Binding → List (Nat × Expr) → RecordTy Empty .producer → Prop where
    | nil {ctx} : FieldsTyping enums ctx [] .nil
    | cons {ctx expr type fields target label} : LocalTyping enums ctx expr type → FieldsTyping enums ctx fields target →
        FieldsTyping enums ctx ((label, expr) :: fields) (.cons label type target)

  /-- Every arm is checked against the same scrutinee and result type.
  Positional bindings are prepended in written order. -/
  inductive ArmsTyping (enums : List EnumDecl) :
      List Binding → MonoTy → List (Pattern × Expr) → MonoTy → Prop where
    | nil {ctx input output} : ArmsTyping enums ctx input [] output
    | cons {ctx input pattern locals body output arms} : Pattern.binds enums input pattern locals →
        LocalTyping enums (locals.map Binding.mono ++ ctx) body output →
        ArmsTyping enums ctx input arms output →
        ArmsTyping enums ctx input ((pattern, body) :: arms) output
end

/-- Top-level declarative judgment for an already resolved expression. -/
def Typing (env : Env) (expr : Expr) (type : MonoTy) : Prop :=
  LocalTyping env.enums (env.locals.map Binding.signature) expr type

/-- Failure at the pure inference boundary means rejection of the input. -/
inductive InferError where
  | untypable

/-- Every successful result has an instance, and every instance is derivable
at that type in the same environment. -/
def Sound (I : Env → Expr → Except InferError Scheme) : Prop :=
  ∀ (env : Env) (expr : Expr) (scheme : Scheme),
    I env expr = .ok scheme →
    (∃ type, scheme.Instance type) ∧
      ∀ type, scheme.Instance type → Typing env expr type

/-- Every declaratively typable expression succeeds in the same environment. -/
def Complete (I : Env → Expr → Except InferError Scheme) : Prop :=
  ∀ (env : Env) (expr : Expr) (type : MonoTy),
    Typing env expr type →
    ∃ scheme, I env expr = .ok scheme

/-- Every declarative type is above an instance of the actual returned scheme. -/
def Principal (I : Env → Expr → Except InferError Scheme) : Prop :=
  ∀ (env : Env) (expr : Expr) (type : MonoTy),
    Typing env expr type →
    ∃ scheme instanceType, I env expr = .ok scheme ∧
      scheme.Instance instanceType ∧ Subtype instanceType type

end Yulang.Goal
