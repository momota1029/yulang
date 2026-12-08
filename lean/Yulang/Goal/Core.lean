import Yulang.CommonNominalFullDemand

/-!
# Statement-first pure core

This is the owner-review draft. The statement file fixes the declarative
judgment and the interface of a total inference function. The function body
and the three proofs are the only holes in this module.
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

/-- Finite pure type syntax. The parameter carrier is empty for monotypes
and finite for schemes. Enum heads are monomorphic and nominal. -/
inductive Ty (α : Type) where
  | param (name : α)
  | int
  | bool
  | unit
  | never
  | any
  | arrow (domain codomain : Ty α)
  | union (left right : Ty α)
  | inter (left right : Ty α)
  | emptyRecord
  | record (label : Nat) (field tail : Ty α)
  | nominal (family : Nat)

/-- Closed types used by the declarative judgment. -/
abbrev MonoTy := Ty Empty

/-- Replace a type's parameter leaves simultaneously. -/
def Ty.subst {α β : Type} (assign : α → Ty β) : Ty α → Ty β
  | .param name => assign name
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .never => .never
  | .any => .any
  | .arrow domain codomain => .arrow (domain.subst assign) (codomain.subst assign)
  | .union left right => .union (left.subst assign) (right.subst assign)
  | .inter left right => .inter (left.subst assign) (right.subst assign)
  | .emptyRecord => .emptyRecord
  | .record label field tail => .record label (field.subst assign) (tail.subst assign)
  | .nominal family => .nominal family

private def toCommon : MonoTy → CommonNominalFinite.Ty Unit
  | .param name => nomatch name
  | .int => .base .int
  | .bool => .base .bool
  | .unit => .base .unit
  | .never => .bottom
  | .any => .top
  | .arrow domain codomain => .arrow (toCommon domain) () (toCommon codomain) ()
  | .union left right => .union (toCommon left) (toCommon right)
  | .inter left right => .inter (toCommon left) (toCommon right)
  | .emptyRecord => .emptyRecord
  | .record label field tail => .record label (toCommon field) (toCommon tail)
  | .nominal family => .nominal family []

/-- Demand-based subtyping of closed pure types. The single row has trivial
inclusion. The imported relation quantifies every demand and rank. -/
def Subtype (source target : MonoTy) : Prop :=
  CommonNominalFullDemand.ProducerLe (fun _ _ => True) (toCommon source) (toCommon target)

/-- A rank-one scheme with finitely many type parameters and subtype bounds.
Parameters that occur only in the bounds are hidden from the result type. -/
structure Scheme where
  parameters : Nat
  bounds : List (Ty (Fin parameters) × Ty (Fin parameters))
  body : Ty (Fin parameters)

/-- An instance substitutes the same assignment throughout the body and bounds.
Subsumption is applied separately. -/
def Scheme.Instance (scheme : Scheme) (type : MonoTy) : Prop :=
  ∃ assign : Fin scheme.parameters → MonoTy,
    (∀ bound ∈ scheme.bounds,
      Subtype (bound.1.subst assign) (bound.2.subst assign)) ∧
    scheme.body.subst assign = type

/-- Constructor payload types for a nominal enum, ordered by tag index.
Each constructor's arguments are ordered as written. -/
structure EnumDecl where
  constructors : List (List MonoTy)

/-- The finite input environment of an already resolved expression.
The head of `locals` is index zero. Enum declarations are indexed by family. -/
structure Env where
  locals : List Scheme
  enums : List EnumDecl

/-- A local variable has a single type, an input signature, or a value
right-hand side together with its captured binding context. -/
inductive Binding where
  | mono (type : MonoTy)
  | signature (scheme : Scheme)
  | poly (rhs : Expr) (captured : List Binding)

private def Pattern.binds (enums : List EnumDecl) (type : MonoTy) :
    Pattern → List MonoTy → Prop
  | .wildcard, types => types = []
  | .bind, types => types = [type]
  | .ctor family tag arity, types =>
      type = .nominal family ∧
        ∃ decl, enums[family]? = some decl ∧ decl.constructors[tag]? = some types ∧
          types.length = arity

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
  bindings. A value let reopens its right-hand side in its captured context at
  each use. A computed let shares a single type. -/
  inductive LocalTyping (enums : List EnumDecl) : List Binding → Expr → MonoTy → Prop where
    | var {ctx index binding type} : ctx[index]? = some binding → BindingTyping enums binding type →
        LocalTyping enums ctx (.var index) type
    | lit {ctx value} : LocalTyping enums ctx (.lit value) (Literal.type value)
    | lam {ctx input output body} : LocalTyping enums (.mono input :: ctx) body output →
        LocalTyping enums ctx (.lam body) (.arrow input output)
    | app {ctx fn arg input output} : LocalTyping enums ctx fn (.arrow input output) → LocalTyping enums ctx arg input →
        LocalTyping enums ctx (.app fn arg) output
    | letValue {ctx rhs type body output} : rhs.isValue = true → LocalTyping enums ctx rhs type →
        LocalTyping enums (.poly rhs ctx :: ctx) body output →
        LocalTyping enums ctx (.letE rhs body) output
    | letMono {ctx rhs type body output} : LocalTyping enums ctx rhs type →
        LocalTyping enums (.mono type :: ctx) body output →
        LocalTyping enums ctx (.letE rhs body) output
    | record {ctx fields type} : FieldsTyping enums ctx fields type →
        LocalTyping enums ctx (.record fields) type
    | field {ctx source label type} : LocalTyping enums ctx source (.record label type .emptyRecord) →
        LocalTyping enums ctx (.field source label) type
    | ctor {ctx family tag decl args} : enums[family]? = some decl → decl.constructors[tag]? = some args →
        LocalTyping enums ctx (.ctor family tag) (args.foldr .arrow (.nominal family))
    | caseE {ctx scrutinee input arms output} : LocalTyping enums ctx scrutinee input → arms ≠ [] →
        covered enums input arms → ArmsTyping enums ctx input arms output →
        LocalTyping enums ctx (.caseE scrutinee arms) output
    | subsume {ctx expr type target} : LocalTyping enums ctx expr type → Subtype type target →
        LocalTyping enums ctx expr target

  /-- A binding can be used at its stored type, at a signature instance, or at
  any type derived for the value in its original context. -/
  inductive BindingTyping (enums : List EnumDecl) : Binding → MonoTy → Prop where
    | mono {type} : BindingTyping enums (.mono type) type
    | signature {scheme type} : Scheme.Instance scheme type → BindingTyping enums (.signature scheme) type
    | poly {captured rhs type} : LocalTyping enums captured rhs type → BindingTyping enums (.poly rhs captured) type

  /-- Record fields assemble a required-field spine in written order. -/
  inductive FieldsTyping (enums : List EnumDecl) :
      List Binding → List (Nat × Expr) → MonoTy → Prop where
    | nil {ctx} : FieldsTyping enums ctx [] .emptyRecord
    | cons {ctx expr type fields target label} : LocalTyping enums ctx expr type → FieldsTyping enums ctx fields target →
        FieldsTyping enums ctx ((label, expr) :: fields) (.record label type target)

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

set_option warningAsError false in
/-- The total inference entry point. Success yields a checked scheme.
The placeholder body is reserved for the executable implementation. -/
opaque infer (_env : Env) (_expr : Expr) : Except InferError Scheme := by
  sorry

set_option warningAsError false in
/-- Every successful result has an instance, and every instance is derivable
at that type in the same environment. -/
theorem infer_sound (env : Env) (expr : Expr) (scheme : Scheme)
    (success : infer env expr = .ok scheme) :
    (∃ type, scheme.Instance type) ∧
      ∀ type, scheme.Instance type → Typing env expr type := by
  sorry

set_option warningAsError false in
/-- Every declaratively typable expression succeeds in the same environment. -/
theorem infer_complete (env : Env) (expr : Expr) (type : MonoTy)
    (derivable : Typing env expr type) :
    ∃ scheme, infer env expr = .ok scheme := by
  sorry

set_option warningAsError false in
/-- Every declarative type is above an instance of the actual returned scheme. -/
theorem infer_principal (env : Env) (expr : Expr) (type : MonoTy)
    (derivable : Typing env expr type) :
    ∃ scheme instanceType, infer env expr = .ok scheme ∧
      scheme.Instance instanceType ∧ Subtype instanceType type := by
  sorry

end Yulang.Goal
