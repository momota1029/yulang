/-!
# Pure core with declared variance and invariant intervals (draft)

This proposed module fixes the declarative judgment and states the three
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

/-- Resolved parameter metadata, in declaration order. Phantom slots retain arity. -/
inductive Variance where
  | covariant
  | contravariant
  | invariant
  | unused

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
    | tycon {p} (family : Nat) (args : TyArgs α p) : Ty α p

  /-- A resolved application carries the declaration's variance at each slot.
  An invariant interval always has a positive lower and a negative upper bound. -/
  inductive TyArgs (α : Type) : Polarity → Type where
    | nil {p} : TyArgs α p
    | cov {p} (arg : Ty α p) (rest : TyArgs α p) : TyArgs α p
    | contra {p} (arg : Ty α p.flip) (rest : TyArgs α p) : TyArgs α p
    | inv {p} (lo : Ty α .producer) (hi : Ty α .demand) (rest : TyArgs α p) : TyArgs α p
    | unused {p} (rest : TyArgs α p) : TyArgs α p

  /-- A spine of required record fields, in source order. -/
  inductive RecordTy (α : Type) : Polarity → Type where
    | nil {p} : RecordTy α p
    | cons {p} (label : Nat) (field : Ty α p) (rest : RecordTy α p) : RecordTy α p
end

/-- The original nullary nominal type. -/
abbrev Ty.nominal {α : Type} {p : Polarity} (family : Nat) : Ty α p :=
  .tycon family .nil

/-- Together with the family index, this spine identifies a resolved head. -/
def TyArgs.modes {α : Type} {p : Polarity} : TyArgs α p → List Variance
  | .nil => []
  | .cov _ rest => .covariant :: rest.modes
  | .contra _ rest => .contravariant :: rest.modes
  | .inv _ _ rest => .invariant :: rest.modes
  | .unused rest => .unused :: rest.modes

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
    | .tycon family args => .tycon family (args.subst assign)

  /-- Substitute into both endpoints using the same assignment as the enclosing type. -/
  def TyArgs.subst {α β : Type} {p : Polarity}
      (assign : (p : Polarity) → α → Ty β p) : TyArgs α p → TyArgs β p
    | .nil => .nil
    | .cov a rest => .cov (a.subst assign) (rest.subst assign)
    | .contra a rest => .contra (a.subst assign) (rest.subst assign)
    | .inv lo hi rest => .inv (lo.subst assign) (hi.subst assign) (rest.subst assign)
    | .unused rest => .unused (rest.subst assign)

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

/-!
## Observations of applied types

At an invariant slot, a demand $[c,d]$ observes $d$ and the absence of
observations of $c$. A producer $[a,b]$ answers with $a$ and the absence
of observations of $b$. Transferring the tests gives exactly $a ≤ d$ and
$c ≤ b$. Each test carries its own table, so both endpoints see the same
casts even under a different ambient table.
-/

/-- One argument observation. The lower test observes absence, reversing inclusion. -/
inductive SlotTest (α : Type) where
  | output (test : α)
  | input (argument : MonoTy)
  | lower (table : CastTable) (test : α)
  | upper (table : CastTable) (test : α)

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
  | applied (family : Nat) (modes : List Variance)
  | slot (family index : Nat) (test : SlotTest Probe)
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
  def Probe.step (casts : CastTable) (argumentFits : CastTable → {p : Polarity} → MonoTy → Ty Empty p → Prop)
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
    | .tycon family .nil, probe => probe.acceptsHead casts (.nominal family)
    | .tycon family args, .applied expected modes => family = expected ∧ args.modes = modes
    | .tycon family args, .slot expected index test =>
        family = expected ∧ probeArgs casts argumentFits args index test
    | .arrow domain codomain, .call argument result =>
        argumentFits casts argument domain ∧ Probe.step casts argumentFits codomain result
    | _, _ => False

  @[simp] private def probeArgs (casts : CastTable)
      (argumentFits : CastTable → {p : Polarity} → MonoTy → Ty Empty p → Prop)
      {p : Polarity} : TyArgs Empty p → Nat → SlotTest Probe → Prop
    | .cov a _, 0, .output test => Probe.step casts argumentFits a test
    | .contra a _, 0, .input argument => argumentFits casts argument a
    | .inv lo hi _, 0, .lower table test =>
        match p with
        | .producer => ¬ Probe.step table argumentFits hi test
        | .demand => ¬ Probe.step table argumentFits lo test
    | .inv lo hi _, 0, .upper table test =>
        match p with
        | .producer => Probe.step table argumentFits lo test
        | .demand => Probe.step table argumentFits hi test
    | .cov _ rest, i+1, t | .contra _ rest, i+1, t | .inv _ _ rest, i+1, t
    | .unused rest, i+1, t => probeArgs casts argumentFits rest i t
    | _, _, _ => False

  private def probeFields (casts : CastTable) (argumentFits : CastTable → {p : Polarity} → MonoTy → Ty Empty p → Prop)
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
  | 0, _, type, probe => Probe.step casts (fun _ {_} _ _ => True) type probe
  | depth + 1, _, type, probe => Probe.step casts (fun table {_} argument domain =>
      ∀ test, holdsAt CastTable.empty depth domain test → holdsAt table depth argument test) type probe

/-- In the given cast table, the available type guarantees every pure
observation of the required type. -/
def Guarantees (casts : CastTable) {p q : Polarity}
    (available : Ty Empty p) (required : Ty Empty q) : Prop :=
  ∀ depth probe, Probe.holdsAt casts depth required probe → Probe.holdsAt casts depth available probe

/-!
## Admissible intervals

A lower bound must supply every observation of its upper bound, even in
nested arguments. Checking this independently of the consumer also excludes
empty intervals hidden under top or an unobserved field.
-/

mutual
  /-- Every invariant interval in a closed type is consistent. -/
  def Ty.Valid {p : Polarity} : Ty Empty p → Prop
    | .arrow a b => a.Valid ∧ b.Valid
    | .union a b => a.Valid ∧ b.Valid
    | .inter a b => a.Valid ∧ b.Valid
    | .record fields => fields.Valid
    | .tycon _ args => args.Valid
    | _ => True

  /-- Check both endpoints recursively and compare them without a boundary cast. -/
  def TyArgs.Valid {p : Polarity} : TyArgs Empty p → Prop
    | .nil => True
    | .cov a rest => a.Valid ∧ rest.Valid
    | .contra a rest => a.Valid ∧ rest.Valid
    | .inv lo hi rest =>
        lo.Valid ∧ hi.Valid ∧ (∀ table, Guarantees table lo hi) ∧ rest.Valid
    | .unused rest => rest.Valid

  /-- Check all written fields, including shadowed ones. -/
  def RecordTy.Valid {p : Polarity} : RecordTy Empty p → Prop
    | .nil => True
    | .cons _ a rest => a.Valid ∧ rest.Valid
end

/-- In the given cast table, a producer satisfies all observations of a demand.
The demand itself is read without casts, so an expected head requires its own
head observation even when casts out of that head are available. -/
def Accepts (casts : CastTable) (producer : MonoTy) (demand : Demand) : Prop :=
  producer.Valid ∧ demand.Valid ∧
  ∀ depth probe, Probe.holdsAt CastTable.empty depth demand probe →
    Probe.holdsAt casts depth producer probe

/-- In every cast table, the source accepts every demand the target accepts
in that same table. This producer weakening preserves subsequent checks
through subsumption. Interval comparison itself is producer to demand. -/
def Subtype (source target : MonoTy) : Prop :=
  source.Valid ∧ target.Valid ∧
  ∀ (casts : CastTable) (demand : Demand), Accepts casts target demand → Accepts casts source demand

/-- Combine constraints on a single shared argument. Validity checks both
original comparisons and both crosses through union and intersection. -/
def TyArgs.mergeInv {α : Type} {p : Polarity}
    (lo₁ lo₂ : Ty α .producer) (hi₁ hi₂ : Ty α .demand) (rest : TyArgs α p) : TyArgs α p :=
  .inv (.union lo₁ lo₂) (.inter hi₁ hi₂) rest

/-- Keep a shared name between its bounds as in §6.5. After substitution
the last summand and conjunct retain the two views of the same center. -/
def TyArgs.centered {α : Type} {p : Polarity} (name : α)
    (lo : Ty α .producer) (hi : Ty α .demand) (rest : TyArgs α p) : TyArgs α p :=
  mergeInv lo (.param name) hi (.param name) rest

/-- A finite constraint on a producer against either a producer or a demand. -/
inductive Bound (α : Type) where
  | subtype (source target : Ty α .producer)
  | accepts (source : Ty α .producer) (demand : Ty α .demand)
  | within (name : α) (lo : Ty α .producer) (hi : Ty α .demand)

/-- A rank-one result scheme with finitely many parameters and polar bounds.
Parameters that occur only in the bounds are hidden from the result type. -/
structure Scheme where
  parameters : Nat
  bounds : List (Bound (Fin parameters))
  body : Ty (Fin parameters) .producer

/-- One shared pair of polar views per quantified name. -/
abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

/-- Reading a bound variable may only forget guarantees of its input. -/
def Coherent {n : Nat} (assign : Assignment n) : Prop :=
  ∀ name, (assign .demand name).Valid ∧ (assign .producer name).Valid ∧
    ∀ casts, Guarantees casts (assign .demand name) (assign .producer name)

/-- Together with coherence, a named invariant argument must have agreeing views and satisfy every
interval attached to that name. The assignment is shared by the whole scheme. -/
def Assignment.Within {n : Nat} (assign : Assignment n) (name : Fin n)
    (lo : MonoTy) (hi : Demand) : Prop :=
  lo.Valid ∧ hi.Valid ∧ ∀ table,
    Guarantees table lo (assign .demand name) ∧
    Guarantees table (assign .producer name) (assign .demand name) ∧
    Guarantees table (assign .producer name) hi

/-- An instance uses one polarity-preserving assignment for the body and all
bounds. A parameter's demand view guarantees its producer view in every cast
table. Demand bounds are checked in the core's empty cast table. -/
def Scheme.Instance (scheme : Scheme) (type : MonoTy) : Prop :=
  type.Valid ∧ ∃ assign : Assignment scheme.parameters, Coherent assign ∧
    (∀ bound ∈ scheme.bounds, match bound with
      | .subtype source target => Subtype (source.subst assign) (target.subst assign)
      | .accepts source demand => Accepts CastTable.empty (source.subst assign) (demand.subst assign)
      | .within name lo hi => assign.Within name (lo.subst assign) (hi.subst assign)) ∧
    scheme.body.subst assign = type

/-- Annotation syntax in the pure core, with resolved nominal applications.
Each constructor can be used in either polarity. -/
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
  | applied (family : Nat) (args : List (Variance × AnnotationTy α))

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
    | .applied family args => .tycon family (annotationArgs p args)

  private def annotationArgs {α : Type} (p : Polarity) :
      List (Variance × AnnotationTy α) → TyArgs α p
    | [] => .nil
    | (.covariant, a) :: rest => .cov (a.toTy p) (annotationArgs p rest)
    | (.contravariant, a) :: rest => .contra (a.toTy p.flip) (annotationArgs p rest)
    | (.invariant, a) :: rest =>
        .inv (a.toTy .producer) (a.toTy .demand) (annotationArgs p rest)
    | (.unused, _) :: rest => .unused (annotationArgs p rest)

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

/-!
## Resolved declarations

The input supplies declaration-time variance. The family index and mode
spine identify the resolved constructor. Payloads and the result share the
same finite telescope. A nullary declaration uses the empty telescope.
-/

/-- A resolved enum, with payload annotations in tag and argument order. -/
structure EnumDecl where
  modes : List Variance
  constructors : List (List (AnnotationTy (Fin modes.length)))

/-- Apply the family to its formal parameters in declaration order. -/
def EnumDecl.result (decl : EnumDecl) (family : Nat) : AnnotationTy (Fin decl.modes.length) :=
  .applied family (List.ofFn fun i : Fin decl.modes.length => (decl.modes.get i, .param i))

/-- A constructor is a curried value. Each use instantiates the whole signature once. -/
def EnumDecl.signature (decl : EnumDecl) (family : Nat)
    (args : List (AnnotationTy (Fin decl.modes.length))) : Signature :=
  ⟨decl.modes.length, args.foldr AnnotationTy.arrow (decl.result family)⟩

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

/-!
## Opening a constructor

The declaration's result contains the two views of each formal parameter.
A widened slot retains those views inside its bounds. Only the bounds may
be stripped when matching the result against the scrutinee. In particular
the arm cannot choose a new witness merely compatible with the interval.
-/

/-- Match a closed argument spine against an instantiated constructor result.
For a centered interval, validity checks both bounds against that very center. -/
def TyArgs.Exposes : TyArgs Empty .producer → TyArgs Empty .producer → Prop
  | .nil, .nil => True
  | .cov a rest, .cov b more => a = b ∧ rest.Exposes more
  | .contra a rest, .contra b more => a = b ∧ rest.Exposes more
  | .unused rest, .unused more => rest.Exposes more
  | .inv lo hi rest, .inv pos neg more =>
      ((lo = pos ∧ hi = neg) ∨
        (∃ lower upper, lo = .union lower pos ∧ hi = .inter upper neg)) ∧
      rest.Exposes more
  | _, _ => False

/-- Open only the same resolved head, retaining the center of every invariant
slot. Coherence of the assignment supplies the reverse comparison of its views. -/
def Ty.Exposes (input result : MonoTy) : Prop :=
  input.Valid ∧ match input, result with
  | .tycon f args, .tycon g params => f = g ∧ args.Exposes params
  | _, _ => False

private def Pattern.binds (enums : List EnumDecl) (type : MonoTy) :
    Pattern → List MonoTy → Prop
  | .wildcard, types => types = []
  | .bind, types => types = [type]
  | .ctor family tag arity, types =>
      ∃ decl : EnumDecl, enums[family]? = some decl ∧
        ∃ args, decl.constructors[tag]? = some args ∧ args.length = arity ∧
          ∃ assign : Assignment decl.modes.length, Coherent assign ∧
            type.Exposes (((decl.result family).toTy .producer).subst assign) ∧
            types = args.map (fun arg => (arg.toTy .producer).subst assign) ∧
            ∀ t ∈ types, t.Valid

private def Pattern.isDefault : Pattern → Bool
  | .wildcard | .bind => true
  | .ctor _ _ _ => false

private def Pattern.hasTag (family tag : Nat) : Pattern → Bool
  | .ctor actualFamily actualTag _ => family == actualFamily && tag == actualTag
  | .wildcard | .bind => false

private def covered (enums : List EnumDecl) (type : MonoTy) (arms : List (Pattern × Expr)) :
    Prop :=
  (∃ arm ∈ arms, arm.1.isDefault = true) ∨
    ∃ family decl args, type = .tycon family args ∧ enums[family]? = some decl ∧
      args.modes = decl.modes ∧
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
    | lam {ctx input output body} : Ty.Valid input → LocalTyping enums (.parameter input :: ctx) body output →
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
    | ctor {ctx family tag decl args type} : enums[family]? = some decl →
        decl.constructors[tag]? = some args → (decl.signature family args).Instance type →
        LocalTyping enums ctx (.ctor family tag) type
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
    | parameter {p input} {type : Ty Empty p} : type.Valid → (∀ casts, Guarantees casts input type) →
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
  Each arm can independently widen to the result. A common invariant
  argument is required only when demanded by a consumer. Positional
  bindings are prepended in written order. -/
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
