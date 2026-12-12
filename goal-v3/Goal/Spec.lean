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

/-!
# Fourth obligation (v3 draft)

The preceding module is the frozen v2 specification. The target below has
only nonrecursive, monomorphic blocks. A block introduces its slots in list
order, all at once. Its right-hand sides see exactly the outer context.

## Ground constructor occurrences

Even a partially applied constructor carries its complete ground arguments.
The declaration lookup checks those arguments, never choosing new ones.
The same lookup serves both construction and pattern matching.
-/

namespace Yulang.Goal

/-- A resolved tag with both closed views of each actual argument. -/
structure GroundTag where
  family : Nat
  tag : Nat
  arity : Nat
  actual : Assignment arity

/-- Read the curried producer, the pattern payloads and the result at the
arguments already recorded in the occurrence. Only the views used by the
corresponding v2 rule need to be valid. -/
inductive GroundTag.Lookup (enums : List EnumDecl) :
    GroundTag → MonoTy → List MonoTy → MonoTy → Prop where
  | decl {family tag : Nat} {d : EnumDecl} {payload}
      {a : Assignment d.modes.length} :
      enums[family]? = some d → d.constructors[tag]? = some payload → Coherent a →
      GroundTag.Lookup enums ⟨family, tag, d.modes.length, a⟩
        (((payload.foldr AnnotationTy.arrow (d.result family)).toTy .producer).subst a)
        (payload.map fun t => (t.toTy .producer).subst a)
        (((d.result family).toTy .producer).subst a)

/-- A flat pattern remembers the ground arguments used to open its tag. -/
inductive MonoPattern where
  | wildcard
  | bind
  | ctor (head : GroundTag) (slots : Nat)

/-- Forget just the ground arguments, retaining the source payload count. -/
def MonoPattern.erase : MonoPattern → Pattern
  | .wildcard => .wildcard
  | .bind => .bind
  | .ctor c n => .ctor c.family c.tag n

/-- Number of local slots in an arm, including wildcard payload positions. -/
def MonoPattern.width : MonoPattern → Nat
  | .wildcard => 0
  | .bind => 1
  | .ctor _ n => n

/-- The payload types must come from the very center exposed by the scrutinee. -/
def MonoPattern.Binds (enums : List EnumDecl) (input : MonoTy) :
    MonoPattern → List MonoTy → Prop
  | .wildcard, locals => locals = []
  | .bind, locals => locals = [input]
  | .ctor c n, locals =>
      locals.length = n ∧ ∃ fn result, GroundTag.Lookup enums c fn locals result ∧
        input.Exposes result ∧ ∀ t ∈ locals, t.Valid

/-- A monomorphic expression. Each let slot fixes a closed producer type.
Index zero names the first slot of the innermost block. -/
inductive MonoExpr where
  -- A hypothetical check used only in RhsScheme. Copy has no such constructor.
  | probe (type : MonoTy) (rhs body : MonoExpr)
  | var (index : Nat)
  | lit (value : Literal)
  | lam (body : MonoExpr)
  | app (fn arg : MonoExpr)
  | letE (copies : List (MonoTy × MonoExpr)) (body : MonoExpr)
  | record (fields : List (Nat × MonoExpr))
  | field (source : MonoExpr) (label : Nat)
  | ctor (head : GroundTag)
  | caseE (scrutinee : MonoExpr) (arms : List (MonoPattern × MonoExpr))

/-!
## Monomorphic typing

Every local slot is either a closed producer or a lambda's closed input
demand. The v2 observations, validity checks and weakening still apply.
No rule stores an expression for later rechecking.
-/

/-- Ground entries for ordinary bindings and lambda parameters. -/
inductive MonoBinding where
  | value (type : MonoTy)
  | parameter (input : Demand)

private def monoCovered (enums : List EnumDecl) (input : MonoTy)
    (arms : List (MonoPattern × MonoExpr)) : Prop :=
  -- v2 coverage inspects only patterns.
  covered enums input (arms.map fun arm => (arm.1.erase, .lit .unit))

mutual
  /-- Type a target expression under fixed enum declarations and ground locals. -/
  inductive MonoLocal (enums : List EnumDecl) :
      List MonoBinding → MonoExpr → {p : Polarity} → Ty Empty p → Prop where
    | probe {ctx rhs body t p} {u : Ty Empty p} :
        MonoLocal enums ctx rhs t → MonoLocal enums ctx body u →
        MonoLocal enums ctx (.probe t rhs body) u
    | var {ctx i t} : ctx[i]? = some (MonoBinding.value t) →
        MonoLocal enums ctx (.var i) t
    | parameter {ctx i d p} {t : Ty Empty p} :
        ctx[i]? = some (MonoBinding.parameter d) → t.Valid →
        (∀ c, Guarantees c d t) → MonoLocal enums ctx (.var i) t
    | lit {ctx v} : MonoLocal enums ctx (.lit v) (Literal.type v)
    | lam {ctx d t body} : Ty.Valid d →
        MonoLocal enums (.parameter d :: ctx) body t →
        MonoLocal enums ctx (.lam body) (Ty.arrow (p := .producer) d t)
    | app {ctx fn arg} {d : Demand} {t : MonoTy} :
        MonoLocal enums ctx fn (Ty.arrow (p := .producer) d t) →
        MonoLocal enums ctx arg d → MonoLocal enums ctx (.app fn arg) t
    | letE {ctx body p} {copies : List (MonoTy × MonoExpr)} {t : Ty Empty p} :
        copies ≠ [] →
        (∀ b ∈ copies, MonoLocal enums ctx b.2 b.1) →
        MonoLocal enums (copies.map (fun b => MonoBinding.value b.1) ++ ctx) body t →
        MonoLocal enums ctx (.letE copies body) t
    | record {ctx fields ts} : MonoFields enums ctx fields ts →
        MonoLocal enums ctx (.record fields) (.record ts)
    | field {ctx e label t} :
        MonoLocal enums ctx e (.record (.cons label t .nil)) →
        MonoLocal enums ctx (.field e label) t
    | ctor {ctx c t payload result} : GroundTag.Lookup enums c t payload result →
        t.Valid → MonoLocal enums ctx (.ctor c) t
    | caseE {ctx scrutinee input arms output} :
        MonoLocal enums ctx scrutinee input → arms ≠ [] →
        monoCovered enums input arms → MonoArms enums ctx input arms output →
        MonoLocal enums ctx (.caseE scrutinee arms) output
    | subsume {ctx e t u} : MonoLocal enums ctx e t → Subtype t u →
        MonoLocal enums ctx e u
    | check {ctx e t d} : MonoLocal enums ctx e t → Accepts CastTable.empty t d →
        MonoLocal enums ctx e d

  /-- Type every written field in order, including shadowed fields. -/
  inductive MonoFields (enums : List EnumDecl) :
      List MonoBinding → List (Nat × MonoExpr) → RecordTy Empty .producer → Prop where
    | nil {ctx} : MonoFields enums ctx [] .nil
    | cons {ctx e t fields ts label} : MonoLocal enums ctx e t →
        MonoFields enums ctx fields ts →
        MonoFields enums ctx ((label, e) :: fields) (.cons label t ts)

  /-- All arms use the same input and may widen independently to the output. -/
  inductive MonoArms (enums : List EnumDecl) :
      List MonoBinding → MonoTy → List (MonoPattern × MonoExpr) → MonoTy → Prop where
    | nil {ctx input t} : MonoArms enums ctx input [] t
    | cons {ctx input pat locals body arms t} : MonoPattern.Binds enums input pat locals →
        MonoLocal enums (locals.map MonoBinding.value ++ ctx) body t →
        MonoArms enums ctx input arms t →
        MonoArms enums ctx input ((pat, body) :: arms) t
end

/-- A closed target has a ground producer type under the original enum table. -/
def MonoTyping (enums : List EnumDecl) (e : MonoExpr) (t : MonoTy) : Prop :=
  MonoLocal enums [] e t

/-!
## Faithfulness

A map $ρ$ lists one source index per target slot. A lambda or a pattern
adds the same slots to both scopes. A let adds one source slot and as many
target slots as there are copies. Checking each right-hand side under the
old map excludes both self-reference and capture by a sibling.
-/

/-- A free occurrence of index i, counted in the context outside the expression. -/
inductive Uses : Nat → MonoExpr → Prop where
  | var {i} : Uses i (.var i)
  | lam {i body} : Uses (i + 1) body → Uses i (.lam body)
  | fn {i f a} : Uses i f → Uses i (.app f a)
  | arg {i f a} : Uses i a → Uses i (.app f a)
  | rhs {i t e bs body} : (t, e) ∈ bs → Uses i e → Uses i (.letE bs body)
  | body {i bs body} : Uses (i + List.length bs) body → Uses i (.letE bs body)
  | record {i label e fields} : (label, e) ∈ fields → Uses i e → Uses i (.record fields)
  | field {i e label} : Uses i e → Uses i (.field e label)
  | scrutinee {i e arms} : Uses i e → Uses i (.caseE e arms)
  | arm {i e arms body} {pat : MonoPattern} : (pat, body) ∈ arms →
      Uses (i + pat.width) body → Uses i (.caseE e arms)

/-- Keep a single binding even if unused. Multiple copies require a value,
pairwise inequivalent producer types and an occurrence of every copy.
The type of a use is the slot type before any weakening or demand check. -/
def CopyBlock (rhs : Expr) (bs : List (MonoTy × MonoExpr)) (body : MonoExpr) : Prop :=
  bs.length = 1 ∨
    (rhs.isValue = true ∧ 2 ≤ bs.length ∧
      bs.Pairwise (fun a b => ¬ (Subtype a.1 b.1 ∧ Subtype b.1 a.1)) ∧
      ∀ i, i < bs.length → Uses i body)

/-- Extend a target-to-source map by n unchanged binders. -/
def liftSlots (n : Nat) (ρ : List Nat) : List Nat :=
  List.range n ++ ρ.map (· + n)

/-- Each new target slot denotes the one new source let. -/
def copySlots (n : Nat) (ρ : List Nat) : List Nat :=
  List.replicate n 0 ++ ρ.map Nat.succ

mutual
  /-- The target preserves all source syntax except ground decorations and
  duplication of value bindings. Every reference resolves to its own source. -/
  inductive Copy : List Nat → Expr → MonoExpr → Prop where
    | var {ρ i j} : ρ[j]? = some i → Copy ρ (.var i) (.var j)
    | lit {ρ v} : Copy ρ (.lit v) (.lit v)
    | lam {ρ e out} : Copy (liftSlots 1 ρ) e out → Copy ρ (.lam e) (.lam out)
    | app {ρ f a g b} : Copy ρ f g → Copy ρ a b → Copy ρ (.app f a) (.app g b)
    | letE {ρ rhs body bs out} : CopyBlock rhs bs out →
        (∀ b ∈ bs, Copy ρ rhs b.2) →
        Copy (copySlots bs.length ρ) body out →
        Copy ρ (.letE rhs body) (.letE bs out)
    | record {ρ fs gs} : CopyFields ρ fs gs → Copy ρ (.record fs) (.record gs)
    | field {ρ e out l} : Copy ρ e out → Copy ρ (.field e l) (.field out l)
    | ctor {ρ} {c : GroundTag} : Copy ρ (.ctor c.family c.tag) (.ctor c)
    | caseE {ρ e out arms targets} : Copy ρ e out → CopyArms ρ arms targets →
        Copy ρ (.caseE e arms) (.caseE out targets)

  /-- Preserve field order, labels and multiplicity. -/
  inductive CopyFields : List Nat → List (Nat × Expr) → List (Nat × MonoExpr) → Prop where
    | nil {ρ} : CopyFields ρ [] []
    | cons {ρ e out fs gs l} : Copy ρ e out → CopyFields ρ fs gs →
        CopyFields ρ ((l, e) :: fs) ((l, out) :: gs)

  /-- Preserve arm order and patterns, lifting through exactly the payload slots. -/
  inductive CopyArms :
      List Nat → List (Pattern × Expr) → List (MonoPattern × MonoExpr) → Prop where
    | nil {ρ} : CopyArms ρ [] []
    | cons {ρ e out arms targets} {pat : MonoPattern} :
        Copy (liftSlots pat.width ρ) e out → CopyArms ρ arms targets →
        CopyArms ρ ((pat.erase, e) :: arms) ((pat, out) :: targets)
end

/-!
## Precision at one occurrence

Vary the ground substitution before subsumption. Keep the other occurrences
(even reads of this same slot) and the other annotations fixed. Project this
set of solutions to each name. Bottom is feasible exactly when the use
imposes no effective lower bound. Dually, top tests for an upper bound.
Compare both views, since coherence alone permits forgetting an input.
-/

/-- The v2 instance conditions with the particular substitution exposed. -/
def Scheme.Allows (s : Scheme) (a : Assignment s.parameters) : Prop :=
  (s.body.subst a).Valid ∧ Coherent a ∧
  ∀ b ∈ s.bounds, match b with
    | .subtype x y => Subtype (x.subst a) (y.subst a)
    | .accepts x y => Accepts CastTable.empty (x.subst a) (y.subst a)
    | .within i x y => a.Within i (x.subst a) (y.subst a)

/-- Compare the output by producer weakening and the input by inclusion of
its observations. Smaller inputs impose stronger requirements. -/
def Below {n : Nat} (i : Fin n) (a b : Assignment n) : Prop :=
  Subtype (a .producer i) (b .producer i) ∧
  ∀ c, Guarantees c (a .demand i) (b .demand i)

/-- Choose the least feasible pair when there is inflow, otherwise the
greatest when demanded. With neither constraint every feasible pair works. -/
def Extreme {n : Nat} (fits : Assignment n → Prop) (a : Assignment n) : Prop :=
  fits a ∧ ∀ i,
    ((¬ ∃ b, fits b ∧ b .producer i = .never) → ∀ b, fits b → Below i a b) ∧
    ((∃ b, fits b ∧ b .producer i = .never) →
      (¬ ∃ b, fits b ∧ b .demand i = .any) → ∀ b, fits b → Below i b a)

/-- A slot fixes one instance before all its uses. The same assignment
must be extreme separately at every occurrence routed to this slot. -/
structure Specialization where
  scheme : Scheme
  actual : Assignment scheme.parameters

/-- The complete ground type installed at a slot. -/
def Specialization.type (x : Specialization) : MonoTy := x.scheme.body.subst x.actual

/-- Substitute at just the distinguished reference. The last local is fresh
because the output is closed. Its index increases under every binder. -/
def Specialization.Precise (x : Specialization) (enums : List EnumDecl)
    (trial : MonoExpr) : Prop :=
  Extreme (fun a => x.scheme.Allows a ∧
    ∃ t : MonoTy, MonoLocal enums [.value (x.scheme.body.subst a)] trial t) x.actual

/-- For a closed binding use the actual inference result. In a nonempty
scope, v2 signatures cannot express arbitrary ground captures. Require a
sound, principal local scheme for the alternative typings of this RHS
in its enclosing program. The test also checks the original program. -/
def RhsScheme (infer : Env → Expr → Except InferError Scheme)
    (enums : List EnumDecl) (closed : Bool) (rhs : Expr) (out : MonoExpr)
    (program : MonoExpr → MonoExpr) (block : MonoExpr) (s : Scheme) : Prop :=
  if closed then infer ⟨[], enums⟩ rhs = .ok s
  else
    let possible := fun t => ∃ u, MonoTyping enums (program (.probe t out block)) u
    (∀ t, s.Instance t → possible t) ∧
    ∀ t, possible t → ∃ v, s.Instance v ∧ Subtype v t

/-- A scope has an entry for every target slot. Only value lets specialize. -/
abbrev Scope := List (Option Specialization)

/-- Relate each annotation to exactly one scope entry in order. -/
inductive Aligned (R : MonoTy × MonoExpr → Option Specialization → Prop) :
    List (MonoTy × MonoExpr) → Scope → Prop where
  | nil : Aligned R [] []
  | cons {b x bs xs} : R b x → Aligned R bs xs → Aligned R (b :: bs) (x :: xs)

/-- Fix the instance once per value slot, including a retained unused slot.
Computed lets, lambda parameters and pattern slots have no quantifiers. -/
def Slots (infer : Env → Expr → Except InferError Scheme) (enums : List EnumDecl)
    (closed : Bool) (rhs : Expr) (program : MonoExpr → MonoExpr) (block : MonoExpr)
    (bs : List (MonoTy × MonoExpr)) (slots : Scope) : Prop :=
  Aligned (fun b slot =>
    if rhs.isValue then
      ∃ x : Specialization, slot = some x ∧ x.type = b.1 ∧
        x.scheme.Allows x.actual ∧ RhsScheme infer enums closed rhs b.2 program block x.scheme
    else slot = none) bs slots

/-!
The context $K$ plugs an expression back into the entire output. Thus a
demand outside a block can constrain a reference inside it. Traversing lists
by prefix and suffix distinguishes even two textually identical occurrences.
No inference trace is part of the input or output.
-/

mutual
  /-- Check the focused variable against its slot or visit every child. -/
  inductive PreciseAt (I : Env → Expr → Except InferError Scheme) (E : List EnumDecl) :
      Scope → (MonoExpr → MonoExpr) → Expr → MonoExpr → Prop where
    | var {Γ K i j} :
        (∀ x, Γ[j]? = some (some x) → x.Precise E (K (.var Γ.length))) →
        PreciseAt I E Γ K (.var i) (.var j)
    | lit {Γ K v} : PreciseAt I E Γ K (.lit v) (.lit v)
    | ctor {Γ K} {c : GroundTag} : PreciseAt I E Γ K (.ctor c.family c.tag) (.ctor c)
    | lam {Γ K e b} : PreciseAt I E (none :: Γ) (fun z => K (.lam z)) e b →
        PreciseAt I E Γ K (.lam e) (.lam b)
    | app {Γ K f a g b} :
        PreciseAt I E Γ (fun z => K (.app z b)) f g →
        PreciseAt I E Γ (fun z => K (.app g z)) a b →
        PreciseAt I E Γ K (.app f a) (.app g b)
    | letE {Γ K r e bs b slots} :
        Slots I E Γ.isEmpty r K (.letE bs b) bs slots →
        PreciseCopies I E Γ (fun zs => K (.letE zs b)) r bs →
        PreciseAt I E (slots ++ Γ) (fun z => K (.letE bs z)) e b →
        PreciseAt I E Γ K (.letE r e) (.letE bs b)
    | record {Γ K fs gs} :
        PreciseFields I E Γ (fun zs => K (.record zs)) fs gs →
        PreciseAt I E Γ K (.record fs) (.record gs)
    | field {Γ K e b l} : PreciseAt I E Γ (fun z => K (.field z l)) e b →
        PreciseAt I E Γ K (.field e l) (.field b l)
    | caseE {Γ K e b as bs} :
        PreciseAt I E Γ (fun z => K (.caseE z bs)) e b →
        PreciseArms I E Γ (fun zs => K (.caseE b zs)) as bs →
        PreciseAt I E Γ K (.caseE e as) (.caseE b bs)

  /-- All copies see the old scope. Retain their annotations in trials. -/
  inductive PreciseCopies (I : Env → Expr → Except InferError Scheme) (E : List EnumDecl) :
      Scope → (List (MonoTy × MonoExpr) → MonoExpr) → Expr → List (MonoTy × MonoExpr) → Prop where
    | nil {Γ K r} : PreciseCopies I E Γ K r []
    | cons {Γ K r t b bs} :
        PreciseAt I E Γ (fun z => K ((t, z) :: bs)) r b →
        PreciseCopies I E Γ (fun zs => K ((t, b) :: zs)) r bs →
        PreciseCopies I E Γ K r ((t, b) :: bs)

  /-- Focus one field at a time in written order. -/
  inductive PreciseFields (I : Env → Expr → Except InferError Scheme) (E : List EnumDecl) :
      Scope → (List (Nat × MonoExpr) → MonoExpr) →
      List (Nat × Expr) → List (Nat × MonoExpr) → Prop where
    | nil {Γ K} : PreciseFields I E Γ K [] []
    | cons {Γ K l e b fs gs} :
        PreciseAt I E Γ (fun z => K ((l, z) :: gs)) e b →
        PreciseFields I E Γ (fun zs => K ((l, b) :: zs)) fs gs →
        PreciseFields I E Γ K ((l, e) :: fs) ((l, b) :: gs)

  /-- Account for all payload slots when focusing an arm. -/
  inductive PreciseArms (I : Env → Expr → Except InferError Scheme) (E : List EnumDecl) :
      Scope → (List (MonoPattern × MonoExpr) → MonoExpr) →
      List (Pattern × Expr) → List (MonoPattern × MonoExpr) → Prop where
    | nil {Γ K} : PreciseArms I E Γ K [] []
    | cons {Γ K e b as bs} {p : MonoPattern} :
        PreciseAt I E (List.replicate p.width none ++ Γ) (fun z => K ((p, z) :: bs)) e b →
        PreciseArms I E Γ (fun zs => K ((p, b) :: zs)) as bs →
        PreciseArms I E Γ K ((p.erase, e) :: as) ((p, b) :: bs)
end

/-- Every value copy is a ground instance selected by its individual uses. -/
def Precision (I : Env → Expr → Except InferError Scheme) (E : List EnumDecl)
    (e : Expr) (out : MonoExpr) : Prop :=
  PreciseAt I E [] id e out

/-- For every success with no external term bindings, the actual output is
a faithful, use-precise closed copy typable at some ground type. The result scheme places
no constraint on that type. The enum declarations are fixed by the input. -/
def Mono (infer : Env → Expr → Except InferError Scheme)
    (monomorphize : Env → Expr → MonoExpr) : Prop :=
  ∀ (enums : List EnumDecl) (e : Expr) (s : Scheme),
    infer ⟨[], enums⟩ e = .ok s →
      let out := monomorphize ⟨[], enums⟩ e
      Copy [] e out ∧ Precision infer enums e out ∧ ∃ t : MonoTy, MonoTyping enums out t

end Yulang.Goal
