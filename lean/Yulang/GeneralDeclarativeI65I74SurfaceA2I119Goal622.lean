import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Replay622

/-! Frozen target for C622/I-119. The reference rules are over authored
statements, not calls to the decoder, lowering, or checker's roster. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def ImpAt (f : File) (i : Nat) (d : Imp) : Prop := f[i]? = some (.impl d)

def UniqueRoleAt (f : File) (n : String) (r : Role) : Prop :=
  r.name = n ∧ ∃ i : Fin f.length, f[i.val]? = some (.role r) ∧
    ∀ j : Fin f.length,
      match f[j.val]? with
      | some (.role s) => s.name = n → j = i
      | _ => True

def UniqueEnumAt (f : File) (n tag : String) (i : Nat) : Prop :=
  f[i]? = some (.enum n tag) ∧ ∀ j : Fin f.length,
    match f[j.val]? with
    | some (.enum m _) => m = n → j.val = i
    | _ => True

def MethodEligible (f : File) (d : Imp) (m : String) : Prop :=
  ∃ r, UniqueRoleAt f d.role r ∧ r.method = m

def DeclaredSeat (f : File) (n : Need) (s : Seat) : Prop :=
  ∃ d, ImpAt f s.owner d ∧ s.atByte = rowOffset f s.owner ∧
    match n with
    | .root method =>
        MethodEligible f d method ∧ (s.hit = true ↔ ∃ v, d.head = .listVar v)
    | .child role item => d.role = role ∧ (s.hit = true ↔ d.head = .named item)
    | .next method item => MethodEligible f d method ∧ (s.hit = true ↔ d.head = .named item)

def OrderedExact (f : File) (n : Need) (ts : List Seat) : Prop :=
  ts.Pairwise (fun a b => a.owner < b.owner) ∧ ∀ s, s ∈ ts ↔ DeclaredSeat f n s

def Wins (f : File) (n : Need) (i : Nat) : Prop :=
  (∃ s, DeclaredSeat f n s ∧ s.owner = i ∧ s.hit = true) ∧
  ∀ s, DeclaredSeat f n s → s.hit = true → s.owner = i

def Reads (env : String → Option String) (value : Rhs) (asName : String) : Prop :=
  match value with
  | .named n => asName = n
  | .outVar v => env v = some asName

def OnlyBinding (f : File) (i : Nat) (s : String) : Prop :=
  ∀ j : Fin f.length, match f[j.val]? with
    | some (.call c) => c.binding = s → j.val = i
    | _ => True

def sourceDecl : Row → Bool
  | .call _ => false
  | _ => true

def names (ss : List String) : Bool := ss.all identifier

def Rhs.names : Rhs → Bool
  | .named s | .outVar s => identifier s

def Clause.lexical (w : Clause) : Bool :=
  names [w.binder,w.role,w.outName] && w.expectation.names

def Row.lexical : Row → Bool
  | .enum n t => names [n,t]
  | .role r => names ([r.name,r.method,r.returns] ++ r.assoc.toList)
  | .impl i =>
      let h := match i.head with | .named n | .listVar n => n
      let b := match i.body with
        | .string s => s.toList.all (fun c => c != '\"' && c != '\\' && c != '\n')
        | .ctor n t => names [n,t]
      names [i.role,i.method,h] && b && i.children.length ≤ 2 &&
        i.children.all Clause.lexical &&
        (i.output.elim true fun (n,r) => identifier n && r.names)
  | .call c =>
      (match c.receiver with
       | .singleton n t => names [n,t]
       | .bound n => identifier n) && names [c.binding,c.method]

/-- A lexical/top-level boundary, not a successful checker run. The
final two concrete call rows are preceded only by declarations. -/
def CanonicalSource (bytes : ByteArray) (f : File) (q : Nat) : Prop :=
  bytes = (sourceText f).toUTF8 ∧ 0 < q ∧ q+1 = f.length ∧
    f.all Row.lexical = true ∧ (f.take (q-1)).all sourceDecl = true ∧
    (∃ a b, f[q-1]? = some (.call a) ∧ f[q]? = some (.call b))

structure OriginalRelease where
  pCall : Call
  qCall : Call
  tokenName : String
  tokenTag : String
  item : Nat
  rootImpl : Imp
  leftImpl : Imp
  rightImpl : Imp
  nextImpl : Imp
  rootRole : Role
  leftRole : Role
  rightRole : Role
  nextRole : Role
  leftClause : Clause
  rightClause : Clause
  parameter : String
  out : String
  rhs : Rhs
  leftOut : Nat
  rightOut : Nat
  rootOut : Nat
  leftName : String
  rightName : String
  outName : String
  leftTag : String
  rightTag : String
  outTag : String
  nextText : String
  deriving DecidableEq, Repr

/-- Provenance from written method declarations, both independently
selected children, ordinary binder use, and a source output equality.
In particular an output-name test is performed after head election. -/
def AuthoredCompletedRelease622 (f : File) (q : Nat) (s : Claim)
    (x : OriginalRelease) : Prop :=
  s.producer = q-1 ∧ s.consumer = q ∧
  f[s.producer]? = some (.call x.pCall) ∧ f[q]? = some (.call x.qCall) ∧
  x.pCall.receiver = .singleton x.tokenName x.tokenTag ∧
  x.qCall.receiver = .bound x.pCall.binding ∧ OnlyBinding f s.producer x.pCall.binding ∧
  UniqueEnumAt f x.tokenName x.tokenTag x.item ∧
  Wins f (.root x.pCall.method) s.root ∧
  Wins f (.child x.leftClause.role x.tokenName) s.left ∧
  Wins f (.child x.rightClause.role x.tokenName) s.right ∧
  ImpAt f s.root x.rootImpl ∧ ImpAt f s.left x.leftImpl ∧ ImpAt f s.right x.rightImpl ∧
  x.rootImpl.head = .listVar x.parameter ∧
  x.rootImpl.children = [x.leftClause,x.rightClause] ∧
  x.leftClause.binder = x.parameter ∧ x.rightClause.binder = x.parameter ∧
  x.rootImpl.output = some (x.out,x.rhs) ∧
  UniqueRoleAt f x.rootImpl.role x.rootRole ∧ x.rootRole.assoc = some x.out ∧
  x.rootRole.returns = x.out ∧ x.rootImpl.method = x.rootRole.method ∧
  UniqueRoleAt f x.leftImpl.role x.leftRole ∧ UniqueRoleAt f x.rightImpl.role x.rightRole ∧
  x.leftRole.assoc = some x.leftClause.outName ∧ x.rightRole.assoc = some x.rightClause.outName ∧
  x.leftRole.returns = "str" ∧ x.rightRole.returns = "str" ∧
  x.leftImpl.method = x.leftRole.method ∧ x.rightImpl.method = x.rightRole.method ∧
  x.leftImpl.children = [] ∧ x.rightImpl.children = [] ∧
  x.leftImpl.output = some (x.leftClause.outName,.named x.leftName) ∧
  x.rightImpl.output = some (x.rightClause.outName,.named x.rightName) ∧
  UniqueEnumAt f x.leftName x.leftTag x.leftOut ∧ UniqueEnumAt f x.rightName x.rightTag x.rightOut ∧
  (∃ env : String → Option String,
      Reads env x.leftClause.expectation x.leftName ∧
      Reads env x.rightClause.expectation x.rightName ∧
      Reads env x.rhs x.outName ∧
      (∀ v, env v ≠ none →
        x.leftClause.expectation = .outVar v ∨ x.rightClause.expectation = .outVar v)) ∧
  UniqueEnumAt f x.outName x.outTag x.rootOut ∧ x.rootImpl.body = .ctor x.outName x.outTag

/-- The subsequent head belongs to the post-release enum, not the old
bound variable or a guessed matching implementation. -/
def OriginalAfterRead622 (f : File) (s : Claim) (x : OriginalRelease) : Prop :=
  Wins f (.next x.qCall.method x.outName) s.downstream ∧
  ImpAt f s.downstream x.nextImpl ∧
  UniqueRoleAt f x.nextImpl.role x.nextRole ∧
  x.nextRole.assoc = none ∧ x.nextRole.returns = "str" ∧
  x.nextImpl.method = x.nextRole.method ∧
  x.nextImpl.output = none ∧ x.nextImpl.children = [] ∧ x.nextImpl.body = .string x.nextText

def ExactReleaseWire622 (f : File) (s : Claim) (x : OriginalRelease) (w : Wire) : Prop :=
  OrderedExact f (.root x.pCall.method) w.rootTape ∧
  OrderedExact f (.child x.leftClause.role x.tokenName) w.leftTape ∧
  OrderedExact f (.child x.rightClause.role x.tokenName) w.rightTape ∧
  OrderedExact f (.next x.qCall.method x.outName) w.nextTape ∧
  let a := I118.address f.length s.root .parent
  let i : Issuer := ⟨s.producer,s.root⟩
  w.writes = [⟨I118.address f.length s.root .first,whereSite f s.root x.rootImpl false x.leftClause,x.leftOut⟩,
    ⟨I118.address f.length s.root .second,whereSite f s.root x.rootImpl true x.rightClause,x.rightOut⟩,
    ⟨a,outputSite f s.root x.rootImpl x.out x.rhs,x.rootOut⟩] ∧
  w.issuer = i ∧ w.complete = true ∧
  w.grant = ⟨i,a,useSite f s.consumer x.qCall x.pCall.binding,1⟩ ∧
  w.beforeHead = none ∧ w.afterHead = x.rootOut ∧
  w.bindingEq = ⟨a,SurfaceA1Goal570.receiverType s.consumer,.equal⟩ ∧
  w.actualTypes =
    [(SurfaceA1Goal570.receiverType s.producer,.singletonList x.item),
     (SurfaceA1Goal570.itemType s.producer,.nominal x.item),
     (SurfaceA1Goal570.receiverType s.consumer,.nominal x.rootOut)] ∧
  w.affiliation = [(SurfaceA1Goal570.receiverType s.producer,SurfaceA1Goal570.itemType s.producer)] ∧
  w.returnPaths = []

/-- Fixed I-119 bidirectionality: only bytes and occurrence enter
the verifier; reports are compared as claims. -/
def ScopedCanonicalSingleReleaseI119 : Prop :=
  ∀ bytes q,
    (∀ f, CanonicalSource bytes f q → ∀ claim x,
      AuthoredCompletedRelease622 f q claim x → OriginalAfterRead622 f claim x →
      ∃ w, ExactReleaseWire622 f claim x w ∧ checkOriginal bytes q claim w = true) ∧
    (∀ claim w, checkOriginal bytes q claim w = true →
      ∃ f x, CanonicalSource bytes f q ∧ AuthoredCompletedRelease622 f q claim x ∧
        OriginalAfterRead622 f claim x ∧ ExactReleaseWire622 f claim x w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
