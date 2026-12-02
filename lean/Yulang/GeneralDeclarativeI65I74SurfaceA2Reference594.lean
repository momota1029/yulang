import Yulang.GeneralDeclarativeI65I74SurfaceA2Syntax594

/-! The independent source relation is factored into ordinary-head
election and subsequent named-output evaluation. It is not a checked
table, raw solver trace, or executable acceptance rule. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594

open SurfaceA1Goal570 (Span Located Head Operand)

structure Entry where
  ordinal : Nat
  source : Nat
  span : Span
  declaration : Impl
  deriving DecidableEq, Repr

def registry (f : File) : List Entry :=
  ((f.rows.zipIdx.filterMap fun (s,i) =>
    match s.value with | .impl d => some (i,s.span,d) | _ => none).zipIdx).map
    fun ((i,s,d),j) => ⟨j,i,s,d⟩

def roleAtName (f : File) (name : String) : Option Nat :=
  (f.rows.zipIdx.find? fun (x,_) =>
    match x.value with | .role r => r.name == name | _ => false).map Prod.snd

def rootRoles (f : File) (m : String) : List (Nat × Role) :=
  f.rows.zipIdx.filterMap fun (x,n) =>
    match x.value with
    | .role r => if r.method == m then some (n,r) else none
    | _ => none

def enumAtName (f : File) (name : String) : Option Nat :=
  (f.rows.zipIdx.find? fun (x,_) =>
    match x.value with | .enum n _ => n == name | _ => false).map Prod.snd

def isListHead : Head → Bool
  | .list _ => true
  | .named _ => false

def rootSeats (f : File) (role : String) : List (Nat × Bool) :=
  (registry f).filterMap (fun a => if a.declaration.role == role
    then some (a.ordinal,isListHead a.declaration.head) else none)

def rigidSeats (f : File) (role name : String) : List (Nat × Bool) :=
  (registry f).filterMap (fun a => if a.declaration.role == role
    then some (a.ordinal,a.declaration.head == .named name) else none)

structure Pick where
  root : Entry
  child : Option Entry
  deriving DecidableEq, Repr

/-- Shape and visible ordinary head only. In particular this does not
read the equations or result names inside a head match. A recursive
where child does not enter the positive arm in this reference. -/
def headPick (f : File) (c : Call) : Option Pick := do
  let [(_,role)] := rootRoles f c.method | none
  let [r] := (registry f).filter (fun a => a.declaration.role == role.name &&
    isListHead a.declaration.head) | none
  match r.declaration.whereClause with
  | none => some ⟨r,none⟩
  | some w =>
    match c.operand with
    | .recCall .. => none
    | .variant n _ =>
      let [leaf] := (registry f).filter (fun a => a.declaration.role == w.role &&
        a.declaration.head == .named n) | none
      some ⟨r,some leaf⟩

def HeadSelected (f : File) (c : Call) (s : Pick) : Prop := headPick f c = some s

def outputRhsSpan (d : Impl) (s : Span) (o : Output) : Span :=
  spanAt s (implLead d ++ implWherePrefix d ++ "type " ++ o.name ++ " = ") o.rhs.spell

def whereOutputSpan (d : Impl) (s : Span) (w : Where) : Span :=
  spanAt s (implLead d ++ "where '" ++ w.inputBinder ++ ": " ++ w.role ++ "(" ++
    w.outName ++ " = ") w.expected.spell

structure WrittenOutput where
  writer : Nat
  ordinal : Nat
  field : String
  rhsSite : Span
  chosenValue : String
  deriving DecidableEq, Repr

structure CompletedWhere where
  parent : Nat
  leaf : Nat
  clause : Span
  equationSite : Span
  field : String
  expected : TypePiece
  value : String
  deriving DecidableEq, Repr

/-- A permission to use one completed output as support, not an extra
role/input call. The finite event order carries its precondition. -/
structure Release where
  root : Nat
  child : Nat
  outName : String
  outputSite : Span
  value : String
  deriving DecidableEq, Repr

inductive Step where
  | selected (source ordinal : Nat)
  | write (w : WrittenOutput)
  | settled (w : CompletedWhere)
  | release (r : Release)
  deriving DecidableEq, Repr

structure After where
  writes : List WrittenOutput
  whereDone : Option CompletedWhere
  grant : Option Release
  steps : List Step
  deriving DecidableEq, Repr

def pickStamp (e : Entry) : Step := .selected e.source e.ordinal

def authoredWrite (e : Entry) (o : Output) (value : String) : WrittenOutput :=
  ⟨e.source,e.ordinal,o.name,outputRhsSpan e.declaration e.span o,value⟩

def writtenClosed : TypePiece → Option String
  | .named n => some n
  | .outVar _ => none

def outputAfterWhere (o : Output) (w : Where) (value : String) : Option String :=
  match o.rhs with
  | .named n => some n
  | .outVar b => if w.expected == .outVar b then some value else none

inductive Outcome where
  | noPositiveTrace
  | incompleteAfterPick (s : Pick)
  | outputMismatch (s : Pick) (written expected : String)
  | accepted (s : Pick) (after : After)
  deriving DecidableEq, Repr

def rootDirect (s : Pick) : Outcome :=
  match s.root.declaration.output with
  | none => .accepted s ⟨[],none,none,[pickStamp s.root]⟩
  | some o =>
    match writtenClosed o.rhs with
    | none => .incompleteAfterPick s
    | some value =>
      let w := authoredWrite s.root o value
      .accepted s ⟨[w],none,none,[pickStamp s.root,.write w]⟩

def afterOneChild (s : Pick) (leaf : Entry) (req : Where)
    (out : Output) (leafOut : Output) (val : String) : Outcome :=
  match req.expected with
  | .named n =>
    if n != val then .outputMismatch s val n
    else finishChild val
  | .outVar _ => finishChild val
where
  finishChild (val : String) : Outcome :=
    match outputAfterWhere out req val with
    | none => .incompleteAfterPick s
    | some parentValue =>
      let x := authoredWrite leaf leafOut val
      let y := authoredWrite s.root out parentValue
      let cl := spanAt s.root.span (implLead s.root.declaration) (whereText req)
      let e := whereOutputSpan s.root.declaration s.root.span req
      let done : CompletedWhere := ⟨s.root.source,leaf.source,cl,e,req.outName,req.expected,val⟩
      let grant : Release := ⟨s.root.source,leaf.source,out.name,y.rhsSite,parentValue⟩
      .accepted s ⟨[x,y],some done,some grant,
        [pickStamp s.root,pickStamp leaf,.write x,.settled done,.write y,.release grant]⟩

def afterPick (s : Pick) : Outcome :=
  match s.child,s.root.declaration.whereClause with
  | none,none => rootDirect s
  | some child,some w =>
    match s.root.declaration.output,child.declaration.output with
    | some parentOut,some childOut =>
      match writtenClosed childOut.rhs with
      | some val => afterOneChild s child w parentOut childOut val
      | none => .incompleteAfterPick s
    | _,_ => .incompleteAfterPick s
  | _,_ => .incompleteAfterPick s

def reference (f : File) (c : Call) : Outcome :=
  match headPick f c with | some p => afterPick p | none => .noPositiveTrace

def SourceAccepted (f : File) (c : Call) (p : Pick) (a : After) : Prop :=
  reference f c = .accepted p a
instance (f : File) (c : Call) (p : Pick) (a : After) : Decidable (SourceAccepted f c p a) := by
  unfold SourceAccepted
  infer_instance

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
