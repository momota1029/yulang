import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Source622
import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Physical620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

structure Seat where
  owner : Nat
  atByte : Nat
  hit : Bool
  deriving DecidableEq, Repr

inductive Need where
  | root (method : String)
  | child (role item : String)
  | next (method item : String)
  deriving DecidableEq, Repr

def roleOf (f : File) (s : String) : Option Role :=
  match f.filterMap (fun
    | .role r => if r.name == s then some r else none
    | _ => none) with
  | [r] => some r
  | _ => none

def scanSeat (f : File) (n : Need) (i : Nat) : Option Seat := do
  let .impl d ← f[i]? | none
  let hit ← match n with
  | .root name => do
      let r ← roleOf f d.role
      if r.method != name then none else
        some (match d.head with | .listVar _ => true | _ => false)
  | .child name item =>
      if d.role != name then none else some (d.head == .named item)
  | .next name item => do
      let r ← roleOf f d.role
      if r.method != name then none else some (d.head == .named item)
  return ⟨i,rowOffset f i,hit⟩

def roster (f : File) (n : Need) : List Seat :=
  (List.range f.length).filterMap (scanSeat f n)

def selected (xs : List Seat) : Option Nat :=
  match xs.filter Seat.hit with
  | [x] => some x.owner
  | _ => none

def enumOf (f : File) (s : String) : Option (Nat × String) :=
  match (List.range f.length).filterMap (fun (i : Nat) =>
    match f[i]? with
    | some (Row.enum n tag) => if n == s then some (i,tag) else none
    | _ => none) with
  | [r] => some r
  | _ => none

structure Claim where
  producer : Nat
  consumer : Nat
  root : Nat
  left : Nat
  right : Nat
  downstream : Nat
  deriving DecidableEq, Repr

structure Site where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Issuer where
  call : Nat
  owner : Nat
  deriving DecidableEq, Repr

structure Write where
  address : Nat
  origin : Site
  value : Nat
  deriving DecidableEq, Repr

structure Grant where
  issuer : Issuer
  address : Nat
  useSite : Site
  phase : Nat
  deriving DecidableEq, Repr

inductive EvidenceKind where
  | equal | lower | upper
  deriving DecidableEq, Repr

structure Equation where
  left : Nat
  right : Nat
  kind : EvidenceKind
  deriving DecidableEq, Repr

structure Wire where
  rootTape : List Seat
  leftTape : List Seat
  rightTape : List Seat
  nextTape : List Seat
  writes : List Write
  issuer : Issuer
  complete : Bool
  grant : Grant
  beforeHead : Option Nat
  afterHead : Nat
  bindingEq : Equation
  actualTypes : List (Nat × I118.Ground)
  affiliation : List (Nat × Nat)
  returnPaths : List (Nat × List Nat)
  deriving DecidableEq, Repr

def noConflictingBinder (f : File) (p : Nat) (x : String) : Bool :=
  (List.range f.length).all fun i =>
    match f[i]? with
    | some (.call c) => c.binding != x || i == p
    | _ => true

def whereSite (f : File) (i : Nat) (d : Imp) (later : Bool) (c : Clause) : Site :=
  let lo := rowOffset f i + ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":\n").utf8ByteSize +
    (if later then ((d.children.take 1).map (fun w => w.emit.utf8ByteSize + 1)).sum else 0)
  ⟨lo,lo+c.emit.utf8ByteSize⟩

def outputSite (f : File) (i : Nat) (d : Imp) (out : String) (rhs : Rhs) : Site :=
  let lo := rowOffset f i + ("impl " ++ d.role ++ " " ++ d.head.emit ++ ":\n").utf8ByteSize +
    (d.children.map (fun w => w.emit.utf8ByteSize+1)).sum + ("    type " ++ out ++ " = ").utf8ByteSize
  ⟨lo,lo+rhs.emit.utf8ByteSize⟩

def useSite (f : File) (q : Nat) (c : Call) (binding : String) : Site :=
  let lo := rowOffset f q + ("my " ++ c.binding ++ " = ").utf8ByteSize
  ⟨lo,lo+binding.utf8ByteSize⟩

def child (f : File) (i : Nat) (w : Clause) : Option (Nat × String) := do
  let .impl d ← f[i]? | none
  let r ← roleOf f d.role
  if !d.children.isEmpty || d.method != r.method || r.assoc != some w.outName || r.returns != "str" then none else
    let .string _ := d.body | none
    let some (o,.named n) := d.output | none
    if o != w.outName then none else
      let (k,_) ← enumOf f n
      return (k,n)

def valueOf (xs : List (String × String)) : Rhs → Option String
  | .named s => some s
  | .outVar v => (xs.find? (·.1 == v)).map Prod.snd

def assign (w : Clause) (result : String) : List (String × String) :=
  match w.expectation with
  | .named _ => []
  | .outVar v => [(v,result)]

/-- The subsequent ordinary receiver is read from the actual state
after writing (not from a separate claimed source field). -/
def readAfter (writes : List Write) (whereAt : Nat) : Option Nat :=
  (writes.find? (·.address == whereAt)).map Write.value

abbrev Assignment := List (Nat × I118.Ground)

def known (st : Assignment) (id : Nat) : Option I118.Ground :=
  (st.find? (·.1 == id)).map Prod.snd

/-- The one-equation ordinary ground solver in this fragment: only an
actual equality may transport a known nominal assignment to a previously
unknown slot. Directed bounds do not produce that assignment. -/
def solveSingleGround (st : Assignment) (eqn : Equation) : Option Assignment := do
  if eqn.kind != .equal || (known st eqn.right).isSome then none else
    let v ← known st eqn.left
    return (eqn.right,v) :: st

def rootEdge (st : Assignment) (root item : Nat) : List (Nat × Nat) :=
  match known st root, known st item with
  | some (.singletonList a), some (.nominal b) =>
    if a == b then [(root,item)] else []
  | _,_ => []

/-- The identified fragment has only the single list constructor
edge. Nominal leaves have no outgoing structural edges. -/
def groundReturns (edges : List (Nat × Nat)) (positions : List Nat) :
    List (Nat × List Nat) :=
  positions.filterMap (fun x => if edges.contains (x,x) then some (x,[x]) else none)

def realize (f : File) (q : Nat) : Option (Claim × Wire) := do
  if q + 1 != f.length || q = 0 then none else
    let p := q-1
    if !(f.take p).all (fun row => match row with | .call _ => false | _ => true) then none else
    let .call b ← f[p]? | none
    let .call c ← f[q]? | none
    let .singleton item tag := b.receiver | none
    let .bound binding := c.receiver | none
    if binding != b.binding || !noConflictingBinder f p binding then none else
      let (itemPos,itemTag) ← enumOf f item
      if tag != itemTag then none else
        let rootT := roster f (.root b.method)
        let i ← selected rootT
        let .impl d ← f[i]? | none
        let .listVar v := d.head | none
        let r ← roleOf f d.role
        let [l,m] := d.children | none
        let some (o,rhs) := d.output | none
        if v != l.binder || v != m.binder || r.assoc != some o || r.returns != o ||
            d.method != r.method then none else
          let lt := roster f (.child l.role item)
          let rt := roster f (.child m.role item)
          let il ← selected lt
          let ir ← selected rt
          let (vl,nl) ← child f il l
          let (vr,nr) ← child f ir m
          let env := assign l nl ++ assign m nr
          if valueOf env l.expectation != some nl || valueOf env m.expectation != some nr then none else
            let name ← valueOf env rhs
            let (j,tag) ← enumOf f name
            if d.body != .ctor name tag then none else
              let atL := I118.address f.length i .first
              let atR := I118.address f.length i .second
              let atOut := I118.address f.length i .parent
              let writes := [⟨atL,whereSite f i d false l,vl⟩,⟨atR,whereSite f i d true m,vr⟩,
                ⟨atOut,outputSite f i d o rhs,j⟩]
              let rootSlot := SurfaceA1Goal570.receiverType p
              let itemSlot := SurfaceA1Goal570.itemType p
              let readSlot := SurfaceA1Goal570.receiverType q
              let eqn : Equation := ⟨atOut,readSlot,.equal⟩
              let stem : Assignment := [(rootSlot,.singletonList itemPos),(itemSlot,.nominal itemPos)]
              let before := match known stem readSlot with | some (.nominal v) => some v | _ => none
              let applied := stem ++ writes.map (fun w => (w.address,.nominal w.value))
              let solved ← solveSingleGround applied eqn
              let .nominal read ← known solved readSlot | none
              let edges := rootEdge solved rootSlot itemSlot
              let returns := groundReturns edges [rootSlot,itemSlot,readSlot]
              let .enum afterName _ ← f[read]? | none
              let next := roster f (.next c.method afterName)
              let k ← selected next
              let .impl kd ← f[k]? | none
              let kr ← roleOf f kd.role
              if !kd.children.isEmpty || kd.output.isSome || kd.method != kr.method ||
                  kr.assoc.isSome || kr.returns != "str" then none else
                let .string _ := kd.body | none
                let issuer : Issuer := ⟨p,i⟩
                -- Phase 1 begins only after both successful children and the actual root write.
                let g : Grant := ⟨issuer,atOut,useSite f q c binding,1⟩
                some (⟨p,q,i,il,ir,k⟩,⟨rootT,lt,rt,next,writes,issuer,true,g,before,read,eqn,stem ++ [(readSlot,.nominal read)],edges,returns⟩)

def checkOriginal (bytes : ByteArray) (q : Nat) (r : Claim) (w : Wire) : Bool :=
  decide ((decode bytes >>= fun f => realize f q) = some (r,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
