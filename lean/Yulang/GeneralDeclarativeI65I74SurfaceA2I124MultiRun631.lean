import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiSource631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiSolver631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

def aWhereShadow (w : Where2) : Scope :=
  ⟨match w.args with | .var n :: _ => n | _ => "",w.role,w.named⟩

/-- The unchanged ground release prelude is evaluated by the certified
single-release implementation. Row numbers are preserved. All consumer
matching and its byte sites are rebuilt from the actual extended source;
the shadow heads are not used by the consumer. -/
def Source2.shadow (f : Source2) : Source :=
  ⟨f.rows.map (fun r => match r with
    | .legacy d => d
    | .role d => .role d.declaration
    | .impl d => .impl ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩),
    f.recursion,f.producer,
    ⟨f.consumer.name,f.recursion.name,f.producer.binding,f.consumer.method⟩⟩

def roleAt2 (f : Source2) (i : Nat) : Option Role2 := do
  match ← f.rows[i]? with
  | .role r => some r
  | .legacy (.role r) => some ⟨r,1⟩
  | _ => none

def getRole2 (f : Source2) (name : String) : Option (Nat × Role2) :=
  unique ((List.range f.rows.length).filterMap fun i => do
    let r ← roleAt2 f i
    if r.declaration.name == name then some (i,r) else none)

def validGroundSeparation (f : Source2) : Bool :=
  f.rows.all (fun r => match r with
    | .legacy (.role d) => d.method != f.consumer.method
    | .role d => d.declaration.method != f.producer.method
    | _ => true) && f.consumer.method != f.producer.method

def writtenUse (f : Source2) (i : Nat) : Option Site := do
  let arg := f.consumer.argument i
  let site := f.argSite i
  let (pre,c,n) ← match arg with
    | .atom .. => none
    | .direct c n => some ("",c,n)
    | .listed c n => some ("[",c,n)
    | .record l c n => some ("{" ++ l ++ ": ",c,n)
  if c != f.recursion.name || n != f.producer.binding then none else
    some (I122.slice (site.lo + (pre ++ c ++ " ").utf8ByteSize) n)

def shapeOf (f : Source2) (g : I121.FreshGraph) (i : Nat) : Option Shape := do
  match f.consumer.argument i with
  | .atom n t =>
    let (_,tag) ← getEnum f.shadow n
    if tag == t then some (.nominal n) else none
  | .direct .. => if (writtenUse f i).isSome then some (.cycle g.actualItem) else none
  | .listed .. => if (writtenUse f i).isSome then some (.list (.cycle g.actualItem)) else none
  | .record l .. =>
    if (writtenUse f i).isSome then some (.record l (.cycle g.actualItem)) else none

def inputsOf (f : Source2) (g : I121.FreshGraph) : Option (List InputSite) :=
  [0,1].mapM fun i => do
    let s ← shapeOf f g i
    let n := match s with | .cycle k => k | _ => 32*f.size+i
    some ⟨i,f.argSite i,n,s⟩

def whereSite2 (f : Source2) (i : Nat) (d : Impl2) (k : Nat) (w : Where2) : Site :=
  partSite (f.rowAt i) ([d.header] ++ (d.wheres.take k).map Where2.emit) "" w.emit

def rhsSite2 (f : Source2) (i : Nat) (d : Impl2) (k : Nat) (n : String) (v : Rhs629) : Site :=
  partSite (f.rowAt i) ([d.header] ++ d.wheres.map Where2.emit ++
    (d.outputs.take k).map outLine) (I122.assocPrefix n) v.emit

structure Captured where
  name : String
  input : Nat
  argSite : Site
  path : List Nat
  shape : Shape
  deriving DecidableEq, Repr

def captured (pat : Pat) (x : Shape) (i : Nat) (s : Site) (path : List Nat) :
    List Captured :=
  match pat,x with
  | .var n,x => [⟨n,i,s,path,x⟩]
  | .list p,.list x => captured p x i s (path ++ [0])
  | .record n p,.record m x => if n == m then captured p x i s (path ++ [0]) else []
  | _,_ => []

def resolveWhereArg (captures : List Captured) : Pat → Option Shape
  | .var n => ((captures.find? fun c => c.name == n)).map Captured.shape
  | .nominal n => some (.nominal n)
  | .list p => (resolveWhereArg captures p).map .list
  | .record n p => (resolveWhereArg captures p).map (.record n)

structure WhereReturn where
  owner : Nat
  ordinal : Nat
  position : Nat
  bytes : Site
  node : Nat
  deriving DecidableEq, Repr

def reachedWhere (f : Source2) (owner : Nat) (d : Impl2) (xs : List Captured) :
    List WhereReturn :=
  d.wheres.zipIdx.flatMap fun (w,k) =>
    w.args.zipIdx.filterMap fun (p,i) =>
      match resolveWhereArg xs p with
      | some (.cycle n) => some ⟨owner,k,i,whereSite2 f owner d k w,n⟩
      | _ => none

structure Seat2 where
  owner : Nat
  roleRow : Nat
  visits : List VisitReceipt
  captures : List Captured
  whereReturns : List WhereReturn
  deriving DecidableEq, Repr

def matchingSeat (f : Source2) (xs : List InputSite) (i : Nat) : Option Seat2 := do
  let .impl d ← f.rows[i]? | none
  let (ri,r) ← getRole2 f d.role
  if r.declaration.method != f.consumer.method then none else
    if r.arity != xs.length || d.heads.length != xs.length then none else
      let pairs := (headSites f i d).zip xs
      let visits := pairs.map fun (p,x) => comparePosition p x
      let cap := if eligible visits then pairs.flatMap fun (p,x) =>
        captured p.pattern x.shape x.position x.bytes [] else []
      let returns := if eligible visits then reachedWhere f i d cap else []
      return ⟨i,ri,visits,cap,returns⟩

def rootReturns (xs : List InputSite) : List (Nat × Site × Nat) :=
  xs.filterMap fun x => match x.shape with
    | .cycle n => some (x.position,x.bytes,n)
    | _ => none

def inspectResult (xs : List InputSite) (tape : List Seat2) : Option Result :=
  if !(rootReturns xs).isEmpty ||
      tape.any (fun s => !(positionalReturns s.visits).isEmpty || !s.whereReturns.isEmpty) then
    some .rejectedK2
  else match tape.filter (fun s => eligible s.visits) with
    | [] => none
    | [s] => some (.kept s.owner)
    | _::_::_ => some .ambiguous

def whereGeneratedNames (d : Impl2) : List String :=
  d.wheres.filterMap fun w =>
    match w.named with | some (_,.outVar n) => some n | _ => none

def checkPaterson (d : Impl2) (w : Where2) : Bool :=
  let h := d.heads.flatMap Pat.vars
  let i := w.args.flatMap Pat.vars
  let gh := whereGeneratedNames d
  ((w.args.map Pat.weight).sum < (d.heads.map Pat.weight).sum) &&
  i.all (fun v => (i.filter (· == v)).length ≤ (h.filter (· == v)).length) &&
  gh.all (fun v => !i.contains v)

def validateWhere (f : Source2) (d : Impl2) (w : Where2) : Bool :=
  match getRole2 f w.role with
  | none => false
  | some (_,r) => r.arity == w.args.length && checkPaterson d w &&
    w.named.elim true (fun (n,_) => r.declaration.types.any (fun (a,_) => a == n))

def validMultiArities (f : Source2) : Bool :=
  f.rows.all fun row =>
    match row with
    | .impl d =>
      match getRole2 f d.role with
      | some (_,r) => r.declaration.method == f.consumer.method && r.arity == 2 && d.heads.length == r.arity
      | none => false
    | _ => true

def validConsumerOutputs (f : Source2) (d : Impl2) (r : Role2) : Bool :=
  match d.outputs with
  | [] => r.declaration.types.isEmpty
  | [(n,.ordinary (.named a))] =>
    r.declaration.types.length == 1 &&
      (getMember r.declaration n).isSome && (getEnum f.shadow a).isSome
  | [(n,.project _ _)] =>
    r.declaration.types == [(n,none)] && d.wheres.length == 1
  | _ => false

def asOldBodySite (f : Source2) (i : Nat) (r : Role2) (d : Impl2) (t : String)
    (isDefault : Bool) (ri : Nat) : Site :=
  if isDefault then
    partSite (f.rowAt ri) ([r.header] ++ r.declaration.types.map typeLine ++ [r.signature])
      ("    our x." ++ r.declaration.method ++ " y = ") (Body.string t).emit
  else
    partSite (f.rowAt i) ([d.header] ++ d.wheres.map Where2.emit ++ d.outputs.map outLine)
      ("    our x." ++ r.declaration.method ++ " y = ") (Body.string t).emit

def meta2 (f : Source2) (s : Seat2) : Option I122.BodyEvidence := do
  let .impl d ← f.rows[s.owner]? | none
  let r ← roleAt2 f s.roleRow
  let o ← getBody f.shadow s.owner s.roleRow r.declaration
    ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩
  if !(d.wheres.all (validateWhere f d)) || !(decide (d.heads.flatMap Pat.vars).Nodup) ||
      !validConsumerOutputs f d r then none else
    return {o with origin := {o.origin with site := asOldBodySite f s.owner r d o.text o.origin.isDefault s.roleRow}}

structure Reserved2 where
  owner : Nat
  ordinal : Nat
  outputOrdinal : Nat
  lhs : String
  holder : Nat
  member : String
  inputs : List Pat
  generated : Nat
  rhsSite : Site
  whereSite : Site
  deriving DecidableEq, Repr

def reserveReached2 (f : Source2) (p : ProjectionAt) (seats : List Seat2) :
    Option Reserved2 := do
  let s ← seats.find? (fun s => s.owner == p.owner && eligible s.visits)
  let .impl d ← f.rows[s.owner]? | none
  let (w,k,ri) ← unique (d.wheres.zipIdx.filterMap fun (w,k) => do
    let (ri,r) ← getRole2 f w.role
    if w.args.contains (.var p.binder) &&
        (r.declaration.types.map Prod.fst).contains p.member &&
        w.named.elim true (fun s => s.1 == p.member) then
      some (w,k,ri) else none)
  if !s.whereReturns.any (fun ret => ret.ordinal == k) then none else
    some ⟨p.owner,k,p.outputOrdinal,p.output,ri,p.member,w.args,8*f.size+p.owner,
      rhsSite2 f p.owner d p.outputOrdinal p.output (.project p.binder p.member),
      whereSite2 f p.owner d k w⟩

def positionEqualities (f : Source2) : List (SourceEquality 4) :=
  [⟨0,f.argSite 0,0,1,.ordinaryValue⟩,⟨1,f.argSite 1,2,3,.ordinaryValue⟩]

structure MultiWire where
  release : GroundRelease
  argumentRead : I121.FreshRead
  freshGraph : I121.FreshGraph
  inputs : List InputSite
  visits : List Seat2
  bodies : List I122.BodyEvidence
  reserved : Option Reserved2
  positional : List (SignedPosition 4)
  deriving DecidableEq, Repr

/-- The real release/ordinary fresh read are executed before matching two
positions. The old proof's fresh graph is reused with actual source byte
sites; its erased consumer is never sent to the old consumer checker. -/
def runMulti (f : Source2) (q : Nat) : Option (NewReport × MultiWire) := do
  if q != f.consumerRow || !validGroundSeparation f then none else
    let use ← unique ([0,1].filterMap (writtenUse f))
    if !I121.checkRecUse (recView f.shadow) then none else
      let p ← projectionAt f.shadow
      let b ← produce f.shadow p
      let a ← read f.shadow b
      let oldG ← fresh f.shadow a
      let a := {a with grant := {a.grant with useSite := use}}
      let g := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
      let xs ← inputsOf f g
      let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
      let o ← inspectResult xs ts
      -- Declaration arity checks are kept separate from the early position test.
      if !validMultiArities f then none else
        let md ← ts.mapM (meta2 f)
        let reserve ← if p.owner == b.base.root then
            if b.projection.isSome && ts.all (fun s =>
              match f.rows[s.owner]? with
              | some (.impl d) => !eligible s.visits || d.wheres.isEmpty
              | _ => false) then some none else none
          else if o == .rejectedK2 then (reserveReached2 f p ts).map some else none
        return (⟨f.producerRow,q,b.base.root,o⟩,
          ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)

def checkMulti (bytes : ByteArray) (q : Nat) (c : NewReport) (w : MultiWire) : Bool :=
  decide ((decode2 bytes >>= fun f => runMulti f q) = some (c,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
