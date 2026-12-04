import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Source628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
open SurfaceA1Goal570 (receiverType itemType)

def indices (f : Document) : List Nat := List.range f.decls.length

def roleAt (f : Document) (n : String) : Option (Nat × RoleDecl) :=
  match (indices f).filterMap (fun (i : Nat) =>
    match f.decls[i]? with
    | some (Decl.role r) => if r.name == n then some (i,r) else none
    | _ => none) with
  | [r] => some r
  | _ => none

def enumAt (f : Document) (n : String) : Option (Nat × String) :=
  match (indices f).filterMap (fun (i : Nat) =>
    match f.decls[i]? with
    | some (Decl.enum v t) => if n == v then some (i,t) else none
    | _ => none) with
  | [r] => some r
  | _ => none

inductive Demand where
  | listMethod (name : String)
  | child (role nominal : String)
  deriving DecidableEq, Repr

/-- Neither the associated RHS nor a default (even a malformed one)
participates in building the visible candidate head tape. -/
def scan (f : Document) (need : Demand) (i : Nat) : Option Seat := do
  let .implementation d ← f.decls[i]? | none
  let hit ← match need with
    | .listMethod m => do
      let (_,r) ← roleAt f d.role
      if r.method != m then none else
        some (match d.head with | .listVar _ => true | _ => false)
    | .child role seed =>
      if d.role != role then none else some (d.head == .named seed)
  return ⟨i,declOffset f i,hit⟩

def tape (f : Document) (n : Demand) : List Seat := (indices f).filterMap (scan f n)

structure Origin where
  row : Nat
  site : Site
  isDefault : Bool
  deriving DecidableEq, Repr

structure TypeEvidence where
  nominal : String
  tag : String
  enumRow : Nat
  origin : Origin
  deriving DecidableEq, Repr

structure BodyEvidence where
  text : String
  origin : Origin
  deriving DecidableEq, Repr

/-- Even overwritten defaults must come from the written closed type
and the role's declared literal signature, not from an impl field. -/
def typeDefaultFits (f : Document) (r : RoleDecl) : Bool :=
  match r.assoc with
  | some (_,some n) => (enumAt f n).isSome
  | _ => true

def bodyDefaultFits (r : RoleDecl) : Bool :=
  match r.defaultBody with
  | none => true
  | some (m,.literal _) => m == r.method && r.returns == "str"
  | _ => false

def effectiveType (f : Document) (ri ii : Nat) (r : RoleDecl) (d : ImplDecl) :
    Option TypeEvidence := do
  let (member,defTy) ← r.assoc
  if !typeDefaultFits f r then none else
    match d.assoc with
    | some (n,.named ty) => do
      if n != member then none else
        let (i,t) ← enumAt f ty
        return ⟨ty,t,i,⟨ii,implAssocOrigin f ii d n ty,false⟩⟩
    | none => do
      let ty ← defTy
      let (i,t) ← enumAt f ty
      return ⟨ty,t,i,⟨ri,roleAssocOrigin f ri r member ty,true⟩⟩
    | _ => none

def effectiveBody (f : Document) (ri ii : Nat) (r : RoleDecl) (d : ImplDecl) :
    Option BodyEvidence := do
  if r.returns != "str" || !bodyDefaultFits r then none else
    match d.methodBody with
    | some (m,.literal s) =>
      if m != r.method then none else
        some ⟨s,⟨ii,implBodyOrigin f ii d m (.literal s),false⟩⟩
    | none => do
      let (m,.literal s) ← r.defaultBody | none
      return ⟨s,⟨ri,roleBodyOrigin f ri r m (.literal s),true⟩⟩
    | _ => none

structure Projection where
  parentRow : Nat
  whereOrdinal : Nat
  whereSite : Site
  roleRow : Nat
  member : String
  writtenRhs : Site
  inputBinder : String
  generated : Nat
  deriving DecidableEq, Repr

/-- The band for generated output-only variables is disjoint from
the authored call slots and previous physical reservation bands. -/
def generatedAt (f : Document) (i : Nat) : Nat := 8 * f.size + i

def parentAt (f : Document) (i : Nat) : Nat := I118.address f.size i .parent

def projectionsOnlyAt (f : Document) (i : Nat) : Bool :=
  (indices f).all (fun k => match f.decls[k]? with
    | some (.implementation { assoc := some (_, .listProj _ _), .. }) => k == i
    | _ => true)

structure Reservation where
  component : Projection
  namedOutput : String
  namedOutputVariable : Nat
  release : Nat
  deriving DecidableEq, Repr

structure ProducedWrite where
  address : Nat
  site : Site
  value : I118.Ground
  deriving DecidableEq, Repr

structure Claim where
  producer : Nat
  consumer : Nat
  parent : Nat
  child : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Wire where
  rootTape : List Seat
  childTape : List Seat
  nextTape : List Seat
  reservation : Reservation
  typeChoice : TypeEvidence
  methodChoice : BodyEvidence
  nextBody : BodyEvidence
  writes : List ProducedWrite
  issuer : Issuer
  complete : Bool
  grant : Grant
  before : Option I118.Ground
  after : I118.Ground
  holdingEq : Equation
  deriving DecidableEq, Repr

def realize (f : Document) (q : Nat) : Option (Claim × Wire) := do
  if q != f.consumerAt then none else
    let .singleton seed tag := f.producer.receiver | none
    let .bound used := f.consumer.receiver | none
    if used != f.producer.binding || used == f.consumer.binding then none else
      let (seedAt,seedTag) ← enumAt f seed
      if tag != seedTag then none else
        let roots := tape f (.listMethod f.producer.method)
        let i ← selected roots
        let .implementation d ← f.decls[i]? | none
        let .listVar v := d.head | none
        let (_,r) ← roleAt f d.role
        let some (a,childRole) := d.scope | none
        let some (o,.listProj b member) := d.assoc | none
        let some (m,.listCtor outName outTag) := d.methodBody | none
        if a != v || b != v || r.assoc != some (o,none) || r.returns != o ||
           m != r.method || r.defaultBody.isSome || !projectionsOnlyAt f i then none else
          let (roleI,holder) ← roleAt f childRole
          let some (slot,_) := holder.assoc | none
          if slot != member then none else
            let children := tape f (.child childRole seed)
            let j ← selected children
            let .implementation leaf ← f.decls[j]? | none
            if leaf.scope.isSome then none else
              let typeChoice ← effectiveType f roleI j holder leaf
              let methodChoice ← effectiveBody f roleI j holder leaf
              if (typeChoice.nominal,typeChoice.tag) != (outName,outTag) then none else
                let gen := generatedAt f i
                let out := parentAt f i
                let origin := projectionOrigin f i d o b member
                let prov : Projection := ⟨i,0,scopeOrigin f i d a childRole,roleI,member,origin,a,gen⟩
                let reservation : Reservation := ⟨prov,member,gen,out⟩
                let beforeState : Assignment := [(receiverType f.producerAt,.singletonList seedAt),
                  (itemType f.producerAt,.nominal seedAt)]
                let before := known beforeState (receiverType q)
                -- The named-output equality assigns the dedicated fresh cell
                -- only after the child is selected. The parent reads that cell.
                let childWrite : ProducedWrite := ⟨gen,origin,.nominal typeChoice.enumRow⟩
                let namedSolved : Assignment := beforeState ++ [(childWrite.address,childWrite.value)]
                let .nominal named ← known namedSolved gen | none
                let rootWrite : ProducedWrite := ⟨out,origin,.singletonList named⟩
                let writes := [childWrite,rootWrite]
                let written := namedSolved ++ [(rootWrite.address,rootWrite.value)]
                let binding : Equation := ⟨out,receiverType q,.equal⟩
                let solved ← solveSingleGround written binding
                let .singletonList actual ← known solved (receiverType q) | none
                let nexts := tape f (.listMethod f.consumer.method)
                let k ← selected nexts
                let .implementation kd ← f.decls[k]? | none
                let (kr,roleNext) ← roleAt f kd.role
                if kd.scope.isSome || kd.assoc.isSome || roleNext.assoc.isSome then none else
                  let nextBody ← effectiveBody f kr k roleNext kd
                  let iss : Issuer := ⟨f.producerAt,i⟩
                  let grant : Grant := ⟨iss,out,useOrigin f used,1⟩
                  return (⟨f.producerAt,q,i,j,k⟩,⟨roots,children,nexts,reservation,typeChoice,
                    methodChoice,nextBody,writes,iss,true,grant,before,.singletonList actual,binding⟩)

def checkOriginal (bytes : ByteArray) (q : Nat) (c : Claim) (w : Wire) : Bool :=
  decide ((decode bytes >>= fun f => realize f q) = some (c,w))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
