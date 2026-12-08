import Yulang.I146GroupSharedTailC698

/-! An internal constructor-directed emitter for row-port constraints.
It knows no named examples or expected type. Missing cases do not reject
the AST; their prior packet remains deferred. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR

inductive Port (n : Nat) where
  | argument
  | site (index : Nat)
  | center (i : Fin n)
  | tail
  deriving DecidableEq, Repr

abbrev Value n := TyTerm (Name (Port n))
abbrev Effects n := RowIR (Port n)

structure Node (n : Nat) where
  value : Value n
  effects : Effects n
  deriving Repr

def Node.pure (v : Value n) : Node n := ⟨v,.empty⟩

def Node.append (f : Value n → Value n → Value n) (a b : Node n) : Node n :=
  ⟨f a.value b.value,.join a.effects b.effects⟩

def findField (key : Nat) : Value n → Option (Value n)
  | .record tag val rest => if key = tag then some val else findField key rest
  | _ => none

def literalRecord : Value n → Bool
  | .record _ _ rest => literalRecord rest
  | .exactEmpty => true
  | _ => false

def allowedInDomain : Name (Port n) → Bool
  | .param (.center _) | .operation _ => true
  | _ => false

def allowedInResult : Name (Port n) → Bool
  | .param .argument | .param .tail => false
  | _ => true

structure Call (n : Nat) where
  input : CompTerm (Name (Port n))
  site : Nat
  deriving Repr

structure Build (n : Nat) where
  next : Nat
  calls : List (Call n)
  permits : List Nat
  deriving Repr

def base : Build n := ⟨0,[],[]⟩

def bindCall (callee arg : Node n) (st : Build n) : Option (Node n × Build n) := do
  match callee.value with
  | .var (.param .argument) =>
    let row ← render arg.effects
    let use : CompTerm (Name (Port n)) := ⟨arg.value,row⟩
    if (Yulang.I145.C696.Readback.codeSlots use).all allowedInDomain then
      let site := .param (.site st.next)
      return (⟨.var site,.join callee.effects (.atom site)⟩,
        {st with next := st.next+1, calls := st.calls ++ [⟨use,st.next⟩]})
    else none
  | _ => none

def compile (table : Table n) : List (Option (Node n)) → Resolved s → Build n → Option (Node n × Build n)
  | env,.var j,st => do return ((← (← env[j]?)),st)
  | _,.lit b,st => some (.pure (.base b),st)
  | _,.emptyRecord,st => some (.pure .exactEmpty,st)
  | env,.app f x,st => do
    let (a,next) ← compile table env f st
    let (b,done) ← compile table env x next
    bindCall a b done
  | env,.pair a b,st => do
    let (x,next) ← compile table env a st
    let (y,done) ← compile table env b next
    return (x.append .pair y,done)
  | env,.fst a,st => do
    let (x,done) ← compile table env a st
    match x.value with
    | .pair v _ => return ({x with value := v},done)
    | _ => none
  | env,.snd a,st => do
    let (x,done) ← compile table env a st
    match x.value with
    | .pair _ v => return ({x with value := v},done)
    | _ => none
  | env,.record k v rest,st => do
    let (x,next) ← compile table env v st
    let (y,done) ← compile table env rest next
    if literalRecord y.value then return (x.append (.record k) y,done) else none
  | env,.field k a,st => do
    let (x,done) ← compile table env a st
    let val ← findField k x.value
    return ({x with value := val},done)
  | env,.variant k a,st => do
    let (x,done) ← compile table env a st
    return ({x with value := .variant k x.value},done)
  | env,.branch c a b,st => do
    let (z,i) ← compile table env c st
    match z.value with
    | .base .bool =>
      let (x,j) ← compile table env a i
      let (y,k) ← compile table env b j
      let both := x.append .union y
      return ({both with effects := .join z.effects both.effects},k)
    | _ => none
  | env,.letE a b,st => do
    if a.embed.isValue then none else
      let (x,i) ← compile table env a st
      let (y,j) ← compile table (some (.pure x.value) :: env) b i
      return ({y with effects := .join x.effects y.effects},j)
  | env,.request op payload,st => do
    let (x,j) ← compile table env payload st
    let decl ← table[op]?
    match x.value with
    | .base .unit => return (⟨.var (.param (.center decl.center)),
        .join x.effects (.atom (.operation decl.declaration))⟩,j)
    | _ => none
  | env,.handler perm op a ret arm,st => do
    let d ← table[op]?
    if perm.allows d.declaration then
      let (action,j) ← compile table env a st
      let (returned,k) ← compile table (some (.pure action.value) :: env) ret j
      let (operated,l) ← compile table (some (.pure (.base .unit)) :: none :: env) arm k
      let handlers := returned.append .union operated
      return (⟨handlers.value,.join (.minus [d.declaration] action.effects) handlers.effects⟩,
        {l with permits := d.declaration :: l.permits})
    else none
  | _,.lam _,_ | _,.boundary _ _,_ => none
termination_by structural _env expr _build => expr

def ports (st : Build n) : List (Port n) :=
  .argument :: st.calls.map (fun q => .site q.site)

def samePorts (a b : List (Port n)) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def callRequirement (row : RowTerm (Name (Port n))) (p : Call n) : Value n :=
  .arrow p.input.ty p.input.row (.var (.param (.site p.site))) row

def close (node : Node n) (st : Build n) : Option (CompTerm (Name (Port n))) := do
  let solution ← group node.effects
  if samePorts solution.ports (ports st) && (Yulang.I145.C696.Readback.typeSlots node.value).all allowedInResult then
    let first :: rest := st.calls | none
    let tail : RowTerm (Name (Port n)) := .var (.param .tail)
    let bound := extend solution.handled tail
    let domain := rest.foldl (fun old call => .inter old (callRequirement bound call)) (callRequirement bound first)
    return .pure (.arrow domain bound node.value tail)
  else none

def rootInput : Node n := ⟨.var (.param .argument),.atom (.param .argument)⟩

structure Draft (n : Nat) where
  allowed : List Nat
  code : CompTerm (Name (Port n))

open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead Rigid obvious visibleName)
open Yulang.I145.C697.Heads (Names)
open Yulang.I145.C696.Readback (codeSlots)

def liftName : Names (Rigid n) k → Name (Port n)
  | .operation key => .operation key
  | .parameter (.inl (.center c)) => .param (.center c)
  | .parameter (.inl (.stray _)) => .param .argument
  | .parameter (.inr i) => .param (.site i.val)

def simpleDraft (z : RawRead n) : Option (Draft n) := do
  if z.after.needs.all obvious && (codeSlots z.after.body).all visibleName then
    some ⟨[],z.after.body.rename liftName⟩
  else none

def ordinaryDraft (table : Table n) (ast : Resolved s) : Option (Draft n) :=
  (Yulang.I145.C697.Emitter.FiniteAdapter.run table ast).bind simpleDraft

def portDraft (table : Table n) : Resolved s → Option (Draft n)
  | .lam b => do
    let (traced,data) ← compile table [some rootInput] b base
    let code ← close traced data
    return ⟨data.permits,code⟩
  | _ => none

def selectedDraft (table : Table n) (ast : Resolved s) : Option (Draft n) :=
  (ordinaryDraft table ast).orElse (fun _ => portDraft table ast)

/-- Internal candidate only. Both the fixed-name and shared-tail closures
use a single normalized public checker. Missing cases retain their real
source packet; this neither replaces nor freezes the exterior entry. -/
def presentation (table : Table n) (ast : Resolved s) : Option (Readback (Port n)) := do
  let draft ← selectedDraft table ast
  checked draft.allowed draft.code

end Yulang.I146.C698.Shared.Assembly
