import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DemandBeforeHeads605
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5StrictReturn605
import Yulang.GeneralDeclarativeI65I74I107FiniteCycle551

/-! Freeze the ordinary pre-head root result in the actual canonical
assignment. Not the general K2 language classifier. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned labelKey)
open Payload DemandGate
open Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

/-- No reached demand or a ground head means no structural field
step. Failure to recover the original file or physical record does
not pretend such a step was absent. -/
def readField (b : ByteArray) (q : Nat) : Option (Option Payload.Step) := do
  let root ← readOriginalDemandRoot b q
  match root with
  | some (_,seen@(.recordRoot i l _ _)) =>
    let (p,_) ← rosterOriginal b q
    let step ← readAt (layoutFor p.scheme i) l (bottomParams (returned i)).1 seen [.left,.left]
    return some step
  | _ => return none

/-- The edge is tied to the single recomputed original physical
field step, not to any assertion of type equality or of a cache hop. -/
def OriginalPreHeadEdge (b : ByteArray) (q : Nat) (a z : Endpoint Nat) : Prop :=
  ∃ s, readField b q = some (some s) ∧ a = ordinaryPort s.sourcePort ∧ z = ordinaryPort s.targetPort

def readCoverBit (b : ByteArray) (q : Nat) : Option (Option Bool) := do
  let root ← readOriginalDemandRoot b q
  match root with
  | none => return none
  | some _ =>
    let field ← readField b q
    return some field.isSome

def checkRoot (b : ByteArray) (q : Nat) : Option (Option Bool) :=
  (readCoverBit b q).map (Option.map fun edge => finiteCoverReturn551 (n := 1) (fun _ _ => edge) 0)

/-- Source evidence for one real descent, before any candidate-head
loop. Physical source and target are not the same port. -/
def ExactField (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (d : Demand) : OuterRead → Prop
  | .named _ _ _ => readField b q = some none
  | .recordRoot i l e port =>
    ∃ step, readField b q = some (some step) ∧
      step = ⟨i,l,e,port,0,returned i⟩ ∧
      d.itemPort = port ∧ port = itemType q ∧ port ≠ returned i ∧
      (p.leastModel port).1 = (p.leastModel (returned i)).1 ∧
      ∃ (r : SurfaceA1Goal570.RecBinder) (arg : Nat), OriginRec f i r ∧
        c.operand = .recCall r.name arg ∧ l = labelKey r.field

def ExactRootDecision (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (ss : List Seat) : Option (Demand × OuterRead) → Option Bool → Prop
  | none,none => ExactBeforeHeads b f q c p ss none
  | some (d,h),some flag =>
    ss = [d.parent] ∧
    (∃ w, WrittenDemand b f q c p d w) ∧
    ExactOuter f q c p h ∧ ExactField b f q c p d h ∧
    (∀ registry : Registry, flag = true ↔
      DeclaredStrictReturn registry p.leastModel (OriginalPreHeadEdge b q) (ordinaryPort d.itemPort))
  | _,_ => False

/-- Neither the prepared assignment, a structural edge or a successful
checker result is a caller premise. -/
def ScopedOriginalPreHeadRootCheck606 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p seats reached result,
      rosterOriginal b q = some (p,seats) ∧ ExactOriginalRoster b f q c p seats ∧
      readOriginalDemandRoot b q = some reached ∧ checkRoot b q = some result ∧
      ExactRootDecision b f q c p seats reached result

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
