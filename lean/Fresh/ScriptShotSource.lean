import Fresh.ScriptShots

/-! Operation order from a straight-line computation passed to a user
    handler. The choice arm adds the results if it takes two shots.
    Reads are observed by inner and outer shallow channel handlers. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Source
open Yulang.Directed Yulang.SignatureRequests

inductive Op where | ask | pick
  deriving DecidableEq

def sig : Signature Op where
  Payload _ := Unit
  Response
    | .ask => Nat
    | .pick => Bool

structure Arm where
  again : Bool
  second : Option Bool

def handler (a : Arm) : Handler sig Nat where
  keys := [.pick]
  multi := if a.second.isSome then [.pick] else []
  body
    | .ask, _ => .done 0
    | .pick, _ =>
      .shot a.again true fun x =>
        match a.second with
        | none => .done x
        | some wrap => .shot wrap false fun y => .done (x+y)
  single := by
    intro o p
    obtain ⟨again,_|second⟩ := a <;> cases o <;> simp [Plan.limited]

def stage (a : Arm) : Op → Stage
  | .ask => ⟨1,false⟩
  | .pick => ⟨0,a.second.isSome⟩

def cost (o : Occurrence 1 Op) := match o.key with
  | .ask => 1
  | .pick => 0

def single (op : Op) : Tree 1 sig Unit :=
  .request (raw op) () (fun _ => .pure ())

def lower : List Op → Tree 1 sig Nat
  | [] => .pure 1
  | op :: tail => (single op).bind fun _ => lower tail

theorem typed (a : Arm) (ops : List Op) :
    Ordered (handler a).toPolicy cost (ops.map (stage a)) (lower ops) := by
  induction ops with
  | nil => exact .done 1
  | cons op tail ih =>
    apply Ordered.seq (single op) (fun _ => lower tail)
    · right
      cases op <;> exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · obtain ⟨again,_|second⟩ := a <;> cases op <;>
        simp [single,Tree.AllRequests,stage,triggers,handler,raw,Capturable]
    · exact fun _ => ih

def observe (inner outer : Nat) : Tree 1 sig Nat → Option (List Nat × Nat)
  | .pure v => some ([],v)
  | .request ⟨.ask,_⟩ _ k =>
    (observe outer outer (k inner)).map fun (ys,v) => (inner::ys,v)
  | .request ⟨.pick,_⟩ _ _ => none

def execute (a : Arm) (ops : List Op) (inner outer : Nat) :=
  observe inner outer (run (handler a) (lower ops))

theorem answers (t : Tree 1 sig Nat) (inner outer m : Nat) (read : Nat → Prop)
    (fits : Fits cost t m) (accepted : Accepts (read inner) (read outer) m)
    (ys : List Nat) (v : Nat) (result : observe inner outer t = some (ys,v)) :
    ∀ x ∈ ys, read x := by
  induction t generalizing inner m ys with
  | pure x =>
    simp [observe] at result
    simp [result.1]
  | request o p k ih =>
    obtain ⟨op,w⟩ := o
    cases op <;> try contradiction
    simp only [observe,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at result
    obtain ⟨zs,y,r,rfl,rfl⟩ := result
    have enough : 1 ≤ m := fits.elim (fun _ => by omega) (fun h => h.1)
    have next : Fits cost (k inner) (if 2 ≤ m then 2 else m-1) := by
      split
      · exact .inl (by decide)
      · exact .inr ((fits.resolve_left (by omega)).2 inner)
    intro x mem
    rcases List.mem_cons.mp mem with eq | later
    · exact eq.symm ▸ accepted.1 enough
    · exact ih inner outer _ next
        ⟨fun h => accepted.2 (by split at h <;> omega),
         fun h => accepted.2 (by split at h <;> omega)⟩ zs r x later

theorem accepted (p : Graph) (steps : List (Nat × Nat)) (i : Nat) (a : Arm) (ops : List Op)
    (ok : check p steps = true)
    (covers : min 2 (charge false (ops.map (stage a))) ≤ solved p steps i)
    (inner outer : Nat) (read : Nat → Prop)
    (allowed : Accepts (read inner) (read outer) (solved p steps i))
    (ys : List Nat) (v : Nat) (result : execute a ops inner outer = some (ys,v)) :
    ∀ x ∈ ys, read x :=
  answers _ inner outer _ read
    (checked _ _ p steps i _ ok covers (typed a ops)).1 allowed ys v result

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Source
