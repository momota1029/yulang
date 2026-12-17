import Yulang.WindowScriptWeights

/-!
# Updating sparse rows on a real caller or resumer crossing

The ordinary activation mask still controls consuming a callback
installation. A second state is needed only for signed input. An invoke
overwrites its interval with one shared vector. Resumption first clears the
affected owners and then copies onto *all* matching sites. Each additional
restriction reads the result of that phase, not another restriction at the
same frame.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights

open Origins (Account)
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark)
open RequestCrossing (Boundary Intervening)
open Directed (allowNone)

inductive Effect where
  | reset | copy

inductive Targets where
  | interval | blocked

abbrev Plan := List (Effect × Targets)

def onResume (denied : Bool) : Plan :=
  if denied then [(.reset,.interval),(.copy,.blocked)] else [(.reset,.interval)]

def onCall (opened : Bool) : Plan :=
  if opened then [(.reset,.interval)] else [(.copy,.interval)]

structure Change where
  interval : List Nat
  blocked : List Nat
  plan : Plan

def change (old : Mask) (owner : Nat) : Boundary → Change
  | .plain => ⟨[],[],[]⟩
  | .resume sites =>
    ⟨sites.map Prod.fst,RequestCrossing.resumeMask old.guards sites,
      onResume (old.hidden.contains owner)⟩
  | .invoke ids window _ =>
    let opened := !old.hidden.contains owner || (CallbackDenial.cross owner window old.installed).1
    ⟨ids,[],onCall opened⟩

variable {n : Nat} (coord : Nat → Fin n)

def Change.targets (c : Change) : Targets → List Nat
  | .interval => c.interval
  | .blocked => c.blocked

def Store.source (s : Store n) (o : Nat) : Effect → Mark n Nat
  | .reset => s.start
  | .copy => s.atOwner o

def transfer (s : Store n) (owner : Nat) (c : Change) :=
  c.plan.foldl (fun t edit =>
    t.assign (c.targets edit.2) (fun _ => s.source owner edit.1)) s

def impose (s : Store n) (owner : Nat) (targets : List Nat) :=
  s.assign targets (fun i => (s.atOwner i).move .protect (coord owner) allowNone)

def move (op : Nat) (old : Mask) (s : Store n) (f : ScriptEdge) : Store n :=
  match f.mode with
  | .shallow extra action =>
    impose coord (transfer s f.owner (change old f.owner action))
      f.owner (RequestCrossing.conceal op extra)
  | _ => s

theorem transfer_start (s : Store n) (owner : Nat) (c : Change) :
    (transfer s owner c).start = s.start := by
  suffices h : ∀ edits (t : Store n), (List.foldl (fun a (edit : Effect × Targets) =>
      a.assign (c.targets edit.2) (fun _ => s.source owner edit.1)) t edits).start = t.start from
    h c.plan s
  intro edits
  induction edits with
  | nil => intro t; rfl
  | cons e es ih =>
    intro t
    simp only [List.foldl_cons,ih,assign_start]

variable {a : Account} {v : MeasuredRequest.View} {old : Mask} {s : Store n} {m : Mark n Nat}

theorem agrees (src : Origins.Agrees a v) (vm : MeasuredRequest.Agrees old v) (i : Nat) :
    old.hidden.contains i = true ↔ a.causes i ≠ [] := by
  rw [List.contains_iff_mem,vm.hidden,src.causes]

theorem targeted (src : Origins.Agrees a v) (vm : MeasuredRequest.Agrees old v)
    (sites : List Intervening) (i : Nat) :
    i ∈ RequestCrossing.resumeMask old.guards sites ↔
      sites.any (fun p => p.1 == i && a.covers p.2) = true := by
  simp only [RequestCrossing.resume_mem,src.targets,vm.blocks]

theorem target_mem {sites : List Intervening} {i : Nat} (h : i ∈ RequestCrossing.resumeMask old.guards sites) :
    i ∈ sites.map Prod.fst := by
  obtain ⟨scopes,mem,_⟩ := (RequestCrossing.resume_mem ..).mp h
  exact List.mem_map.mpr ⟨(i,scopes),mem,rfl⟩

theorem resume_at (s : Store n) (old : Mask) (owner i : Nat) (sites : List Intervening) :
    (transfer s owner (change old owner (.resume sites))).atOwner i =
      if old.hidden.contains owner ∧ i ∈ RequestCrossing.resumeMask old.guards sites
        then s.atOwner owner
      else if i ∈ sites.map Prod.fst then s.start else s.atOwner i := by
  cases eq : old.hidden.contains owner <;>
    simp only [transfer,change,eq] <;>
    simp [onResume,Change.targets,Store.source,assign_at]

theorem call_at (s : Store n) (old : Mask) (owner i : Nat) (ids : List Nat)
    (caller : Option CallbackDenial.Window) (ps : List Intervening) :
    (transfer s owner (change old owner (.invoke ids caller ps))).atOwner i =
      if i ∈ ids then
        if old.hidden.contains owner ∧ (CallbackDenial.cross owner caller old.installed).1 = false
        then s.atOwner owner else s.start
      else s.atOwner i := by
  cases a : old.hidden.contains owner <;>
    cases b : (CallbackDenial.cross owner caller old.installed).1 <;>
    simp only [transfer,change,a,b] <;>
    simp [onCall,Change.targets,Store.source,assign_at]

theorem inherit_at (src : Origins.Agrees a v) (vm : MeasuredRequest.Agrees old v)
    (ok : Represents coord m a.causes s) (owner i : Nat) (b : Boundary) :
    (transfer s owner (change old owner b)).atOwner i =
      Script.advance coord m (Origins.inheritAt a owner i b) := by
  cases b with
  | plain => exact ok.2 i
  | resume sites =>
    simp only [resume_at,Origins.inheritAt,← targeted src vm,ok.1,ok.2,agrees src vm]
    by_cases affected : i ∈ RequestCrossing.resumeMask old.guards sites
    · simp only [affected, target_mem (old := old) affected, and_true,↓reduceIte]
      by_cases h : a.causes owner = []
      · simp [h,Script.advance]
      · simp [h]
    · simp [affected]
      split <;> rfl
  | invoke ids caller ps =>
    simp only [call_at,Origins.inheritAt,ok.1,ok.2,agrees src vm]
    by_cases here : i ∈ ids
    · by_cases opened : MeasuredRequest.Opens v owner caller
      · simp [here,src.opens,← Bool.not_eq_true,vm.opens,opened,Script.advance]
      · by_cases h : a.causes owner = [] <;>
          simp [here,src.opens,← Bool.not_eq_true,vm.opens,opened,h,
            Script.advance]
    · simp [here]

theorem represented (src : Origins.Agrees a v) (vm : MeasuredRequest.Agrees old v)
    (ok : Represents coord m a.causes s) (op : Nat) (f : ScriptEdge) :
    Represents coord m (Origins.move op a f).causes (move coord op old s f) := by
  obtain ⟨owner,mode⟩ := f
  cases mode with
  | active _ | idle => exact ok
  | shallow extra action =>
    constructor
    · simp only [move,impose,assign_start,transfer_start,ok.1]
    · intro i
      simp only [move,impose,assign_at,RequestCrossing.conceal_mem,
        inherit_at coord src vm ok,Origins.move]
      split <;> rfl

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights
