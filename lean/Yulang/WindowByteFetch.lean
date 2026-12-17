import Yulang.WindowByteReplay
import Yulang.WindowBytePhysicalAssurance

/-!
# Instruction demand after erasure of addresses and seams

Physical addresses are local to an image. Two compilations of the same
job may place instructions at different offsets. Nevertheless the *space*
being queried and the exact library index (even a miss) are determined by
the ordinary job alone. No cost is charged for moving through a stack,
reading an environment or consulting a fixed control table.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Meter

open Image (Word)
open Control (Demand)
variable {n : Nat} {Key : Type}

inductive Access where
  | idle
  | term
  | code
  | library (slot : Nat)
  deriving DecidableEq

def access : Demand n Key → Access
  | .idle => .idle
  | .term _ => .term
  | .code _ => .code
  | .library i => .library i

def Access.count : Access → Nat
  | .idle => 0
  | _ => 1

theorem exact_count (d : Demand n Key) : (access d).count = d.count := by
  cases d <;> rfl

theorem count_eq {a b : Demand n Key} (h : access a = access b) :
    a.count = b.count := by
  cases a <;> cases b <;> first | rfl | contradiction

def invoke : Object n Key Word → Access
  | .external (.int (.ofNat i)) => .library i
  | _ => .idle

def returned (v : Object n Key Word) : Option (Frame n Key Word) → Access
  | some (.apply _) => invoke v
  | _ => .idle

def demand (x : Job n Key Word) (top : Option (Frame n Key Word)) : Access :=
  match x with
  | .value v => returned v top
  | .eval .. => .term
  | .code .. => .code
  | .chain y f => demand y (some f)
  | .fix .. | .stuck | .abort .. | .ask .. => .idle

def interaction (h : Head n Key Word) : Option (Windows.Input n Key Word) → Access
  | some f =>
    match h,f with
    | .done v, .callResult _ | .request _ v _, .callPayload _ => invoke v
    | _, _ => .idle
  | none => .idle

theorem attached (fs : List (Frame n Key Word)) (x : Job n Key Word)
    (top : Option (Frame n Key Word)) :
    demand (Windows.attach fs x) top = demand x (fs.getLast?.or top) := by
  induction fs generalizing top with
  | nil => rfl
  | cons f fs ih =>
    change demand (.chain (Windows.attach fs x) f) top = _
    rw [demand,ih]
    cases fs <;> rfl

theorem call_access (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    access (Control.applyValue v x s).need = invoke v.tree.read := by
  simp only [Control.applyValue,Control.callRow,Control.lookup_eq]
  cases v with
  | external w =>
    rw [Item.tree,Windows.Item.read]
    cases w with
    | int i => cases i <;> rfl
    | _ => rfl
  | _ => simp [Control.applyCommand,Control.itemTag,Control.call,Control.Transition.need,
      access,Item.tree,Windows.Item.read,invoke]

theorem return_access (v : Item n Key) (p : Plain n Key) (s : Stack n Key) :
    access (Control.returnValue s p v).need = returned v.tree.read (some p.tree.read) := by
  simp only [Control.returnValue,Control.returnTable,Control.lookup₂_eq]
  cases p with
  | apply x =>
    rw [Plain.tree,Windows.Plain.read,returned]
    have h := call_access v x s
    simp only [Control.applyValue,Control.callRow,Control.lookup_eq] at h
    exact h
  | branch | fst | snd | abort =>
    cases v <;> rw [Plain.tree,Windows.Plain.read] <;> rfl
  | _ => rw [Plain.tree,Windows.Plain.read]; rfl

theorem finish_access (v : Item n Key) (s : Stack n Key) :
    access (Control.finish v s).need = returned v.tree.read
      (Windows.active (s.map Segment.tree)).getLast? := by
  induction s with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨ps,w⟩ := g
    cases ps with
    | nil =>
      cases w with
      | seam =>
        simp only [Control.finish,Control.completeTable,Control.wallTag,Control.lookup_eq,
          Control.complete,List.map_cons,Windows.active_cons,Segment.tree,
          Windows.Segment.read,Wall.tree,Windows.Wall.read,List.map_nil,List.reverse_nil,
          Option.toList_none,List.append_nil,ih]
      | _ =>
        simp only [Control.finish,Control.completeTable,Control.wallTag,Control.lookup_eq,
          Control.complete,List.map_cons,Windows.active_cons,Segment.tree,Windows.Segment.read,
          Wall.tree,Windows.Wall.read,List.map_nil,List.reverse_nil,Option.toList_some,
          List.append_nil,List.getLast?_concat]
        rfl
    | cons p ps =>
      change access (Control.returnValue (.block ps w :: rest) p v).need = _
      rw [return_access]
      change _ = returned v.tree.read
        (Windows.active ((push p (.block ps w::rest)).map Segment.tree)).getLast?
      rw [push_eq,Windows.active_push,List.getLast?_concat]

theorem exchange_access (h : Pulse n Key) (f : Feed n Key) :
    ((Control.respond h f).map fun t => access t.need).getD .idle =
      interaction h.tree.read (some (Windows.decode (intent f))) := by
  cases h <;> cases f <;>
    simp only [Control.respond,Control.feedTable,Control.lookup₂_eq,Control.pulseTag,
      Control.feedTag,Control.feed,Pulse.tree,Windows.Pulse.read,intent,Windows.decode,
      Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,call_access]
  all_goals first | rfl | rw [Item.tree,Windows.Item.read]; rfl

theorem exchange_count (h : Pulse n Key) (f : Option (Feed n Key)) :
    Replay.cost h f =
      (interaction h.tree.read (f.map (Windows.decode ∘ intent))).count := by
  cases f with
  | none => rfl
  | some f =>
    rw [Option.map_some,Function.comp_apply,← exchange_access,Replay.cost,Control.exchangeCost]
    cases Control.respond h f with
    | none => rfl
    | some t =>
      simp only [Option.map_some,Option.getD_some]
      exact (exact_count _).symm

variable [DecidableEq Key]

theorem schedule_access (x : Work n Key) (s : Stack n Key) :
    access (Control.schedule x s).need =
      demand x.tree.read (Windows.active (s.map Segment.tree)).getLast? := by
  cases x <;> simp only [Control.schedule,Control.focusTable,Control.workTag,
    Control.lookup_eq,Control.focus,Work.tree,Windows.Work.read]
  · exact finish_access _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [schedule_access,push_eq,Windows.active_push,List.getLast?_concat,demand]
  · rw [schedule_access,List.map_cons,Windows.active_cons,Segment.tree,
      Windows.Segment.read,List.map_nil,List.map_nil,List.reverse_nil,List.append_nil]
    rename_i x w
    cases w <;> simp [Wall.tree,Windows.Wall.read,Windows.fill,demand]
  · rfl
  · rfl

theorem tick_access (s : State n Key) :
    access (Control.schedule s.focus s.stack).need = demand s.tree.read none := by
  rw [schedule_access,State.tree,Windows.State.read,attached]
  simp

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Meter
