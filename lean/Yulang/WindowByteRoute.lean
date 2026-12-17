import Yulang.WindowByteSparse

/-!
# Sparse dispatch through physical stack windows

Only the live head of a descriptor is inspected. The finite rows choose
which slices to save, which boundary to cross, which instruction to
enter, and the order of its lexical bindings. The output contains the
complete shared continuation, including windows skipped before the hit.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing

open Control (Command WallTag)
open Directed (Capturable Occurrence)
open OperationalTyping (Boundary)

variable {n : Nat} {Key : Type}

/-- The four kinds of input consumed by the native dispatcher. A handler's
return address is irrelevant to a request crossing its delimiter. -/
structure Slots where
  key : Type
  wall : Type
  addr : Type
  env : Type

variable {r : Slots}

def Edge (r : Slots) : WallTag → Type
  | .Seam => Unit
  | .Boundary => r.wall
  | .Handle => r.key × r.addr × r.env

inductive Keep where
  | all
  | inside

inductive Binding where
  | payload
  | continuation

inductive Route (r : Slots) where
  | forward (carry : Keep) (through : Option r.wall)
  | take (carry : Keep) (arm : r.addr) (locals : r.env) (args : List Binding)
  | invalid

def candidate (r : Slots) : (t : WallTag) → Edge r t → Option r.key
  | .Handle, (key,_,_) => some key
  | _, _ => none

/-- This specializes the command table to field selection. A missed
handler and an implicit seam retain the entire window. The matching
arm receives payload in slot zero, resumption in slot one. -/
def transfer (r : Slots) : (t : WallTag) → Edge r t → Command → Route r
  | .Seam, _, .Forward => .forward .all none
  | .Handle, _, .Forward => .forward .all none
  | .Boundary, b, .Transform => .forward .all (some b)
  | .Handle, (_,a,e), .Catch => .take .inside a e [.payload,.continuation]
  | _, _, _ => .invalid

abbrev actual (n : Nat) (Key : Type) : Slots :=
  ⟨Key,Boundary n Key,Control.Location n Key,Env n Key⟩

def Keep.save (w : Storage.Window (Cell n Key)) (k : Saved n Key) : Keep → Saved n Key
  | .all => w::k
  | .inside => w.inside k

def Binding.read (d : Item n Key) (k : Saved n Key) : Binding → Work n Key
  | .payload => .value d
  | .continuation => .value (.resume k)

def locals (d : Item n Key) (k : Saved n Key) (env : Env n Key) (args : List Binding) :=
  args.foldr (fun b xs => b.read d k :: xs) env

variable [DecidableEq Key]

def plan (m : Mark n Key) (tag : WallTag) (fields : Edge (actual n Key) tag) : Route (actual n Key) :=
  let visible := (candidate _ tag fields).any (fun k => m.catches k)
  transfer _ tag fields (Control.dispatchTable tag visible)

def choose (m : Mark n Key) : Cell n Key → Route (actual n Key)
  | .boundary b => plan m .Boundary b
  | .handle k _ a e => plan m .Handle (k,a,e)
  | _ => plan m .Seam ()

theorem chosen {m : Mark n Key} (live : m.live) (f : Cell n Key) :
    choose m f = match f with
      | .boundary b => .forward .all (some b)
      | .handle key _ a e =>
        if Capturable [key] m.read then .take .inside a e [.payload,.continuation]
        else .forward .all none
      | _ => .forward .all none := by
  cases f <;> simp only [choose,plan,Control.dispatchTable,Control.lookup₂_eq,candidate,
    Option.any_some,Option.any_none] <;> try rfl
  rename_i key ret arm env
  cases h : m.catches key with
  | false =>
    have miss : ¬ Capturable [key] m.read := mt (Mark.catches_eq live key).mpr (by simp [h])
    rw [ite_eq_right miss]; rfl
  | true => rw [ite_eq_left ((Mark.catches_eq live key).mp h)]; rfl

inductive Stop (n : Nat) (Key : Type) where
  | escape (m : Mark n Key) (d : Item n Key) (k : Saved n Key)
  | enter (s : State n Key)
  | invalid

def Stop.read : Stop n Key → Pulse n Key
  | .escape m d k => .request m.read d k
  | .enter s => .step s
  | .invalid => .error

/-- `count` is the number of descriptors consumed. The native execution
does not need to store this witness. No inner frame of a window is read. -/
def scan (m : Mark n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key) :
    Stop n Key × Nat :=
  match _h : s.cut with
  | none => (.escape m d k,0)
  | some (w,t) =>
    match w.first with
    | none => (.invalid,1)
    | some f =>
      match choose m f with
      | .invalid => (.invalid,1)
      | .take carry a e args =>
        let xs := locals d (carry.save w k) e args
        (.enter ⟨.eval a xs,t⟩,1)
      | .forward carry through =>
        let next := match through with
          | none => m
          | some b => m.cross b
        let (out,count) := scan next d (carry.save w k) t
        (out,count+1)
termination_by s.parts.length
decreasing_by exact Storage.Stack.cut_lt _h

theorem scan_eq (m : Mark n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key)
    (live : m.live) : (scan m d k s).1.read = Physical.dispatch m.read d k s := by
  rw [scan,Physical.dispatch]
  cases cut : s.cut with
  | none => rfl
  | some p =>
    obtain ⟨w,t⟩ := p
    simp only
    have ih := scan_eq m d (w::k) t live
    cases e : w.first with
    | none => rfl
    | some f =>
      simp only [chosen live]
      cases f <;> try exact ih
      case boundary b =>
        have next := scan_eq (m.cross b) d (w::k) t (Mark.cross_live live b)
        rw [Mark.cross_eq] at next
        exact next
      case handle key ret arm env =>
        by_cases ok : Capturable [key] m.read
        · simp only [ite_eq_left ok]
          rfl
        · simp only [ite_eq_right ok]
          exact ih
termination_by s.parts.length
decreasing_by all_goals apply Storage.Stack.cut_lt; assumption

/-- Count window probes separately from the instruction fetch budget.
An escape examines exactly all descriptors. A hit leaves exactly the
untouched outer stack. A malformed descriptor also stops the loop. -/
def Stop.billed (windows probes : Nat) : Stop n Key → Prop
  | .escape m .. => probes = windows ∧ m.live
  | .enter u => probes + u.stack.parts.length = windows
  | .invalid => probes ≤ windows

omit [DecidableEq Key] in
theorem Stop.more {out : Stop n Key} {windows probes : Nat}
    (h : out.billed windows probes) : out.billed (windows+1) (probes+1) := by
  cases out <;> simp only [billed] at *
  · exact ⟨congrArg Nat.succ h.1,h.2⟩
  · omega
  · omega

theorem billed (m : Mark n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key)
    (live : m.live) :
    (scan m d k s).1.billed s.parts.length (scan m d k s).2 := by
  rw [scan]
  split
  next empty => exact ⟨by rw [Storage.Stack.cut_none empty]; rfl,live⟩
  next w t cut =>
    rw [Storage.Stack.cut_some cut,List.length_append,List.length_singleton]
    split
    · exact Nat.le_add_left 1 _
    next f =>
      split
      · exact Nat.le_add_left 1 _
      · exact Nat.add_comm 1 _
      next carry through _ =>
        cases through with
        | none => exact Stop.more (billed m d (carry.save w k) t live)
        | some b => exact Stop.more (billed (m.cross b) d (carry.save w k) t (Mark.cross_live live b))
termination_by s.parts.length
decreasing_by all_goals apply Storage.Stack.cut_lt; assumption

theorem probe_bound (m : Mark n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key)
    (live : m.live) : (scan m d k s).2 ≤ s.parts.length := by
  have bill := billed m d k s live
  cases eq : (scan m d k s).1 <;> rw [eq] at bill <;> simp only [Stop.billed] at bill <;> omega

/-- Compatibility with arbitrary starting debt and a nonempty prefix
of the continuation. This path never assumes the source was raw. -/
def measured (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key) :=
  (scan (pack m) d k s).1.read

theorem measured_eq (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key) :
    measured m d k s = Physical.dispatch m d k s := by
  rw [measured,scan_eq _ _ _ _ (pack_live m),pack_eq]

theorem flat (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key) (s : Stack n Key)
    (vd : d.Valid) (vk : SavedValid k) (vs : StackValid s) :
    (measured m d k s).Valid ∧
    (measured m d k s).read = Flat.scan m d.read (readSaved k) (s.cells.map Cell.read).reverse := by
  rw [measured_eq]
  exact Physical.dispatch_spec _ _ _ _ vd vk vs

/-- Start from the operation identifier alone. No traversal of the
coordinate interface or lookup of a code address occurs on entry. -/
def native (key : Key) (d : Item n Key) (s : Stack n Key) :=
  (scan (zero key) d [] s).1.read

theorem raw_eq (key : Key) (d : Item n Key) (s : Stack n Key) :
    measured (Directed.raw key) d [] s = native key d s := by
  rw [measured,pack_zero,native]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing
