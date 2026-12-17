import Yulang.WindowScriptCuts

/-!
# Restoration of ordinary Script windows

A host reply puts back every skipped window. A continuation application
has already installed its own active or shallow frame when restoration
begins. The two special paths can rebind a pending context or the argument
of a reply. Only the first saved window can then be replaced. Body cells,
register snapshots and repeated arithmetic inside a context are outside
this projection.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script

open ArrowPackets
open RequestSearch (Choice Answer)

inductive Action where
  | host
  | resume (owner : Nat) (active context arguments : Bool)

structure Shot where
  action : Action
  input : Layout
  supplied : Blocks
  allocation : Nat
  result : Layout
  intact : Blocks

def belongs (w : Window) (owner : Nat) (kind : ShapeTag) :=
  w.first.any fun x => x.2.1 == owner && x.2.2 == kind

def Action.installed (choice : Option Choice) (s : Stack) : Action → Bool
  | .host => choice.isNone && s.parts.isEmpty
  | .resume owner active _ _ =>
    choice.any (fun c => c.1 == owner) &&
    s.parts.getLast?.any (fun w => belongs w owner (if active then .active else .shallow))

structure Rebind where
  retire : Option Window
  newHead : Option CellStamp
  suffix : Saved

/-- Pending contexts can be adjacent and coalesced. A new installation
around an interrupted argument supplies new lexical parameters. -/
def adjust (id : Nat) (k : Saved) : Action → Rebind
  | .host => ⟨none,none,k⟩
  | .resume owner _ context arguments =>
    if context then
      let x : CellStamp := (id,owner,.pending)
      match k with
      | w :: rest =>
        if w.hi - w.lo = 1 && belongs w owner .pending then ⟨some w,some x,rest⟩
        else ⟨none,some x,k⟩
      | [] => ⟨none,some x,[]⟩
    else
      match k with
      | w :: rest =>
        if arguments && belongs w owner .reply then ⟨some w,some (id,owner,.reply),rest⟩
        else ⟨none,none,k⟩
      | [] => ⟨none,none,[]⟩

def Rebind.install (s : Stack) (p : Rebind) : Stack :=
  let temp := match p.newHead with
    | some x => s.delimiter x
    | none => s
  temp.restore p.suffix

def Rebind.extra (p : Rebind) : Saved :=
  (p.newHead.map fun x => (⟨#[x],0,1⟩ : Window)).toList

theorem original (a : Action) (id : Nat) (k : Saved) :
    (adjust id k a).retire.toList ++ (adjust id k a).suffix = k := by
  cases a with
  | host => rfl
  | resume o w c args =>
    cases c <;> cases k <;> simp only [adjust,Bool.false_eq_true,ite_false,ite_true] <;>
      first | rfl | split <;> rfl

theorem Rebind.order (p : Rebind) (s : Stack) :
    (p.install s).parts = s.parts ++ p.extra ++ p.suffix := by
  rw [install,Storage.Stack.restore_parts]
  cases h : p.newHead with
  | none => simp [extra,h]
  | some x =>
    have del : (s.delimiter x).parts = s.parts ++ [⟨#[x],0,1⟩] := by
      simp [Storage.Stack.delimiter,Storage.Stack.push,Storage.Stack.parts,
        Storage.Stack.seal,Storage.Stack.fresh_frozen,Storage.Stack.old_frozen]
    simp [extra,h,del]

theorem Rebind.contents (p : Rebind) (s : Stack) :
    (p.install s).cells = s.cells ++ p.newHead.toList ++ Storage.saved p.suffix := by
  rw [install,Storage.Stack.restore_eq]
  cases p.newHead <;> simp [Storage.Stack.delimiter_eq]

def disjoint (id : Nat) (xs : Saved) : Bool :=
  !(xs.any fun w => w.frames.any fun c => c.1 == id)

def safe (s : Stack) (k : Saved) (p : Rebind) :=
  p.retire.all (fun w => w.hi - w.lo == 1) &&
  p.newHead.all (fun x => disjoint x.1 (s.parts ++ k))

def checkShot (choice : Option Choice) (k : Blocks) (u : Shot) :=
  let s := stack u.input
  let p := adjust u.allocation (saved k) u.action
  decide (u.supplied = k ∧ u.intact = k) && valid s.parts &&
    u.action.installed choice s && safe s (saved k) p &&
    decide (u.result = layout (p.install s))

variable {choice : Option Choice} {k : Blocks} {u : Shot}

structure Restored (choice : Option Choice) (k : Blocks) (u : Shot) : Prop where
  supplied : u.supplied = k
  immutable : u.intact = k
  installation : u.action.installed choice (stack u.input) = true
  fixed : safe (stack u.input) (saved k) (adjust u.allocation (saved k) u.action) = true
  valid : (stack u.result).Valid (fun _ => True)
  exact : stack u.result =
    (adjust u.allocation (saved k) u.action).install (stack u.input)

theorem restored_shot (readyK : Storage.Ready (fun _ => True) (saved k))
    (ok : checkShot choice k u = true) : Restored choice k u := by
  simp only [checkShot,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨given,intact⟩,start⟩,set⟩,safe⟩,after⟩ := ok
  refine ⟨given,intact,set,safe,?_,by rw [after,decode]⟩
  rw [after,decode,Rebind.install]
  apply Storage.Stack.restore_valid
  · have h : (stack u.input).Valid (fun _ => True) := ready start
    split
    · exact Storage.Stack.delimiter_valid h trivial
    · exact h
  · have decomposition := original u.action u.allocation (saved k)
    exact fun w mem => readyK w (decomposition ▸ List.mem_append_right _ mem)

/-- Each shot carries its own caller. A previously observed shot imposes
no state, budget, caller or consumption constraint on a later one. -/
theorem windows (h : Restored choice k u) :
    let p := adjust u.allocation (saved k) u.action
    saved k = p.retire.toList ++ p.suffix ∧
    (stack u.result).parts = (stack u.input).parts ++ p.extra ++ p.suffix ∧
    (stack u.result).cells = (stack u.input).cells ++ p.newHead.toList ++ Storage.saved p.suffix := by
  rw [h.exact]
  exact ⟨(original ..).symm,Rebind.order ..,Rebind.contents ..⟩

theorem shared {v : Shot} (a : Restored choice k u) (b : Restored choice k v) :
    u.supplied = v.intact ∧ u.intact = v.supplied := by
  exact ⟨a.supplied.trans b.immutable.symm,a.immutable.trans b.supplied.symm⟩

/-- One record for the original send or cursor retry, plus all observed
uses of that particular capture. This strengthens `Origins.check` without
sampling visits, assuming execution success or requiring any resumption. -/
def check (src : Origins.Source) (slots : List Origins.Slot)
    (links : List CallbackDenial.GrantSource) (prior : List ScriptEdge)
    (op : Nat) (hidden guards : List Nat) (current : Mask) (cursor : Nat)
    (fs : List ScriptEdge) (actual : Answer) (active : List Bool) (q : Cuts)
    (uses : List Shot) : Bool :=
  Origins.check src slots links prior op hidden guards current cursor fs actual active &&
    checkCuts q prior op cursor current fs actual &&
    uses.all (checkShot actual.2 q.retained)

variable {src : Origins.Source} {slots : List Origins.Slot}
    {links : List CallbackDenial.GrantSource} {prior fs : List ScriptEdge}
    {op cursor : Nat} {hidden guards : List Nat} {current : Mask}
    {actual : Answer} {active : List Bool} {q : Cuts} {uses : List Shot}

theorem verified
    (ok : check src slots links prior op hidden guards current cursor fs actual active q uses = true) :
    Origins.check src slots links prior op hidden guards current cursor fs actual active = true ∧
    CheckedCuts q prior op cursor current fs actual ∧
    ∀ a ∈ uses, Restored actual.2 q.retained a := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨old,sample⟩,shots⟩ := ok
  have cuts := cut_exact sample
  exact ⟨old,cuts,fun a mem => restored_shot cuts.kept (shots a mem)⟩

/-- The index in this theorem counts active frames actually traversed.
The supplied static owner alone cannot identify an activation in a
recursive execution. The typed comparison is operation specific and
does not claim that every native register represents a source value. -/
theorem replay {n : Nat}
    (ok : check src slots links prior op hidden guards current cursor fs actual active q uses = true)
    (coord : Nat → Fin n) (debt : Fin n → Int) (body : Origins.Route → Origins.Body n Atom s) :
    let pos := Bridge.observed active actual.2
    let o : Directed.Occurrence n Nat := ⟨op,debt⟩
    let rs := Origins.derive src links prior op cursor fs
    let found := Bridge.ordinal
      (sites coord (ArrowPackets.Windows.Bytecode.Physical.Routing.pack o) rs)
    let comparison := Origins.assemble coord body op rs
    CheckedCuts q prior op cursor current fs actual ∧
    (∀ a ∈ uses, Restored actual.2 q.retained a) ∧
    (pos = found ↔ Compatible coord o pos rs) ∧
    (∀ i, found = some i ↔ Bridge.Earliest (Bridge.signed o comparison) i) ∧
    ∀ k d, Bridge.cut found o k comparison = some (dispatch o k comparison) ∧
      Refines (comparison.wrap (.ask o d k.cont)) ((dispatch o k comparison).act d) := by
  obtain ⟨old,cuts,shots⟩ := verified ok
  exact ⟨cuts,shots,measured coord old debt body⟩


/-- A changed restoration result or a mutated saved continuation is
detected for every choice of caller, including a multi-shot use with a
different current activation. -/
theorem detects_shot {v : Shot} (ok : checkShot choice k u = true)
    (instruction : v.action = u.action) (caller : v.input = u.input)
    (fresh : v.allocation = u.allocation) :
    checkShot choice k v = true ↔
      v.supplied = k ∧ v.intact = k ∧ v.result = u.result := by
  simp only [checkShot,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,start⟩,set⟩,safe⟩,after⟩ := ok
  simp only [checkShot,instruction,caller,fresh,Bool.and_eq_true,decide_eq_true_eq,
    start,set,safe,after,and_true,and_assoc]

end Yulang.UnifiedInference.SequentialExecution.Windows.Script
