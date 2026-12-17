import Yulang.WindowScriptSparse

/-!
# Physical cuts in ordinary Script dispatch

The head mode, owner and complete operation table come from the ordinary
Script observation. In addition each allocation receives an opaque local
number. Its inspected cells are projected to their owner and mode, without
serializing variables or closures. The windows retain both slice endpoints.

The ordinary VM saves a skipped descriptor intact. On a hit it drops the
entire active window. This is checked only when the delimiter occupies that
window alone, so the saved continuation agrees with `Window.inside`.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script

open ArrowPackets
abbrev ScriptEdge := RequestCrossing.Frame
abbrev Mask := RequestCrossing.State
open RequestSearch (Choice Answer)

inductive ShapeTag where
  | active | shallow | reply | pending | repeat | value | answer
  deriving DecidableEq

/-- Buffer identifier, code owner and discriminant. -/
abbrev CellStamp := Nat × Nat × ShapeTag
abbrev Buffer := List CellStamp
structure Chunk where
  lo : Nat
  hi : Nat
  cells : Buffer
  deriving DecidableEq
abbrev Blocks := List Chunk
structure Layout where
  fresh : Buffer
  old : Blocks
  deriving DecidableEq

abbrev Window := Storage.Window CellStamp
abbrev Saved := Storage.Saved CellStamp
abbrev Stack := Storage.Stack CellStamp

def window (x : Chunk) : Window := ⟨x.cells.toArray, x.lo, x.hi⟩
def saved (xs : Blocks) : Saved := xs.map window
def stack (x : Layout) : Stack := ⟨x.fresh.toArray,(saved x.old).toArray⟩

def chunk (w : Window) : Chunk := ⟨w.lo,w.hi,w.frames.toList⟩
def blocks (xs : Saved) : Blocks := xs.map chunk
def layout (s : Stack) : Layout := ⟨s.fresh.toList,blocks s.old.toList⟩

theorem invert (w : Window) : window (chunk w) = w := by simp [window,chunk]

theorem unpack (xs : Saved) : saved (blocks xs) = xs := by
  simp [saved,blocks,List.map_map,Function.comp_def,invert]

theorem decode (s : Stack) : stack (layout s) = s := by simp [stack,layout,unpack]

def aligned (w : Window) (f : ScriptEdge) : Bool :=
  w.first.any fun cell =>
    cell.2.1 == f.owner && match f.mode,cell.2.2 with
      | .active _, .active | .shallow .., .shallow => true
      | .idle, .reply | .idle, .pending | .idle, .repeat | .idle, .value | .idle, .answer => true
      | _, _ => false

def matchHeads : Saved → List ScriptEdge → Bool
  | [],[] => true
  | w :: ws, f :: fs => aligned w f && matchHeads ws fs
  | _, _ => false

def valid (xs : Saved) : Bool := xs.all fun w => w.lo < w.hi && w.hi ≤ w.frames.size

theorem ready {xs : Saved} (h : valid xs = true) : Storage.Ready (fun _ => True) xs := by
  intro w mem
  have ok := List.all_eq_true.mp h w mem
  simp at ok
  exact ⟨ok.1,ok.2, trivial⟩

/-- Order is top-first for inspected heads, bottom-first for `retained`.
Input and exit are independent snapshots of the private buffer plus old
windows. A rejected arm may already have saved a nonempty prefix. -/
structure Cuts where
  input : Layout
  prior : Blocks
  visited : Blocks
  retained : Blocks
  outside : Layout

structure Outcome where
  visits : Saved
  retained : Saved
  outside : Stack
  answer : Answer

def Outcome.push (y : Outcome) (w : Window) (i : Nat) (u : Mask) : Outcome :=
  { y with visits := w :: y.visits, answer := ((i,u) :: y.answer.1,y.answer.2) }

/-- Drive actual cuts with `ActivationMask` and the indexed clause cursor.
The number of visits and hits is determined by the inputs. -/
def seek (op : Nat) :
    Nat → ActivationMask.Local → List ScriptEdge → Stack → Saved → Option Outcome
  | _, _, [], s, k =>
    if s.cut.isNone then some ⟨[],k,s,([],none)⟩ else none
  | cursor, current, f :: fs, s, k => do
    let (w,t) ← s.cut
    let next := ActivationMask.advance op current f
    let state := ActivationMask.state next
    match ClauseCursor.probe op cursor state f with
    | some c =>
      if w.hi - w.lo = 1 then some ⟨[w],k,t,([(f.owner,state)],some c)⟩ else none
    | none => return (← seek op 0 next fs t (w::k)).push w f.owner state

/-- The winning delimiter is the final visit. All descriptors skipped
before it are still live and preserve both endpoints. On exhaustion,
even the last descriptor is retained. -/
structure Split (s : Stack) (k : Saved) (y : Outcome) : Prop where
  input : s.parts = y.outside.parts ++ y.visits.reverse
  ticks : y.answer.1.length = y.visits.length
  escape : y.answer.2 = none →
    y.outside.parts = [] ∧ y.retained = y.visits.reverse ++ k
  caught : ∀ c, y.answer.2 = some c →
    ∃ skipped w, y.visits = skipped ++ [w] ∧
      y.retained = skipped.reverse ++ k ∧ y.retained = w.inside (skipped.reverse ++ k)

variable {s t : Stack} {w : Window} {k : Saved} {y : Outcome}

theorem Split.step (cut : s.cut = some (w,t)) (h : Split t (w :: k) y) (i : Nat) (u : Mask) :
    Split s k (y.push w i u) := by
  constructor
  · simp [Storage.Stack.cut_some cut,h.input,Outcome.push]
  · exact congrArg Nat.succ h.ticks
  · intro miss
    obtain ⟨endpoints,saved⟩ := h.escape miss
    exact ⟨endpoints,by simp [Outcome.push,saved]⟩
  · intro c hit
    obtain ⟨xs,last,visits,kept,inside⟩ := h.caught c hit
    refine ⟨w :: xs,last,?_,?_,?_⟩
    · simp [Outcome.push,visits]
    · simp [Outcome.push,kept]
    · simpa [Outcome.push] using inside

variable {op cursor : Nat} {current : ActivationMask.Local} {fs : List ScriptEdge}

theorem execution (ok : seek op cursor current fs s k = some y) :
    y.answer = RequestSearch.search op cursor (ActivationMask.state current) fs ∧
    Split s k y := by
  induction fs generalizing cursor current s k y with
  | nil =>
    cases cut : s.cut with
    | some v => simp [seek,cut] at ok
    | none =>
      simp [seek,cut] at ok
      subst y
      exact ⟨rfl,by simp,rfl,fun _ => ⟨Storage.Stack.cut_none cut,rfl⟩,by simp⟩
  | cons f fs ih =>
    rw [seek] at ok
    obtain ⟨⟨x,t⟩,cut,rest⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at rest
    rw [RequestSearch.search,← ActivationMask.advance_exact]
    let u := ActivationMask.advance op current f
    cases found : ClauseCursor.probe op cursor (ActivationMask.state u) f with
    | some c =>
      simp only [u,found] at rest
      split at rest
      next single =>
        cases rest
        rw [← ClauseCursor.probe_eq,found]
        exact ⟨rfl,Storage.Stack.cut_some cut,rfl,by simp,
          fun _ _ => ⟨[],x,rfl,rfl,by simp [Storage.Window.inside,single]⟩⟩
      contradiction
    | none =>
      simp only [u,found] at rest
      obtain ⟨res,go,tail⟩ := Option.bind_eq_some_iff.mp rest
      cases tail
      obtain ⟨right,split⟩ := ih go
      rw [← ClauseCursor.probe_eq,found]
      exact ⟨by simp [Outcome.push,right],split.step cut _ _⟩

theorem Split.ready (h : Split s k y)
    (start : s.Valid (fun _ => True)) (prior : Storage.Ready (fun _ => True) k) :
    y.outside.Valid (fun _ => True) ∧ Storage.Ready (fun _ => True) y.retained := by
  rw [Storage.Stack.Valid,h.input] at start
  have old : Storage.Ready (fun _ => True) (y.visits.reverse ++ k) := by
    intro z mem
    rcases List.mem_append.mp mem with a | b
    · exact start z (List.mem_append_right _ a)
    · exact prior z b
  refine ⟨fun z mem => start z (List.mem_append_left _ mem),?_⟩
  cases eq : y.answer.2 with
  | none => rw [(h.escape eq).2]; exact old
  | some c =>
    obtain ⟨xs,z,visits,kept,_⟩ := h.caught c eq
    rw [visits,List.reverse_append,List.reverse_singleton] at old
    rw [kept]
    exact fun x mem => old x (.tail _ mem)

theorem Split.each (h : Split s k y) (i : Nat) (bound : i < y.visits.length) :
    y.visits[i]? = s.parts.reverse[i]? := by
  simp [h.input,List.getElem?_append_left bound]

def recordedCuts (q : Cuts) (actual : Answer) (y : Outcome) : Bool :=
  decide (actual = y.answer ∧ q.visited = blocks y.visits ∧
    q.retained = blocks y.retained ∧ q.outside = layout y.outside)

def checkCuts (q : Cuts) (prior : List ScriptEdge) (op cursor : Nat) (state : Mask)
    (fs : List ScriptEdge) (actual : Answer) : Bool :=
  let s := stack q.input
  let k := saved q.prior
  valid s.parts && valid k &&
    matchHeads s.parts.reverse fs && matchHeads k.reverse prior &&
    (seek op cursor (Bridge.activate state) fs s k).any (recordedCuts q actual)

/-- A successful replay identifies every probed descriptor and the
*complete* suspended and outer windows. Inactive frames which share an
owner with a later handler are counted separately. -/
structure CheckedCuts (q : Cuts) (prior : List ScriptEdge) (op cursor : Nat) (state : Mask)
    (fs : List ScriptEdge) (actual : Answer) : Prop where
  heads : matchHeads (stack q.input).parts.reverse fs = true
  earlier : matchHeads (saved q.prior).reverse prior = true
  actualRun : seek op cursor (Bridge.activate state) fs (stack q.input) (saved q.prior) =
    some ⟨saved q.visited,saved q.retained,stack q.outside,actual⟩
  selects : actual = RequestSearch.search op cursor state fs
  separation : Split (stack q.input) (saved q.prior)
    ⟨saved q.visited,saved q.retained,stack q.outside,actual⟩
  below : (stack q.outside).Valid (fun _ => True)
  kept : Storage.Ready (fun _ => True) (saved q.retained)

theorem cut_exact {q : Cuts} {prior : List ScriptEdge} {state : Mask} {actual : Answer}
    (ok : checkCuts q prior op cursor state fs actual = true) :
    CheckedCuts q prior op cursor state fs actual := by
  simp only [checkCuts,Bool.and_eq_true,Option.any_eq_true,recordedCuts,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨input,priorOK⟩,heads⟩,old⟩,y,run,rfl,seen,keep,rest⟩ := ok
  obtain ⟨search,split⟩ := execution run
  have valid := split.ready (ready input) (ready priorOK)
  refine ⟨heads,old,?_,search,?_,?_,?_⟩
  all_goals simp only [seen,keep,rest,decode,unpack]
  · exact run
  · exact split
  · exact valid.1
  · exact valid.2


/-- For fixed inputs the observed visits, addresses, captured array list
and outer layout are unique. A changed slice endpoint or allocation is
rejected even if the operation and selected address are unchanged. -/
theorem detects {q v : Cuts} {prior : List ScriptEdge} {state : Mask} {actual other : Answer}
    (ok : checkCuts q prior op cursor state fs actual = true)
    (start : v.input = q.input) (saved : v.prior = q.prior) :
    checkCuts v prior op cursor state fs other = true ↔ other = actual ∧ v = q := by
  constructor
  · intro test
    simp only [checkCuts,start,saved,Bool.and_eq_true,Option.any_eq_true,recordedCuts,
      decide_eq_true_eq] at ok test
    obtain ⟨_,a,left,rfl,seen,kept,outside⟩ := ok
    obtain ⟨_,b,right,rfl,seen',kept',outside'⟩ := test
    obtain rfl := Option.some.inj (left.symm.trans right)
    refine ⟨rfl,?_⟩
    cases q
    cases v
    simp_all only [and_self]
  · rintro ⟨rfl,rfl⟩
    exact ok

end Yulang.UnifiedInference.SequentialExecution.Windows.Script
