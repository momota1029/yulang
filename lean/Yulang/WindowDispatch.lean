import Yulang.WindowSimulation
import Yulang.DispatchKernel

/-!
# From signed capture to a selected activation of a VM request

The common projection is a sequence of *active occurrences*, in order.
For each it records whether a clause for the current operation exists,
and if so whether that occurrence is visible. Equal owner numbers need
not denote the same occurrence. The projection uses the unvisited suffix
too, before any outcome or recorded visits are supplied.

Given agreement of those inputs, an index obtained from the VM search
recovers the entire typed selection, including the immutable continuation
and the remaining outer stack. Crossing a seam or a signed boundary
changes no active index. No Rust program counter is used as a typed body.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Bridge

open Directed OperationalTyping

inductive Site where
  | absent
  | present (clear : Bool)
  deriving DecidableEq, Repr

/-- One-based ordinal among active handlers. Inactive VM windows and
signed transports do not need to occur in one-to-one correspondence. -/
def ordinal : List Site → Option Nat
  | [] => none
  | .present true :: _ => some 1
  | _ :: rest => (ordinal rest).map Nat.succ

theorem ordinal_ne_zero (xs : List Site) : ordinal xs ≠ some 0 := by
  cases xs with
  | nil => simp [ordinal]
  | cons x xs => cases x with
    | absent => simp [ordinal]
    | present b => cases b <;> simp [ordinal]

/-- A declarative account independent of the scanner and of owner IDs. -/
def Earliest (xs : List Site) (i : Nat) :=
  ∃ before after, xs = before ++ .present true :: after ∧
    .present true ∉ before ∧ i = before.length + 1

theorem skip_eq {x : Site} (no : x ≠ .present true) (xs : List Site) :
    ordinal (x :: xs) = (ordinal xs).map Nat.succ := by
  cases x with
  | absent => rfl
  | present b => cases b with
    | false => rfl
    | true => contradiction

theorem earliest (xs : List Site) (i : Nat) : ordinal xs = some i ↔ Earliest xs i := by
  induction xs generalizing i with
  | nil => simp [ordinal, Earliest]
  | cons x xs ih =>
    by_cases hit : x = .present true
    · subst x
      constructor
      · intro h
        cases Option.some.inj h
        exact ⟨[], xs, rfl, by simp, rfl⟩
      · rintro ⟨before, after, split, clear, rfl⟩
        cases before with
        | nil => rfl
        | cons y ys =>
          cases List.cons.inj split |>.1
          exact False.elim (clear (.head _))
    · rw [skip_eq hit, Option.map_eq_some_iff]
      constructor
      · rintro ⟨j, someAt, rfl⟩
        obtain ⟨before, after, split, free, rfl⟩ := (ih j).mp someAt
        exact ⟨x :: before, after, by rw [split]; rfl, by simp [Ne.symm hit, free], rfl⟩
      · rintro ⟨before, after, split, clear, rfl⟩
        cases before with
        | nil => exact False.elim (hit (List.cons.inj split).1)
        | cons y ys =>
          exact ⟨_, (ih _).mpr ⟨ys, after, (List.cons.inj split).2,
            fun mem => clear (.tail _ mem), rfl⟩, rfl⟩

theorem no_match (xs : List Site) : ordinal xs = none ↔ Site.present true ∉ xs := by
  induction xs with
  | nil => simp [ordinal]
  | cons x xs ih => cases x with
    | absent => simp [ordinal, ih]
    | present b => cases b <;> simp [ordinal, ih]

variable {n : Nat} {Atom : Type} {a b s : Shape}

def visible (m : Occurrence n Nat) (key : Nat) : Site :=
  if m.key == key then .present (decide (∀ i, m.weights i = 0)) else .absent

theorem visible_iff (m : Occurrence n Nat) (key : Nat) :
    visible m key = .present true ↔ Capturable [key] m := by
  by_cases eq : m.key = key <;> simp [visible, Capturable, eq]

def signed {a s : Shape} (m : Occurrence n Nat) : Stack n Nat Atom a s → List Site
  | .last _ => []
  | .block _ .seam tail => signed m tail
  | .block _ (.boundary bd) tail => signed (bd.transform m) tail
  | .block _ (.handle key ..) tail => visible m key :: signed m tail

/-- Replay a cut using *only* the selected active ordinal. This operation
neither examines a weight nor repeats an operation-membership test. -/
def cut {a : Shape} (i : Option Nat) (m : Occurrence n Nat) (k : Shot n Nat Atom a) :
    Stack n Nat Atom a s → Option (Selection n Nat Atom s)
  | .last w => if i.isSome then none else some (.outside m (k.inside w))
  | .block w .seam tail => cut i m (k.skip w .seam) tail
  | .block w (.boundary bd) tail => cut i (bd.transform m) (k.skip w (.boundary bd)) tail
  | .block w h@(.handle _ _ arm env) tail =>
      if i = some 1 then some (.caught (k.inside w) arm env tail)
      else cut (i.map Nat.pred) m (k.skip w h) tail

theorem skipped {x : Site} (no : x ≠ .present true) (xs : List Site) :
    ordinal (x :: xs) ≠ some 1 ∧ (ordinal (x :: xs)).map Nat.pred = ordinal xs := by
  rw [skip_eq no]
  have nonzero := ordinal_ne_zero xs
  cases h : ordinal xs with
  | none => exact ⟨by simp, rfl⟩
  | some i => cases i with
    | zero => contradiction
    | succ => exact ⟨by simp, rfl⟩

theorem cut_exact (m : Occurrence n Nat) (k : Shot n Nat Atom a) (stack : Stack n Nat Atom a s) :
    cut (ordinal (signed m stack)) m k stack = some (dispatch m k stack) := by
  induction stack generalizing m with
  | last => rfl
  | block w h tail ih =>
    cases h with
    | seam => exact ih m _
    | boundary bd => exact ih (bd.transform m) _
    | handle key ret arm env =>
      rw [signed, cut, dispatch]
      by_cases hit : Capturable [key] m
      · rw [(visible_iff m key).mpr hit, ordinal, ite_eq_left rfl, ite_eq_left hit]
      · obtain ⟨no, tailAt⟩ := skipped (mt (visible_iff m key).mp hit) (signed m tail)
        rw [ite_eq_right no, ite_eq_right hit, tailAt, ih]

open RequestSearch (Answer Choice hit search)

/-- Count the active windows actually visited, up to and including
the winning occurrence. A miss has no ordinal. -/
def activeCount : List RequestCrossing.Frame → Nat
  | [] => 0
  | ⟨_, .active _⟩ :: fs => activeCount fs + 1
  | _ :: fs => activeCount fs

def selected (fs : List RequestCrossing.Frame) (depth : Nat) (answer : Option Choice) :=
  answer.map (fun _ => activeCount (fs.take depth))

/-- Inspect the full clause suffix at a position, not the selected
entry. Visibility matters only for a frame containing the operation. -/
def actualSite (op cursor : Nat) (u : RequestCrossing.State) (owner : Nat)
    (cs : List RequestCrossing.Clause) : Site :=
  if (cs.zipIdx.drop cursor).any (fun c => c.1.1 == op) then
    .present (!u.hidden.contains owner)
  else .absent

def masked (op : Nat) : Nat → RequestCrossing.State → List RequestCrossing.Frame → List Site
  | _, _, [] => []
  | cursor, s, f :: fs =>
    let u := RequestCrossing.advance op s f
    let rest := masked op 0 u fs
    match f.mode with
    | .active cs => actualSite op cursor u f.owner cs :: rest
    | _ => rest

theorem not_visible (op cursor owner : Nat) (s : RequestCrossing.State)
    (cs : List RequestCrossing.Clause) :
    hit op cursor s ⟨owner,.active cs⟩ = none ↔ actualSite op cursor s owner cs ≠ .present true := by
  rw [RequestSearch.miss_iff]
  by_cases hide : owner ∈ s.hidden
  · simp [actualSite, hide, RequestSearch.Accepts]
    split <;> simp
  · by_cases found : (cs.zipIdx.drop cursor).any (fun c => c.1.1 == op) = true
    all_goals simp [List.any_eq_true] at found
    all_goals simp [actualSite, RequestSearch.Accepts, List.any_eq_true, found, hide]

theorem position (op cursor : Nat) (s : RequestCrossing.State) (fs : List RequestCrossing.Frame) :
    selected fs (search op cursor s fs).1.length (search op cursor s fs).2 =
      ordinal (masked op cursor s fs) := by
  induction fs generalizing cursor s with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨owner, mode⟩ := f
    cases mode with
    | idle =>
      simp only [search, hit, selected, List.length_cons, List.take_succ_cons, activeCount, masked]
      exact ih _ _
    | shallow denied passage =>
      simp only [search, hit, selected, List.length_cons, List.take_succ_cons, activeCount, masked]
      exact ih _ _
    | active cs =>
      let u := RequestCrossing.advance op s ⟨owner,.active cs⟩
      specialize ih 0 u
      have missed := not_visible op cursor owner u cs
      rw [search, masked]
      cases eq : hit op cursor u ⟨owner,.active cs⟩ with
      | some c =>
        have enabled : actualSite op cursor u owner cs = .present true :=
          Decidable.byContradiction (fun bad => by rw [eq] at missed; cases missed.mpr bad)
        simp only [u] at enabled
        simp only [enabled]
        rfl
      | none =>
        have no := missed.mp eq
        simp only [u] at no ih
        simp only [skip_eq no, ← ih]
        simp only [selected, List.length_cons, List.take_succ_cons, activeCount, Option.map_map]
        rfl

variable {op cursor : Nat} {current : RequestCrossing.State} {fs : List RequestCrossing.Frame}
    {m : Occurrence n Nat} {stack : Stack n Nat Atom a s}

def align (op cursor : Nat) (current : RequestCrossing.State) (fs : List RequestCrossing.Frame)
    (m : Occurrence n Nat) (stack : Stack n Nat Atom a s) : Bool :=
  op == m.key && decide (masked op cursor current fs = signed m stack)

/-- Applies also to a retry, where the first clause table starts
at an absolute index rather than at zero. -/
theorem kernel (op cursor : Nat) (state : ActivationMask.Local) (fs : List RequestCrossing.Frame) :
    let stop := DispatchKernel.seek op cursor state 0 fs
    selected fs stop.seen stop.choice =
      ordinal (masked op cursor (ActivationMask.state state) fs) := by
  rw [DispatchKernel.identical]
  change selected _ (RequestDispatch.dispatch ..).seen (RequestDispatch.dispatch ..).choice = _
  rw [RequestDispatch.equivalent]
  simpa only [RequestDispatch.collapse, Nat.zero_add] using position op cursor
    (ActivationMask.state state) fs

/-- Comparison of the two algorithms on aligned
inputs. In particular the answer and the stored continuation at the
same ordinal are recovered even for a repeated static owner. -/
theorem resolve {state : ActivationMask.Local}
    (checked : align op cursor (ActivationMask.state state) fs m stack = true) :
    let stop := DispatchKernel.seek op cursor state 0 fs
    let i := selected fs stop.seen stop.choice
    (∀ r, i = some r ↔ Earliest (signed m stack) r) ∧
    (i = none ↔ Site.present true ∉ signed m stack) ∧
    ∀ k, cut i m k stack = some (dispatch m k stack) := by
  have inputs := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  dsimp only
  rw [kernel, inputs]
  exact ⟨earliest _, no_match _, fun k => cut_exact m k stack⟩

/-- The fresh VM send retains its existing independently specified
answer, state and work bound. The active ordinal also suffices to
perform the very same sequential capture. -/
theorem send (q : HandlerLookup.Request)
    (checked : align q.op 0 (HandlerLookup.begin q) fs m stack = true) :
    let stop := DispatchKernel.send q fs
    HandlerLookup.Specification q.op 0 (HandlerLookup.view q) fs stop ∧
    RequestDispatch.work q.op 0 (HandlerLookup.begin q) fs ≤ RequestDispatch.budget 0 fs ∧
    ∀ k d, ∃ actual, cut (selected fs stop.seen stop.choice) m k stack = some actual ∧
      actual = dispatch m k stack ∧
      Refines (stack.wrap (.ask m d k.cont)) (actual.act d) := by
  have agreement := resolve (state := DispatchKernel.start q) checked
  have guarantee := DispatchKernel.guarantee q fs
  exact ⟨guarantee.1, guarantee.2, fun k d =>
    ⟨_, agreement.2.2 k, rfl, dispatch_correct stack m d k⟩⟩

def activate (current : RequestCrossing.State) : ActivationMask.Local :=
  ⟨.shared current.hidden, current.guards, current.installed⟩

variable {parent : Nat} {sources : List CallbackDenial.GrantSource}
  {prior : List RequestCrossing.Frame} {initial guards : List Nat} {actual : Answer}

/-- The first premise is exactly the sentence emitted by
handlers/observations/search.rs. The second needs independent signed
windows. The current Rust observation does not contain those windows. -/
theorem measured
    (ok : MeasuredRequest.checkAfter parent sources prior op initial guards current
      cursor fs actual = true)
    (paired : align op cursor current fs m stack = true) :
    MeasuredRequest.Certified op cursor (MeasuredRequest.walk op
      (MeasuredRequest.init initial guards (MeasuredRequest.fromLinks parent sources)) prior)
        fs actual ∧
    DispatchKernel.seek op cursor (activate current) 0 fs =
      RequestDispatch.collapse 0 current actual ∧
    selected fs actual.1.length actual.2 = ordinal (signed m stack) ∧
    ∀ k d, ∃ selection, cut (selected fs actual.1.length actual.2) m k stack = some selection ∧
      selection = dispatch m k stack ∧
      Refines (stack.wrap (.ask m d k.cont)) (selection.act d) := by
  have full := MeasuredRequest.checkAfter_exact ok
  have checked : RequestSearch.check op initial guards current cursor fs actual = true :=
    (Bool.and_eq_true_iff.mp ok).2
  have loop := DispatchKernel.observation (x := activate current) initial guards checked
  have eq := kernel op cursor (activate current) fs
  have inputs := of_decide_eq_true (Bool.and_eq_true_iff.mp paired).2
  rw [loop] at eq
  simp only [RequestDispatch.collapse, Nat.zero_add] at eq
  have chosen := eq.trans (congrArg ordinal inputs)
  refine ⟨full, loop, chosen, fun k d => ?_⟩
  rw [chosen]
  exact ⟨_, cut_exact m k stack, rfl, dispatch_correct stack m d k⟩

/-- The existing VM trace format with an additional ordinal check.
This tests the mask side alone. It cannot recover signed transport
from a runtime trace. -/
def checkAfter (parent : Nat) (sources : List CallbackDenial.GrantSource)
    (prior : List RequestCrossing.Frame) (op : Nat) (initial guards : List Nat)
    (current : RequestCrossing.State) (cursor : Nat)
    (fs : List RequestCrossing.Frame) (actual : Answer) : Bool :=
  MeasuredRequest.checkAfter parent sources prior op initial guards current cursor fs actual &&
    decide (selected fs actual.1.length actual.2 = ordinal (masked op cursor current fs))

theorem check_iff :
    checkAfter parent sources prior op initial guards current cursor fs actual = true ↔
      MeasuredRequest.checkAfter parent sources prior op initial guards current cursor fs actual =
        true := by
  rw [checkAfter, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨And.left, fun checked => ⟨checked, ?_⟩⟩
  have searchOk : RequestSearch.check op initial guards current cursor fs actual = true :=
    (Bool.and_eq_true_iff.mp checked).2
  have equal := of_decide_eq_true (Bool.and_eq_true_iff.mp searchOk).2
  rw [← equal]
  exact position op cursor current fs

/-- A reference encoding of a signed stack, assigning a distinct owner
to each *activation*. It runs through the verified DispatchKernel with
no installed callback sources. The shared-code VM can reuse static
owners. That case is covered separately by the input check above. -/
structure Image where
  frames : List RequestCrossing.Frame
  hidden : List Nat

def encode {a s : Shape} (slot : Nat) (m : Occurrence n Nat) : Stack n Nat Atom a s → Image
  | .last _ => ⟨[], []⟩
  | .block _ .seam tail => encode slot m tail
  | .block _ (.boundary bd) tail => encode slot (bd.transform m) tail
  | .block _ (.handle key ..) tail =>
    let more := encode (slot + 1) m tail
    ⟨⟨slot,.active [(key,slot)]⟩ :: more.frames,
     if ∀ i, m.weights i = 0 then more.hidden else slot :: more.hidden⟩

theorem fresh (stack : Stack n Nat Atom a s) (m : Occurrence n Nat) (slot : Nat) :
    ∀ i ∈ (encode slot m stack).hidden, slot ≤ i := by
  induction stack generalizing slot m with
  | last => simp [encode]
  | block w h tail ih =>
    cases h with
    | seam => exact ih m _
    | boundary bd => exact ih (bd.transform m) _
    | handle =>
      intro i mem
      rw [encode] at mem
      dsimp only at mem
      split at mem
      · exact Nat.le_of_succ_le (ih m _ _ mem)
      · rcases List.mem_cons.mp mem with rfl | inTail
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih m _ _ inTail)

theorem encode_exact (stack : Stack n Nat Atom a s) (m : Occurrence n Nat) (slot : Nat)
    (current : RequestCrossing.State)
    (mask : ∀ i, slot ≤ i →
      (i ∈ current.hidden ↔ i ∈ (encode slot m stack).hidden)) :
    masked m.key 0 current (encode slot m stack).frames = signed m stack := by
  induction stack generalizing slot m with
  | last => rfl
  | block w h tail ih =>
    cases h with
    | seam => exact ih m _ mask
    | boundary bd =>
      have same : (bd.transform m).key = m.key := by cases bd <;> rfl
      rw [← same]
      exact ih (bd.transform m) _ mask
    | handle key ret arm env =>
      simp only [encode] at mask ⊢
      have hd : slot ∉ (encode (slot + 1) m tail).hidden :=
        fun mem => Nat.not_succ_le_self _ (fresh tail m _ _ mem)
      have farther (i : Nat) (le : slot + 1 ≤ i) :
          i ∈ current.hidden ↔ i ∈ (encode (slot + 1) m tail).hidden := by
        rw [mask _ (Nat.le_of_succ_le le)]
        split
        · rfl
        · simp [Nat.ne_of_gt le]
      have zero := mask slot (Nat.le_refl _)
      simp only [masked, signed, RequestCrossing.advance]
      rw [ih m (slot+1) farther]
      congr 1
      by_cases all : ∀ i, m.weights i = 0
      · simp [actualSite, visible, zero, all, hd, show key = m.key ↔ m.key = key from eq_comm]
      · simp [actualSite, visible, zero, all, show key = m.key ↔ m.key = key from eq_comm]

def query (image : Image) (op parent : Nat) : HandlerLookup.Request :=
  ⟨op, parent, image.hidden, [], []⟩

theorem encode_aligned (m : Occurrence n Nat) (stack : Stack n Nat Atom a s) (parent : Nat) :
    let image := encode 0 m stack
    align m.key 0 (HandlerLookup.begin (query image m.key parent)) image.frames m stack = true := by
  dsimp only
  rw [align, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨beq_self_eq_true _, encode_exact stack m 0 _ (by intros; rfl)⟩

/-- A total reference translation for arbitrary signed starting
weights, requiring no input agreement premise. This materialized image
is for comparison, not a proposed per-request implementation. -/
theorem generated (m : Occurrence n Nat) (stack : Stack n Nat Atom a s) (parent : Nat) :
    let image := encode 0 m stack
    let q := query image m.key parent
    let out := DispatchKernel.send q image.frames
    HandlerLookup.Specification q.op 0 (HandlerLookup.view q) image.frames out ∧
    RequestDispatch.work q.op 0 (HandlerLookup.begin q) image.frames ≤
      RequestDispatch.budget 0 image.frames ∧
    ∀ k d, ∃ selection, cut (selected image.frames out.seen out.choice) m k stack =
        some selection ∧ selection = dispatch m k stack ∧
      Refines (stack.wrap (.ask m d k.cont)) (selection.act d) :=
  send (query _ _ _) (encode_aligned m stack parent)

/-- The test VM records this bit when it actually cuts a window. The
full input stack was recorded earlier, before the first cut. Recording
one bit per visit distinguishes inactive windows even when multiple
occurrences have the same static handler identifier. -/
def flags : List RequestCrossing.Frame → List Bool
  | [] => []
  | ⟨_, .active _⟩ :: rest => true :: flags rest
  | _ :: rest => false :: flags rest

def observed (active : List Bool) (answer : Option Choice) : Option Nat :=
  answer.map (fun _ => active.count true)

theorem count_flags (fs : List RequestCrossing.Frame) :
    (flags fs).count true = activeCount fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨_, mode⟩ := f
    cases mode <;> simp [flags, activeCount, ih]

def checkVisits (parent : Nat) (sources : List CallbackDenial.GrantSource)
    (prior : List RequestCrossing.Frame) (op : Nat) (initial guards : List Nat)
    (current : RequestCrossing.State) (cursor : Nat)
    (fs : List RequestCrossing.Frame) (actual : Answer) (active : List Bool) : Bool :=
  checkAfter parent sources prior op initial guards current cursor fs actual &&
    decide (active = flags (fs.take actual.1.length))

variable {active : List Bool}

theorem visits (ok : checkVisits parent sources prior op initial guards current cursor fs actual
    active = true) :
    MeasuredRequest.checkAfter parent sources prior op initial guards current cursor fs actual =
      true ∧
    active = flags (fs.take actual.1.length) ∧
    observed active actual.2 = selected fs actual.1.length actual.2 ∧
    observed active actual.2 = ordinal (masked op cursor current fs) := by
  have ⟨checked, bits⟩ := Bool.and_eq_true_iff.mp ok
  have same := of_decide_eq_true bits
  have count : observed active actual.2 = selected fs actual.1.length actual.2 := by
    rw [same, observed, count_flags, selected]
  exact ⟨check_iff.mp checked, same, count,
    count.trans (of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2)⟩

/-- Each successful replay relates the observed occurrence index to
*any* compatible typed stack. The additional signed stack required
here is not obtained from a successful dynamic check. -/
theorem visits_aligned
    (ok : checkVisits parent sources prior op initial guards current cursor fs actual active = true)
    (paired : align op cursor current fs m stack = true) :
    observed active actual.2 = ordinal (signed m stack) ∧
    ∀ k d, cut (observed active actual.2) m k stack = some (dispatch m k stack) ∧
      Refines (stack.wrap (.ask m d k.cont)) ((dispatch m k stack).act d) := by
  have chosen := (visits ok).2.2.2.trans
    (congrArg ordinal (of_decide_eq_true (Bool.and_eq_true_iff.mp paired).2))
  rw [chosen]
  exact ⟨rfl, fun k d => ⟨cut_exact _ _ _, dispatch_correct stack m d k⟩⟩

end Yulang.UnifiedInference.SequentialExecution.Windows.Bridge
