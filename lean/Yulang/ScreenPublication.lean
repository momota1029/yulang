import Std
import Yulang.PaperInputs

/-! A host-side property of a precomputed button table. The VM's input
contains the private state. The current screen supplies the action and
payload, so the witness for a page must retain both. No GUI operation
is added to the core calculus. -/
namespace Yulang.ScreenPublication

variable {X State Screen Button : Type} {size : Nat}

/-- Include the first screen and every subsequent screen. The bit
distinguishes a complete run from rejection of the next button. -/
def trace (step : X → Button → Option X) (view : X → Screen) (x : X) :
    List Button → List Screen × Bool
  | [] => ([view x], true)
  | b :: bs =>
    match step x b with
    | none => ([view x], false)
    | some y =>
      let tail := trace step view y bs
      (view x :: tail.1, tail.2)

/-- If all page edges agree with one live click (including absent
buttons), the published screens agree for any finite sequence, even
when it revisits a page. This assumes the edge check. It does not
verify the Rust enumerator, VM, HTML encoding or DOM. -/
theorem replay (step : State × Screen → Button → Option (State × Screen))
    (frame : Fin size → State × Screen) (next : Fin size → Button → Option (Fin size))
    (edge : ∀ p b, (next p b).map frame = step (frame p) b)
    (p : Fin size) (buttons : List Button) :
    trace next (fun i => (frame i).2) p buttons =
      trace step Prod.snd (frame p) buttons := by
  induction buttons generalizing p with
  | nil => rfl
  | cons b bs ih =>
    cases h : next p b with
    | none => simp [trace, ← edge, h]
    | some q => simp [trace, ← edge, h, ih q]

/-! A free-input app resumes a checked instance. Index the persistent blocks
*after* growing a fresh memory to the saved page count, so a new block
originally contains zeroes. The model assumes identical non-memory state,
faithful encoding of the blocks and an unwound scratch stack with no live
data. It does not model Wasm instructions or compression. -/
namespace Memory

variable {Block : Type} [DecidableEq Block]

def changes (initial ready : Fin size → Block) :
    List (Fin size) → List (Fin size × Block)
  | [] => []
  | i :: rest =>
    if initial i = ready i then changes initial ready rest
    else (i, ready i) :: changes initial ready rest

def read (initial : Fin size → Block) (index : Fin size) :
    List (Fin size × Block) → Block
  | [] => initial index
  | (i, value) :: rest => if i = index then value else read initial index rest

theorem read_changes (initial ready : Fin size → Block) (index : Fin size)
    (indices : List (Fin size)) :
    read initial index (changes initial ready indices) =
      if index ∈ indices then ready index else initial index := by
  induction indices with
  | nil => simp [read, changes]
  | cons i rest ih =>
    by_cases same : i = index
    · subst i
      by_cases equal : initial index = ready index <;> simp [changes, read, ih, equal]
    · simp only [changes]
      split <;> simp [read, ih, same, Ne.symm same]

theorem resume (initial ready : Fin size → Block)
    (step : (Fin size → Block) → Button → Option (Fin size → Block))
    (screen : (Fin size → Block) → Screen) (events : List Button) :
    trace step screen (fun i => read initial i (changes initial ready (List.finRange size))) events =
      trace step screen ready events := by
  have restored : (fun i => read initial i (changes initial ready (List.finRange size))) = ready := by
    funext i
    simp [read_changes]
  rw [restored]

end Memory

/-! An editable paper renders a *complete* input vector, even when only
one field crosses the worker boundary. A matching reply carries changes relative to the
printed page. On the next edit we must also revisit old changed cells that
disappeared from the new changes. An older reply or a rejected edit leaves
the last successful display intact. No syntax or effects are added here.

The positions are those of a checked fixed layout. We assume the same
renderer for both views, faithful encoding, fresh request numbers and atomic
installation. This model does not establish these properties of Rust or the
browser. -/
namespace Paper

/-! The sender and worker agree on the last vector *sent*, even when
rendering that vector failed or its reply was stale. The sender may skip
intermediate drafts. Each field marked `none` keeps its previous value.
Fresh workers start at the original vector. -/
section Inputs

variable {Input : Type} [DecidableEq Input]

def edits (sent draft : Fin size → Input) (i : Fin size) : Option Input :=
  if sent i = draft i then none else some (draft i)

def dispatch (render : (Fin size → Input) → Option Screen) (sent : Fin size → Input)
    (update : Fin size → Option Input) : (Fin size → Input) × Option Screen :=
  let received := fun i => (update i).getD (sent i)
  (received, render received)

theorem dispatch_exact (render : (Fin size → Input) → Option Screen)
    (sent draft : Fin size → Input) :
    dispatch render sent (edits sent draft) = (draft, render draft) := by
  have received : (fun i => (edits sent draft i).getD (sent i)) = draft := by
    funext i
    by_cases h : sent i = draft i <;> simp [edits, h]
  unfold dispatch
  rw [received]

/-! A preset is an optional complete result keyed by the entire input,
including any unchanged text. A hit leaves the worker's draft untouched.
The table agreement premise is required for *every* hit. It does not
follow from comparing a subset of fields or from initial HTML equality. -/
def withPresets (render lookup : (Fin size → Input) → Option Screen)
    (sent : Fin size → Input) : List (Fin size → Input) → List (Option Screen)
  | [] => []
  | draft :: rest =>
    match lookup draft with
    | some screen => some screen :: withPresets render lookup sent rest
    | none =>
      let result := dispatch render sent (edits sent draft)
      result.2 :: withPresets render lookup result.1 rest

theorem withPresets_exact (render lookup : (Fin size → Input) → Option Screen)
    (agree : ∀ draft screen, lookup draft = some screen → render draft = some screen)
    (sent : Fin size → Input) (drafts : List (Fin size → Input)) :
    withPresets render lookup sent drafts = drafts.map render := by
  induction drafts generalizing sent with
  | nil => rfl
  | cons draft rest ih =>
    cases h : lookup draft with
    | none => simp [withPresets, h, dispatch_exact, ih]
    | some screen => simp [withPresets, h, agree draft screen h, ih]

end Inputs

variable {Cell : Type}

private theorem untouched (base : Fin size → Cell) (i : Fin size)
    (changes : List (Fin size × Cell)) (h : i ∉ changes.map Prod.fst) :
    Memory.read base i changes = base i := by
  induction changes with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨j, value⟩ := pair
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Memory.read, Ne.symm h.1, ih h.2]

def install (base : Fin size → Cell) (previous incoming : List (Fin size × Cell))
    (i : Fin size) : Cell :=
  if i ∈ previous.map Prod.fst ∨ i ∈ incoming.map Prod.fst then
    Memory.read base i incoming
  else Memory.read base i previous

theorem install_exact (base : Fin size → Cell) (previous incoming : List (Fin size × Cell)) :
    install base previous incoming = fun i => Memory.read base i incoming := by
  funext i
  unfold install
  split
  · rfl
  · rename_i h
    rw [untouched base i previous (fun hp => h (.inl hp)),
        untouched base i incoming (fun hn => h (.inr hn))]

variable [DecidableEq Cell]

def receive (base : Fin size → Cell) (previous : List (Fin size × Cell))
    (current ticket : Nat) (reply : Option (Fin size → Cell)) : Fin size → Cell :=
  if ticket = current then
    match reply with
    | some view => install base previous (Memory.changes base view (List.finRange size))
    | none => fun i => Memory.read base i previous
  else fun i => Memory.read base i previous

theorem receive_exact (base : Fin size → Cell) (previous : List (Fin size × Cell))
    (current ticket : Nat) (reply : Option (Fin size → Cell)) :
    receive base previous current ticket reply =
      if ticket = current then reply.getD (fun i => Memory.read base i previous)
      else fun i => Memory.read base i previous := by
  by_cases h : ticket = current
  · cases reply with
    | none => simp [receive, h]
    | some view =>
      funext i
      simp [receive, h, install_exact, Memory.read_changes]
  · simp [receive, h]

namespace Bounded

/-- A response can be installed only as one complete group of cells. -/
def collect (cells : Fin size → Option String) : Option (Fin size → String) :=
  if h : ∀ i, (cells i).isSome then some (fun i => (cells i).get (h i)) else none

theorem collect_missing (cells : Fin size → Option String) (i : Fin size)
    (missing : cells i = none) : collect cells = none := by
  unfold collect
  split
  · rename_i h
    simpa [missing] using h i
  · rfl

/-- Delaying the tables does not change the result of a current request.
    A failed load or superseded request keeps the entire previous page.
    Success assumes faithful delivery of the compiled tables. The network,
    script execution, clamping and the DOM are outside this model. -/
theorem deferred_exact {K : Type} [DecidableEq K] (d : Domain K) (x : K → Int)
    (ok : Legal d x) (q : Fin size → Query K) (base : Fin size → String)
    (previous : List (Fin size × String)) (current ticket : Nat) (loaded : Bool) :
    receive base previous current ticket
      (if loaded then collect (fun i => ((q i).compile d (fun _ => none)).select x) else none) =
    if ticket = current ∧ loaded then fun i => (q i).run x
    else fun i => Memory.read base i previous := by
  have selected : (fun i => ((q i).compile d (fun _ => none)).select x) =
      fun i => some ((q i).run x) := by
    funext i
    exact compile_exact d x ok (q i) _ (by simp [Agrees])
  rw [receive_exact, selected]
  cases loaded <;> simp [collect]

/-- In a partially received paper, readiness is per selected result, not
    per file. A change can be shown before the final byte if every result
    it needs is already present. A stale or incomplete selection leaves
    the prior page intact. This assumes that the available entries are
    faithful. Byte decoding and the browser's scheduling are not modeled. -/
theorem partial_exact {K : Type} [DecidableEq K] (d : Domain K) (x : K → Int)
    (ok : Legal d x) (q : Fin size → Query K) (base : Fin size → String)
    (previous : List (Fin size × String)) (current ticket : Nat) (ready : Fin size → Bool) :
    receive base previous current ticket
      (collect (fun i => if ready i then ((q i).compile d (fun _ => none)).select x else none)) =
    if ticket = current ∧ (∀ i, ready i = true) then fun i => (q i).run x
    else fun i => Memory.read base i previous := by
  by_cases all : ∀ i, ready i = true
  · simpa [all] using deferred_exact d x ok q base previous current ticket true
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp all
    rw [collect_missing _ i (by simp [hi])]
    simp [receive, all]

end Bounded
end Paper
end Yulang.ScreenPublication
