import Fresh.ScriptPermission
import Yulang.CallbackDenial
import Yulang.RustVisibility

/-!
§5.4. A send supplies the initial mask of the current activation. A
procedure delimiter can release an installation for the caller. The same
owner identifier can then denote a different, visible activation.

One step consumes an observed window head. Matching a closure against a
saved caller uses its allocation identity, never its code label. The
identities and slot contents themselves are inputs.
-/
namespace Yulang.RequestCrossing

open CallbackDenial (Window Installation Eligible cross cross_iff)

structure State where
  hidden : List Nat
  guards : List Nat
  installed : List Installation
  deriving DecidableEq

abbrev Clause := Nat × Nat
abbrev Intervening := Nat × List Nat

inductive Boundary where
  | plain
  | resume (between : List Intervening)
  | invoke (between : List Nat) (caller : Option Window) (protections : List Intervening)

inductive Mode where
  | active (clauses : List Clause)
  | shallow (hidden : List (Nat × Nat)) (boundary : Boundary)
  | idle

structure Frame where
  owner : Nat
  mode : Mode

def add (old ids : List Nat) : List Nat :=
  ids.foldl (fun xs i => if xs.contains i then xs else xs ++ [i]) old

theorem add_mem (old ids : List Nat) (i : Nat) :
    i ∈ add old ids ↔ i ∈ old ∨ i ∈ ids := by
  induction ids generalizing old with
  | nil => simp [add]
  | cons j js ih =>
    rw [add, List.foldl_cons, ← add, ih]
    by_cases h : j ∈ old
    · by_cases e : i = j
      · simp [e,h]
      · simp [e,h]
    · simp [h, or_assoc]

def resumeMask (guards : List Nat) (between : List Intervening) : List Nat :=
  between.filterMap fun (id,scopes) =>
    if RustVisibility.checkBlock scopes guards then some id else none

def Blocks (guards scopes : List Nat) : Prop :=
  guards = [] ∨ ∃ id ∈ guards, id ∈ scopes

theorem resume_mem (guards : List Nat) (between : List Intervening) (i : Nat) :
    i ∈ resumeMask guards between ↔ ∃ scopes, (i,scopes) ∈ between ∧ Blocks guards scopes := by
  have block (scopes : List Nat) :
      RustVisibility.checkBlock scopes guards = true ↔ Blocks guards scopes := by
    change (guards.isEmpty || guards.any fun n => scopes.contains n) = true ↔ _
    simp [Blocks, List.any_eq_true]
  simp [resumeMask, List.mem_filterMap, block]
  constructor
  · rintro ⟨_, bs, mem, hit, rfl⟩
    exact ⟨bs, mem, hit⟩
  · rintro ⟨bs, mem, hit⟩
    exact ⟨i, bs, mem, hit, rfl⟩

def guardsAt (op : Nat) (protections : List Intervening) (old : List Nat) : List Nat :=
  old ++ ((protections.lookup op).getD []).filter fun i => !old.contains i

theorem guards_mem (op : Nat) (ps : List Intervening) (old : List Nat) (i : Nat) :
    i ∈ guardsAt op ps old ↔ i ∈ old ∨ i ∈ (ps.lookup op).getD [] := by
  by_cases h : i ∈ old <;> simp [guardsAt, h]

/-- Each intervening site denotes a fresh activation. Transfer the
protection of the origin through this boundary, discarding stale answers
for the previous activation even when the crossing is unrestricted.
A restriction explicitly imposed here is added by `advance` last. -/
def update (op owner : Nat) (s : State) : Boundary → State
  | .plain => s
  | .resume between =>
    let outside := s.hidden.filter fun id => !(between.map Prod.fst).contains id
    if s.hidden.contains owner then
      { s with hidden := add outside (resumeMask s.guards between) }
    else { s with hidden := outside }
  | .invoke between window protections =>
    let guards := guardsAt op protections s.guards
    if s.hidden.contains owner then
      let (visible, installed) := cross owner window s.installed
      let hidden := if visible then s.hidden.filter fun i => !between.contains i
                    else add s.hidden between
      ⟨hidden,guards,installed⟩
    else { s with guards, hidden := s.hidden.filter fun i => !between.contains i }

def conceal (op : Nat) (hs : List (Nat × Nat)) : List Nat :=
  hs.filterMap fun (key,id) => if key == op then some id else none

theorem conceal_mem (op : Nat) (hs : List (Nat × Nat)) (i : Nat) :
    i ∈ conceal op hs ↔ (op,i) ∈ hs := by simp [conceal, List.mem_filterMap]

def advance (op : Nat) (s : State) (f : Frame) : State :=
  match f.mode with
  | .shallow hs b =>
    let u := update op f.owner s b
    { u with hidden := add u.hidden (conceal op hs) }
  | _ => s

variable {op owner i : Nat} {s : State} {hs : List (Nat × Nat)}
  {between : List Nat} {window : Option Window} {ps : List Intervening}

theorem hidden (op owner i : Nat) (s : State) (hs : List (Nat × Nat)) (b : Boundary) :
    i ∈ (advance op s ⟨owner, .shallow hs b⟩).hidden ↔
    i ∈ (update op owner s b).hidden ∨ (op,i) ∈ hs := by
  simp [advance, add_mem, conceal_mem]

theorem resume (op owner i : Nat) (s : State) (hs : List (Nat × Nat)) (bs : List Intervening) :
    i ∈ (advance op s ⟨owner, .shallow hs (.resume bs)⟩).hidden ↔
      (i ∈ s.hidden ∧ i ∉ bs.map Prod.fst ∨
        owner ∈ s.hidden ∧ ∃ scopes, (i,scopes) ∈ bs ∧ Blocks s.guards scopes) ∨
      (op,i) ∈ hs := by
  rw [hidden]
  by_cases h : owner ∈ s.hidden <;> simp [update, h, add_mem, resume_mem]

theorem invoke (op owner i : Nat) (s : State) (hs : List (Nat × Nat))
    (between : List Nat) (window : Option Window) (ps : List Intervening) :
    i ∈ (advance op s ⟨owner, .shallow hs (.invoke between window ps)⟩).hidden ↔
      (if i ∈ between then
         owner ∈ s.hidden ∧ ¬∃ e ∈ s.installed, Eligible owner window e
       else i ∈ s.hidden) ∨ (op,i) ∈ hs := by
  rw [hidden, ← cross_iff]
  by_cases hit : owner ∈ s.hidden
  · cases yes : (cross owner window s.installed).1 <;> by_cases mid : i ∈ between <;>
      simp [update, hit, yes, mid, add_mem]
  · by_cases mid : i ∈ between <;> simp [update, hit, mid]

theorem invoke_guards (op owner i : Nat) (s : State) (hs : List (Nat × Nat))
    (between : List Nat) (window : Option Window) (ps : List Intervening) :
    i ∈ (advance op s ⟨owner, .shallow hs (.invoke between window ps)⟩).guards ↔
      i ∈ s.guards ∨ i ∈ (ps.lookup op).getD [] := by
  by_cases hit : owner ∈ s.hidden <;> simp [advance, update, hit, guards_mem]

theorem invoke_installations (op owner : Nat) (s : State) (hs : List (Nat × Nat))
    (between : List Nat) (window : Option Window) (ps : List Intervening) :
    (advance op s ⟨owner, .shallow hs (.invoke between window ps)⟩).installed =
      if owner ∈ s.hidden then (cross owner window s.installed).2 else s.installed := by
  by_cases hit : owner ∈ s.hidden <;> simp [advance, update, hit]

/-- The callee's mask alone cannot hide the caller. An explicit
operation-specific protection at this crossing still has priority. -/
theorem released (blocked : owner ∈ s.hidden) (mid : i ∈ between)
    (opened : ∃ e ∈ s.installed, Eligible owner window e) (clear : (op,i) ∉ hs) :
    i ∉ (advance op s ⟨owner, .shallow hs (.invoke between window ps)⟩).hidden := by
  rw [invoke]
  simp [blocked, mid, opened, clear]

/-- Apply the earlier recursive rule to the caller's remaining mask.
The sites in the interval belong to the callee until the crossing, even
when a caller reuses the same code. -/
theorem activation (op owner i : Nat) (s : State) (hs : List (Nat × Nat))
    (between : List Nat) (window : Option Window) (ps : List Intervening)
    (blocked : owner ∈ s.hidden) :
    i ∈ (advance op s ⟨owner, .shallow hs (.invoke between window ps)⟩).hidden ↔
      i ∈ Fresh.ScriptPermission.cross (!(cross owner window s.installed).1)
        between (s.hidden.filter fun id => !between.contains id) ∨ (op,i) ∈ hs := by
  rw [invoke, ← cross_iff]
  cases h : (cross owner window s.installed).1 <;> by_cases mid : i ∈ between <;>
    simp [Fresh.ScriptPermission.cross, mid, blocked]

theorem resumption_visible {bs : List Intervening} (mid : i ∈ bs.map Prod.fst) (clear : (op,i) ∉ hs)
    (unblocked : owner ∉ s.hidden) :
    i ∉ (advance op s ⟨owner, .shallow hs (.resume bs)⟩).hidden := by
  rw [resume]
  simp [mid, clear, unblocked]

end Yulang.RequestCrossing
