/-! Rebinding a manuscript and reusing paragraph-local work.

K includes the program prefix, render calls, scopes and expression syntax.
Only site strings, text and closed formula payloads can vary. The second
stage knows nothing about the script. It matches the actual inputs to line
preparation, including the font data and geometry. Pagination is downstream.
-/
namespace Yulang.ManuscriptEdits

variable {K P L R : Type}

inductive Piece (K : Type) where
  | fixed (code : K)
  | text (site value : String)
  | formula (kind : K) (site value : String)
  | embed (code : K) (site : String)

inductive Shape (K : Type) where
  | fixed (code : K)
  | text
  | formula (kind : K)
  | embed (code : K)
deriving DecidableEq

def shape : Piece K → Shape K
  | .fixed k => .fixed k
  | .text .. => .text
  | .formula k .. => .formula k
  | .embed k _ => .embed k

def inputs : Piece K → List String
  | .fixed _ => []
  | .text s x | .formula _ s x => [s, x]
  | .embed _ s => [s]

def bindSlots : List (Shape K) → List String → Option (List (Piece K))
  | [], [] => some []
  | .fixed k :: rest, xs => List.cons (.fixed k) <$> bindSlots rest xs
  | .text :: rest, s :: x :: xs => List.cons (.text s x) <$> bindSlots rest xs
  | .formula k :: rest, s :: x :: xs => List.cons (.formula k s x) <$> bindSlots rest xs
  | .embed k :: rest, s :: xs => List.cons (.embed k s) <$> bindSlots rest xs
  | _, _ => none

theorem rebind (old : List (Shape K)) (fresh : List (Piece K))
    (matchKey : old = fresh.map shape) :
    bindSlots old (fresh.flatMap inputs) = some fresh := by
  subst old
  induction fresh with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [shape, inputs, bindSlots, ih]

/-- Each file starts with a fixed key for the resolved path, imports and
declarations. Keep the boundaries even when adjacent files share offsets.
The linker supplies one ordered list of files, independently of how many
times the drawing schedule references any of them. -/
def filePieces (file : K × List (Piece K)) : List (Piece K) :=
  .fixed file.1 :: file.2

theorem rebind_files (old fresh : List (K × List (Piece K)))
    (same : old.map (fun f => (f.1, f.2.map shape)) =
      fresh.map (fun f => (f.1, f.2.map shape))) :
    bindSlots ((old.flatMap filePieces).map shape)
      ((fresh.flatMap filePieces).flatMap inputs) = some (fresh.flatMap filePieces) := by
  apply rebind
  have h := congrArg (List.flatMap (fun f : K × List (Shape K) => .fixed f.1 :: f.2)) same
  simpa [List.map_flatMap, List.flatMap_map, Function.comp_def, filePieces, shape] using h

/-- A block already known to need the collection dictionary. K describes
    a fixed computation after its ordinary scalar slots have been rebound.
    A plain paragraph runs the same inline and block dictionaries each time. -/
inductive Block (K : Type) where
  | plain (text site : String)
  | draw (code : K)

namespace Block

abbrev Gap := List String × List String

def fixed : List (Block K) → List K
  | [] => []
  | .plain .. :: rest => fixed rest
  | .draw k :: rest => k :: fixed rest

/-- Keep the leading gap even when it is empty, and one more gap per draw. -/
def columns : List (Block K) → Gap × List Gap
  | [] => (([], []), [])
  | .plain t s :: rest =>
    let (g, gs) := columns rest
    ((t :: g.1, s :: g.2), gs)
  | .draw _ :: rest =>
    let (g, gs) := columns rest
    (([], []), g :: gs)

def following : List K → List Gap → List (Block K)
  | k :: ks, g :: gs => draw k :: (g.1.zipWith plain g.2 ++ following ks gs)
  | _, _ => []

def replay (ks : List K) (gs : Gap × List Gap) : List (Block K) :=
  gs.1.1.zipWith plain gs.1.2 ++ following ks gs.2

/-- Equality of the fixed computations suffices to recover the entire
    ordered call sequence, with fresh text and source sites. -/
theorem rebind_paragraphs (old fresh : List (Block K)) (same : fixed old = fixed fresh) :
    replay (fixed old) (columns fresh) = fresh := by
  rw [same]
  clear same
  induction fresh with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | plain t s =>
      rw [fixed, columns]
      generalize columns rest = c at *
      rcases c with ⟨⟨ts, ss⟩, gs⟩
      exact congrArg (List.cons (plain t s)) ih
    | draw k =>
      rw [fixed, columns]
      generalize columns rest = c at *
      rcases c with ⟨g, gs⟩
      exact congrArg (List.cons (draw k)) ih

end Block

/-- A result before pagination, with its exact charge against the shared
    piece limit. No absolute paragraph index is stored in L. -/
structure Entry (prepare : P → Option (L × Nat)) where
  key : P
  lines : L
  charge : Nat
  valid : prepare key = some (lines, charge)

variable (prepare : P → Option (L × Nat)) [DecidableEq P]

def reuse (previous : Option (Entry prepare)) (key : P) (budget : Nat) : Option (L × Nat) :=
  match previous with
  | some e =>
      if e.key = key ∧ e.charge ≤ budget then some (e.lines, e.charge)
      else prepare key
  | none => prepare key

theorem reuse_eq (previous : Option (Entry prepare)) (key : P) (budget : Nat) :
    reuse prepare previous key budget = prepare key := by
  cases previous with
  | none => rfl
  | some e =>
    simp only [reuse]
    split
    · next h => rw [← h.1, e.valid]
    · rfl

/-- A candidate can come from any prior index, including a shifted suffix.
    Charge the current budget and attach the current index, even on a hit. -/
def rows (get : Nat → P → Nat → Option (L × Nat)) (i budget : Nat) :
    List P → Option (List (Nat × L) × Nat)
  | [] => some ([], budget)
  | p :: ps => do
      let (ls, spent) ← get i p budget
      guard (spent ≤ budget)
      let (rest, left) ← rows get (i+1) (budget-spent) ps
      return ((i, ls) :: rest, left)

theorem rows_eq (previous : Nat → Option (Entry prepare)) :
    rows (fun i => reuse prepare (previous i)) = rows (fun _ p _ => prepare p) := by
  have h : (fun i => reuse prepare (previous i)) = (fun _ p _ => prepare p) :=
    funext fun i => funext fun p => funext fun b => reuse_eq prepare (previous i) p b
  rw [h]

/-- Run with current external inputs even on a code hit. The observation
    includes any trace, all page breaks, links, source map and paint. -/
theorem rebuild_eq [DecidableEq K] {Trace : Type}
    (old : List (Shape K)) (fresh : List (Piece K))
    (run : List (Piece K) → Option (Trace × List P))
    (previous : Nat → Option (Entry prepare)) (budget : Nat)
    (finish : Trace → List (Nat × L) → Nat → R) :
    (do
      let program ← if old = fresh.map shape then bindSlots old (fresh.flatMap inputs)
                    else some fresh
      let (trace, ps) ← run program
      let (ls, left) ← rows (fun i => reuse prepare (previous i)) 0 budget ps
      return finish trace ls left) =
    (do
      let (trace, ps) ← run fresh
      let (ls, left) ← rows (fun _ p _ => prepare p) 0 budget ps
      return finish trace ls left : Option R) := by
  rw [rows_eq prepare previous]
  split
  · next h => rw [rebind old fresh h] <;> rfl
  · rfl

end Yulang.ManuscriptEdits
