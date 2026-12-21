import Yulang.WindowByteFlat

/-!
An operation-specific view of the current return path. A gap represents
a slice of the original frames, in pop order. Only boundaries and handlers
of the requested key are visited. Gaps still belong to the captured value.
-/
namespace Yulang.CallingEvidence
open UnifiedInference.ArrowPackets
open Directed (Occurrence Capturable)
open Windows (attach)

variable {n : Nat} {Key Atom : Type}

inductive Path (n : Nat) (Key Atom : Type) where
  | endAt (gap : List (Frame n Key Atom))
  | visit (gap : List (Frame n Key Atom)) (here : Frame n Key Atom) (rest : Path n Key Atom)

def layout : Path n Key Atom → List (Frame n Key Atom)
  | .endAt g => g
  | .visit g f p => g ++ f :: layout p

def skip (f : Frame n Key Atom) : Path n Key Atom → Path n Key Atom
  | .endAt g => .endAt (f :: g)
  | .visit g a p => .visit (f :: g) a p

variable [DecidableEq Key]

def put (key : Key) (f : Frame n Key Atom) (p : Path n Key Atom) : Path n Key Atom :=
  match f with
  | .boundary .. => .visit [] f p
  | .handle k .. => if key = k then .visit [] f p else skip f p
  | _ => skip f p

def build (key : Key) (s : List (Frame n Key Atom)) := s.foldr (put key) (.endAt [])

theorem layout_put (key : Key) (f : Frame n Key Atom) (p : Path n Key Atom) :
    layout (put key f p) = f :: layout p := by
  have eq : layout (skip f p) = f :: layout p := by cases p <;> rfl
  cases f <;> try first | exact eq | rfl
  simp only [put]
  split <;> first | rfl | exact eq

theorem layout_build (key : Key) (s : List (Frame n Key Atom)) : layout (build key s) = s := by
  induction s with
  | nil => rfl
  | cons f s ih => exact (layout_put key f (build key s)).trans (by rw [ih])

def run (d : Object n Key Atom) : Path n Key Atom → Occurrence n Key →
    List (Frame n Key Atom) → Head n Key Atom
  | .endAt g, m, k => .request m d (g.reverse ++ k)
  | .visit g f p, m, k =>
    let saved := g.reverse ++ k
    match f with
    | .boundary b => run d p (b.transform m) (f :: saved)
    | .handle key _ arm env =>
      if Capturable [key] m then
        .step (attach (layout p).reverse (.eval arm (.value d :: .value (.resume saved) :: env)))
      else run d p m (f :: saved)
    | _ => run d p m (f :: saved)

theorem run_skip (d : Object n Key Atom) (p : Path n Key Atom) (m : Occurrence n Key)
    (k : List (Frame n Key Atom)) (f : Frame n Key Atom) :
    run d (skip f p) m k = run d p m (f :: k) := by
  cases p <;> simp [skip, run]

theorem run_build (d : Object n Key Atom) (s k : List (Frame n Key Atom)) (m : Occurrence n Key) :
    run d (build m.key s) m k = Flat.scan m d k s := by
  induction s generalizing m k with
  | nil => rfl
  | cons f s ih =>
    change run d (put m.key f (build m.key s)) m k = _
    cases f <;> try exact (run_skip ..).trans (ih _ _)
    case boundary b =>
      have eq : (b.transform m).key = m.key := by cases b <;> rfl
      simpa [put, run, Flat.scan, eq] using ih (.boundary b :: k) (b.transform m)
    case handle key ret arm env =>
      by_cases h : m.key = key
      · subst key; simp [put, run, layout_build, Flat.scan, ih]
      · have miss : ¬Capturable [key] m := by simp [Capturable, h]
        simp [put, h, run_skip, Flat.scan, miss, ih]

-- Saved frames are in restore order. The caller supplies a fresh evidence
-- argument. There is no link from a saved frame to an old absolute position.
def rebase (key : Key) (saved : List (Frame n Key Atom)) (caller : Path n Key Atom) :=
  saved.foldl (fun p f => put key f p) caller

theorem rebase_eq (key : Key) (saved caller : List (Frame n Key Atom)) :
    rebase key saved (build key caller) = build key (saved.reverse ++ caller) := by
  induction saved generalizing caller with
  | nil => rfl
  | cons f fs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← ih]
    rfl

theorem resume_dispatch (m : Occurrence n Key) (d : Object n Key Atom)
    (saved caller k : List (Frame n Key Atom)) :
    run d (rebase m.key saved (build m.key caller)) m k =
      Flat.scan m d k (saved.reverse ++ caller) := by
  rw [rebase_eq, run_build]

end Yulang.CallingEvidence
