import Yulang.CallingEvidence

/-!
Dispatch of a fresh request at a CPS return label. The label can know a
prefix in pop order, not the values in those frames or the enclosing caller.
A boundary ends the certificate even when its permission might allow the key.
-/
namespace Yulang.SelectiveEvidence
open UnifiedInference.ArrowPackets
open Directed (Capturable raw)
open Windows (attach)

variable {n : Nat} {Key Atom : Type}

inductive Kind (Key : Type) where
  | plain
  | handler (key : Key)
  | mask

def shape : Frame n Key Atom → Kind Key
  | .handle key .. => .handler key
  | .boundary .. => .mask
  | _ => .plain

-- Read the current frame and split at a relative offset. Never retain
-- the environment, arm or absolute position of an earlier installation.
def jump (i : Nat) (d : Object n Key Atom) (k s : List (Frame n Key Atom)) :
    Option (Head n Key Atom) :=
  match s.drop i with
  | .handle _ _ arm env :: outside =>
    let saved := (s.take i).reverse ++ k
    some (.step (attach outside.reverse (.eval arm (.value d :: .value (.resume saved) :: env))))
  | _ => none

private theorem jump_succ (i : Nat) (d : Object n Key Atom) (k s : List (Frame n Key Atom))
    (f : Frame n Key Atom) :
    jump (i+1) d k (f::s) = jump i d (f::k) s := by
  simp [jump]

variable [DecidableEq Key]

def target (key : Key) : List (Kind Key) → Option Nat
  | [] | .mask :: _ => none
  | .plain :: rest => (target key rest).map Nat.succ
  | .handler j :: rest => if key = j then some 0 else (target key rest).map Nat.succ

theorem jump_eq (key : Key) (d : Object n Key Atom) (k inner outer : List (Frame n Key Atom))
    (i : Nat) (cert : target key (inner.map shape) = some i) :
    jump i d k (inner ++ outer) = some (Flat.scan (raw key) d k (inner ++ outer)) := by
  induction inner generalizing i k with
  | nil => simp [target] at cert
  | cons f rest ih =>
    have skip (h : (target key (rest.map shape)).map Nat.succ = some i)
        (miss : Flat.scan (raw key) d k (f :: (rest ++ outer)) =
          Flat.scan (raw key) d (f::k) (rest ++ outer)) :
        jump i d k ((f :: rest) ++ outer) =
          some (Flat.scan (raw key) d k ((f :: rest) ++ outer)) := by
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.cons_append, miss, jump_succ, ih _ _ hj]
    cases f <;> try exact skip cert rfl
    case boundary => simp [shape, target] at cert
    case handle j ret arm env =>
      by_cases h : key = j
      · subst j
        simp [shape, target] at cert
        subst i
        simp [jump, Flat.scan, Capturable, raw]
      · apply skip
        · simpa [shape, target, h] using cert
        · simp [Flat.scan, Capturable, raw, h]

-- An operand that can send only a may remove the nearest a handler.
-- Everything before it crosses the request in the saved continuation.
-- Stop also at a mask, since it can change the weights.
def crosses (a : Key) : Kind Key → Bool
  | .plain => true
  | .mask => false
  | .handler j => decide (a ≠ j)

theorem save_prefix (a : Key) (d : Object n Key Atom) (k inner outer : List (Frame n Key Atom)) :
    Flat.scan (raw a) d k (inner ++ outer) =
      Flat.scan (raw a) d ((inner.takeWhile (crosses a ∘ shape)).reverse ++ k)
        (inner.dropWhile (crosses a ∘ shape) ++ outer) := by
  induction inner generalizing k with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp [List.takeWhile_cons, List.dropWhile_cons, shape, crosses, Flat.scan, ih]
    case handle j ret arm env =>
      by_cases h : a = j
      · simp [h, Flat.scan, Capturable, raw]
      · simp [h, Capturable, raw]

-- Even if the receiver lies outside the known prefix, the caller
-- need only look in its own part. All skipped frames are still saved.
theorem outer_eq (key : Key) (d : Object n Key Atom) (k inner outer : List (Frame n Key Atom))
    (clear : ∀ f ∈ inner, crosses key (shape f) = true) :
    CallingEvidence.run d (CallingEvidence.build key outer) (raw key) (inner.reverse ++ k) =
      Flat.scan (raw key) d k (inner ++ outer) := by
  have take : inner.takeWhile (crosses key ∘ shape) = inner := by
    induction inner with
    | nil => rfl
    | cons f fs ih =>
      simp [clear f (by simp), ih (by simpa using (List.forall_mem_cons.mp clear).2)]
  have drop : inner.dropWhile (crosses key ∘ shape) = [] := by
    have h : inner.takeWhile (crosses key ∘ shape) ++ inner.dropWhile (crosses key ∘ shape) =
        inner := List.takeWhile_append_dropWhile
    simpa [take] using h
  rw [save_prefix key d k inner outer, take, drop, List.nil_append]
  exact CallingEvidence.run_build d _ _ (raw key)

-- Both the target and the skip count depend only on the static shapes.
def dispatch (key : Key) (known : List (Kind Key)) (d : Object n Key Atom)
    (k s : List (Frame n Key Atom)) : Head n Key Atom :=
  match (target key known).bind (fun i => jump i d k s) with
  | some result => result
  | none =>
    let skip := (known.takeWhile (crosses key)).length
    CallingEvidence.run d (CallingEvidence.build key (s.drop skip)) (raw key) ((s.take skip).reverse ++ k)

theorem dispatch_eq (key : Key) (d : Object n Key Atom) (k inner outer : List (Frame n Key Atom)) :
    dispatch key (inner.map shape) d k (inner ++ outer) =
      Flat.scan (raw key) d k (inner ++ outer) := by
  unfold dispatch
  cases h : target key (inner.map shape) with
  | some i => simp [jump_eq key d k inner outer i h]
  | none =>
    let p := crosses key ∘ (shape (n := n) (Atom := Atom))
    have split : inner ++ outer = inner.takeWhile p ++ (inner.dropWhile p ++ outer) := by
      rw [← List.append_assoc, List.takeWhile_append_dropWhile]
    rw [save_prefix key d k inner outer]
    simp only [Option.bind_none, List.takeWhile_map, List.length_map]
    rw [split, List.take_left, List.drop_left]
    exact CallingEvidence.run_build d _ _ (raw key)

-- The next label can still use an offset into the retained part. Any
-- remaining saved frames and the new caller lie beyond that part.
theorem reenter_eq (a b : Key) (d : Object n Key Atom) (k inner caller : List (Frame n Key Atom))
    (i : Nat) (cert : target b ((inner.map shape).takeWhile (crosses a)) = some i) :
    let saved := (inner.takeWhile (crosses a ∘ shape)).reverse
    jump i d k (saved.reverse ++ caller) = some (Flat.scan (raw b) d k (saved.reverse ++ caller)) := by
  dsimp
  rw [List.reverse_reverse]
  apply jump_eq
  simpa [List.takeWhile_map] using cert

end Yulang.SelectiveEvidence
