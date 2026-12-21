import Yulang.SelectiveEvidence
import Yulang.SelectedCalls

/-!
Evidence passed to a selected body which can send but cannot install a
handler. Its pending arithmetic, branch, argument and payload frames are
plain. The caller certificate expires on suspension. Only the length of
the residual plain prefix may be used again under a new caller.
-/
namespace Yulang.EffectfulCalls
open UnifiedInference.ArrowPackets
open Directed (raw)
open SelectiveEvidence

variable {n : Nat} {Key Atom : Type}

def Plain (frames : List (Frame n Key Atom)) : Prop :=
  ∀ f ∈ frames, shape f = .plain

-- Pending registers are borrowed along the native descent. On a send
-- materialize the outer ones first, pushing the innermost one last.
def spill : List (Frame n Key Atom) → List (Frame n Key Atom) → List (Frame n Key Atom)
  | [], s => s
  | f :: fs, s => spill fs s ++ [f]

theorem spill_eq (pending stack : List (Frame n Key Atom)) :
    spill pending stack = stack ++ pending.reverse := by
  induction pending with
  | nil => simp [spill]
  | cons f fs ih => simp [spill, ih, List.append_assoc]

theorem spill_pop_order (pending stack : List (Frame n Key Atom)) :
    (spill pending stack).reverse = pending ++ stack.reverse := by
  simp [spill_eq]

variable [DecidableEq Key]

theorem shift (key : Key) (frames : List (Frame n Key Atom))
    (known : List (Kind Key)) (i : Nat)
    (plain : Plain frames) (cert : target key known = some i) :
    target key (frames.map shape ++ known) = some (frames.length + i) := by
  induction frames with
  | nil => simpa using cert
  | cons f fs ih =>
    have rest : Plain fs := fun x h => plain x (List.mem_cons_of_mem _ h)
    simp [plain f (by simp), target, ih rest, Nat.succ_add]

-- The handler and its environment are read from the current installation.
theorem initial_jump (key : Key) (d : Object n Key Atom)
    (k frames known caller : List (Frame n Key Atom)) (i : Nat)
    (plain : Plain frames) (cert : target key (known.map shape) = some i) :
    jump (frames.length + i) d k ((frames ++ known) ++ caller) =
      some (Flat.scan (raw key) d k ((frames ++ known) ++ caller)) := by
  apply jump_eq
  rw [List.map_append]
  exact shift key frames _ i plain cert

theorem initial_outer (key : Key) (d : Object n Key Atom)
    (k frames known caller : List (Frame n Key Atom)) (plain : Plain frames)
    (clear : ∀ f ∈ known, crosses key (shape f) = true) :
    CallingEvidence.run d (CallingEvidence.build key caller) (raw key)
        ((frames ++ known).reverse ++ k) =
      Flat.scan (raw key) d k ((frames ++ known) ++ caller) := by
  apply outer_eq
  intro f h
  rcases List.mem_append.mp h with h | h
  · simp [plain f h, crosses]
  · exact clear f h

-- Some pending instructions may have returned and new ones may have
-- been pushed. Rebase every other saved frame on this invocation's caller.
theorem resume_dispatch (key : Key) (d : Object n Key Atom)
    (k pushed frames saved caller : List (Frame n Key Atom)) (done : Nat)
    (fresh : Plain pushed) (plain : Plain frames) :
    let remaining := pushed ++ frames.drop done
    CallingEvidence.run d
        (CallingEvidence.rebase key saved (CallingEvidence.build key caller))
        (raw key) (remaining.reverse ++ k) =
      Flat.scan (raw key) d k (remaining ++ (saved.reverse ++ caller)) := by
  dsimp
  rw [CallingEvidence.rebase_eq]
  apply outer_eq
  intro f h
  rcases List.mem_append.mp h with h | h
  · simp [fresh f h, crosses]
  · simp [plain f (List.mem_of_mem_drop h), crosses]

end Yulang.EffectfulCalls
