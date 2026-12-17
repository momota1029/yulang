import Yulang.WindowByteLoader

/-!
# What can be compared after a compiler run

Expose the data in products, records, variants and requests, including
raw binary64 bits and every coordinate of a request. Functions and
continuations are opaque. Later exchanges can apply them. We do not
claim that indistinguishable observations identify a code pointer.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay

open Image (Word)
variable {n : Nat} {Key : Type}

inductive Value where
  | leaf (w : Word)
  | pair (x y : Value)
  | emptyRecord
  | record (i : Nat) (x r : Value)
  | variant (i : Nat) (x : Value)
  | closure
  | resume
  | external (id : Word)
  | abort
  deriving DecidableEq

inductive Output (Key : Type) where
  | done (x : Value)
  | request (key : Key) (weights : List Int) (payload : Value)
  | step
  | error
  | abort (w : Word)
  deriving DecidableEq

def item : Item n Key → Value
  | .leaf w => .leaf w
  | .pair x y => .pair (item x) (item y)
  | .emptyRecord => .emptyRecord
  | .record i x r => .record i (item x) (item r)
  | .variant i x => .variant i (item x)
  | .closure .. => .closure
  | .resume .. => .resume
  | .external i => .external i
  | .abort => .abort

def payload : Windows.Item n Key Word → Value
  | .leaf w => .leaf w
  | .pair x y => .pair (payload x) (payload y)
  | .emptyRecord => .emptyRecord
  | .record i x r => .record i (payload x) (payload r)
  | .variant i x => .variant i (payload x)
  | .closure .. => .closure
  | .resume .. => .resume
  | .external i => .external i
  | .abort => .abort

theorem item_tree (x : Item n Key) : item x = payload x.tree := by
  cases x <;> simp only [item,Item.tree,payload]
  · next x y => rw [item_tree x, item_tree y]
  · next i x r => rw [item_tree x, item_tree r]
  · next i x => rw [item_tree x]

def inspect : Pulse n Key → Output Key
  | .done x => .done (item x)
  | .request m x _ => .request m.key (List.ofFn m.weights) (item x)
  | .step _ => .step
  | .error => .error
  | .abort w => .abort w

def observe : Windows.Pulse n Key Word → Output Key
  | .done x => .done (payload x)
  | .request m x _ => .request m.key (List.ofFn m.weights) (payload x)
  | .step _ => .step
  | .error => .error
  | .abort w => .abort w

theorem inspect_tree (h : Pulse n Key) : inspect h = observe h.tree := by
  cases h <;> simp only [inspect,observe,Pulse.tree,item_tree]

theorem visible_iff (m : Directed.Occurrence n Key) (key : Key) :
    Directed.Capturable [key] m ↔ m.key = key ∧ ∀ w ∈ List.ofFn m.weights, w = 0 := by
  simp [Directed.Capturable, List.mem_ofFn]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay
