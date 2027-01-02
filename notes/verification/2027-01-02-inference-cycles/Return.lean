import Std

/-! The control change inside a traversal of the rooted constructor graph
of DemandCycles.check_iff. A frame with remaining work is opaque here.
The last two tags distinguish a suspended arrow from a product cursor. -/
namespace Yulang.UnifiedInference.CycleReturn

inductive Mark where
  | fresh | active | done
  deriving DecidableEq

abbrev Marks := Nat → Mark

def put (m : Marks) (i : Nat) (v : Mark) : Marks :=
  fun j => if j = i then v else m j

theorem overwrite (m : Marks) (i : Nat) :
    put (put m i .active) i .done = put m i .done := by
  funext j
  by_cases h : j = i <;> simp [put, h]

inductive Frame where
  | finish (i : Nat)
  | output (i : Nat)
  | fields (i : Nat) (cursor : List Nat)

def redispatch (m : Marks) : List Frame → Marks × List Frame
  | .finish i :: tail => redispatch (put (put m i .active) i .done) tail
  | rest => (m, rest)

def drain (m : Marks) : List Frame → Marks × List Frame
  | .finish i :: tail => drain (put m i .done) tail
  | rest => (m, rest)

theorem same_return (m : Marks) (stack : List Frame) :
    redispatch m stack = drain m stack := by
  induction stack generalizing m with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | finish i => rw [redispatch, drain, overwrite, ih]
    | output | fields => rfl

/- The children are in cursor order, with free or terminal ports already
excluded. A fresh or suspended vertex is never done. The active test for
a back edge occurs *after* marking the parent, even for a self-edge. -/
def pending (m : Marks) (children : List Nat) : Option Nat :=
  children.find? (fun j => decide (m j ≠ .done))

theorem same_child (m : Marks) (i : Nat) (live : m i ≠ .done) (children : List Nat) :
    pending (put m i .active) children = pending m children := by
  have eq : (fun j => decide (put m i .active j ≠ .done)) =
            (fun j => decide (m j ≠ .done)) := by
    funext j
    by_cases h : j = i <;> simp [h, put, live]
  unfold pending
  rw [eq]

#print axioms same_return
#print axioms same_child
end Yulang.UnifiedInference.CycleReturn
