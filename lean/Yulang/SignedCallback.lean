import Yulang.ReturnedVisibility

/-!
§5.4 and §10.3. Invoke a callback carrying positive windows and
outstanding inverse crossings. The stored lists follow Transfer.State
(newest first), so credits are reversed to obtain the Rust vector order.
The statement concerns the operational wrappers of a resolved callback.
Identifying those scopes and permissions in source execution is separate.
-/
namespace Yulang.SignedCallback

open Directed OperationalTyping ReturnedVisibility.Transfer
open HigherOrder (Direction)
open OperationalTransport (value value_arrow tree)
open DirectedHigherOrder (mapBoth mapBoth_comp)
open UnifiedInference.SignedHandler (Path cross back cross_back back_cross)

variable {n : Nat} {Key Atom : Type} {s a b : Shape}
variable (coord : Nat → Fin n) (grant : Nat → Permission Key)

/-- Credits sit outside the guarded value. The path is outermost first. -/
def path (ws : List Nat) : List Nat → Path n Key
  | [] => guards coord grant ws
  | i :: cs => .release (coord i) (grant i) :: path ws cs

def incoming (ws cs : List Nat) (st : State) := result cs.reverse (argument ws st)
def outgoing (ws cs : List Nat) (st : State) := result ws (argument cs.reverse st)

private theorem slide (i : Nat) (d : Direction) (ids : List Nat) (v : Value n Key Atom s) :
    value (coord i) (grant i) s .guard (wrap coord grant d ids v) =
      wrap coord grant d ids (value (coord i) (grant i) s .guard v) := by
  unfold wrap
  induction ids with
  | nil => rfl
  | cons j ids ih => rw [List.foldr_cons, value_commute, ih, List.foldr_cons]

theorem incoming_exact (ws cs : List Nat) (st : State) (v : Value n Key Atom s) :
    denote coord grant (incoming ws cs st) v =
      wrap coord grant .guard cs.reverse
        (wrap coord grant .release ws.reverse (denote coord grant st v)) := by
  rw [incoming, result_exact, argument_exact]

/-- Transfer extends the credits before applying windows. Their
denotation agrees with wrapping by the callback on top of any state. -/
theorem outgoing_exact (ws cs : List Nat) (st : State) (v : Value n Key Atom s) :
    denote coord grant (outgoing ws cs st) v =
      denote coord grant ⟨ws, cs⟩ (denote coord grant st v) := by
  rw [outgoing, result_exact, argument_exact, List.reverse_reverse]
  induction ws with
  | nil => rfl
  | cons i ws ih =>
    change value (coord i) (grant i) s .guard
      (wrap coord grant .guard ws _) = _
    rw [ih]
    exact slide coord grant i .release cs _

theorem incoming_comp (ws cs : List Nat) (st : State) (v : Value n Key Atom s) :
    denote coord grant (incoming ws cs st) v =
      denote coord grant (incoming ws cs empty) (denote coord grant st v) := by
  rw [incoming_exact, incoming_exact]
  rfl

theorem outgoing_comp (ws cs : List Nat) (st : State) (v : Value n Key Atom s) :
    denote coord grant (outgoing ws cs st) v =
      denote coord grant (outgoing ws cs empty) (denote coord grant st v) := by
  rw [outgoing_exact, outgoing_exact]
  rfl

private theorem cancel (ids : List Nat) (d : Direction) (v : Value n Key Atom s) :
    wrap coord grant d.opposite ids.reverse (wrap coord grant d ids v) = v := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.reverse_cons, wrap, List.foldr_append, List.foldr_cons, List.foldr_nil,
      OperationalTransport.value_opposite]
    exact ih

/-- Two crossings can change how credits are stored. Their composition
is the identity on all denoted values, even for preexisting debt. -/
theorem roundtrip (ws cs : List Nat) (st : State) (v : Value n Key Atom s) :
    denote coord grant (outgoing ws cs (incoming ws cs st)) v = denote coord grant st v ∧
    denote coord grant (incoming ws cs (outgoing ws cs st)) v = denote coord grant st v := by
  have revert (ids : List Nat) (d : Direction) (x : Value n Key Atom s) :
      wrap coord grant d ids (wrap coord grant d.opposite ids.reverse x) = x := by
    simpa only [List.reverse_reverse, HigherOrder.Direction.opposite_opposite] using
      cancel coord grant ids.reverse d.opposite x
  simp only [incoming_exact, outgoing, result_exact, argument_exact, List.reverse_reverse]
  constructor
  · erw [revert cs .release, revert ws .guard]
  · erw [cancel coord grant ws .guard, cancel coord grant cs .release]

/-- Immediate effects and latent values round-trip together. -/
theorem tree_roundtrip (ws cs : List Nat) (t : Tree n Key Atom s) :
    let send : Tree n Key Atom s → Tree n Key Atom s :=
      mapBoth (cross (path coord grant ws cs)) (denote coord grant (outgoing ws cs empty))
    let receive : Tree n Key Atom s → Tree n Key Atom s :=
      mapBoth (back (path coord grant ws cs)) (denote coord grant (incoming ws cs empty))
    send (receive t) = t ∧ receive (send t) = t := by
  constructor
  · refine DirectedHigherOrder.mapBoth_inverse _ _ _ _ (cross_back _) ?_ t
    intro v
    rw [← outgoing_comp]
    exact (roundtrip coord grant ws cs empty v).1
  · refine DirectedHigherOrder.mapBoth_inverse _ _ _ _ (back_cross _) ?_ t
    intro v
    rw [← incoming_comp]
    exact (roundtrip coord grant ws cs empty v).2

private theorem push (i : Nat) (ws cs : List Nat) :
    denote coord grant (incoming ws (i :: cs) empty) =
      fun v : Value n Key Atom s => denote coord grant (incoming ws cs empty)
        (value (coord i) (grant i) s .guard v) := by
  funext v
  rw [incoming_exact, incoming_exact, List.reverse_cons]
  simp only [wrap, List.foldr_append, List.foldr_cons, List.foldr_nil]
  exact congrArg (wrap coord grant .guard cs.reverse)
    (slide coord grant i .release ws.reverse v)

/-- A negative layer guards both the argument's immediate requests and
its latent values. On the output side it releases both. The positive
layers act in the opposite direction. Neither side assumes zero debt. -/
theorem call (ws cs : List Nat) (f : Value n Key Atom (.arrow a b)) (t : Tree n Key Atom a) :
    denote coord grant ⟨ws, cs⟩ f t =
      mapBoth (cross (path coord grant ws cs)) (denote coord grant (outgoing ws cs empty))
        (f (mapBoth (back (path coord grant ws cs)) (denote coord grant (incoming ws cs empty)) t)) := by
  induction cs generalizing t with
  | nil => exact ReturnedVisibility.Transfer.call coord grant ws f t
  | cons i cs ih =>
    change value (coord i) (grant i) (.arrow a b) .release
      (denote coord grant ⟨ws, cs⟩ f) t = _
    rw [value_arrow, ih]
    unfold tree
    rw [mapBoth_comp, mapBoth_comp, push]
    rw [funext (outgoing_exact coord grant ws (i :: cs) empty (s := b) (Atom := Atom))]
    simp only [outgoing_exact]
    rfl

end Yulang.SignedCallback
