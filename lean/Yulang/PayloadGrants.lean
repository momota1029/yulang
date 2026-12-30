import Yulang.ReturnedVisibility

/-!
# Positional constructor fields and the visibility of a stored function

§5.4. The source layout is a list of resolved field types. A group
enclosing just one type is transparent. A tuple is a value in a single
field. A nested arrow does not grant permission for the whole tuple.
Rows here contain just the parents named at the first arrow, after
resolution. Effect bounds on the value itself are a separate premise.

For an arbitrary field and parent we compare the indexed table to a
declarative selection from the source. We then cross a fresh argument
boundary in front of any earlier history. The handler has no origin
entry. Its installation may cancel earlier guards as in ReturnedVisibility.
The source layout, runtime position and histories must be supplied.
-/
namespace Yulang.PayloadGrants

open ReturnedVisibility Directed OperationalTyping
open UnifiedInference.SignedHandler (cross)

variable {Key : Type} {n : Nat}

inductive Field (Key : Type) where
  | value
  | arrow (parents : List Key)
  | group (inner : Field Key)
  | tuple (items : List (Field Key))

def Names (k : Key) : Field Key → Prop
  | .arrow ks => k ∈ ks
  | .group x => Names k x
  | _ => False

def row : Field Key → List Key
  | .arrow ks => ks
  | .group x => row x
  | _ => []

theorem row_iff (k : Key) (x : Field Key) : k ∈ row x ↔ Names k x := by
  match x with
  | .group y => exact row_iff k y
  | .value | .tuple _ | .arrow _ => simp [row, Names]

def Grants (xs : List (Field Key)) (i : Nat) (k : Key) : Prop :=
  ∃ f, xs[i]? = some f ∧ Names k f

def grant [DecidableEq Key] (rows : List (List Key)) (i : Nat) (k : Key) : Bool :=
  (rows[i]?.getD []).contains k

variable [DecidableEq Key]

theorem select_iff (xs : List (Field Key)) (i : Nat) (k : Key) :
    grant (xs.map row) i k = true ↔ Grants xs i k := by
  simp only [grant, List.getElem?_map, Grants]
  cases xs[i]? <;> simp [row_iff]

theorem localize (xs ys : List (Field Key)) (i j : Nat) (k : Key)
    (h : xs[i]? = ys[j]?) :
    grant (xs.map row) i k = grant (ys.map row) j k := by
  simp [grant, h]

def enter (xs : List (Field Key)) (i id : Nat) (hs : Masks Key) : Masks Key :=
  (id, grant (xs.map row) i) :: hs

theorem pending_iff (xs : List (Field Key)) (i id : Nat) (hs : Masks Key)
    (k : Key) (caller installed : List Nat) (fresh : id ∉ caller) :
    pending caller installed (observe k (enter xs i id hs)) = [] ↔
      Grants xs i k ∧ pending caller installed (observe k hs) = [] := by
  rw [← select_iff]
  cases h : grant (xs.map row) i k <;>
    simp [pending, protection, enter, observe, fresh, h]

theorem visible_iff (xs : List (Field Key)) (i id : Nat) (hs : Masks Key)
    (k : Key) (caller installed : List Nat) (fresh : id ∉ caller) (offered : Bool) :
    window none offered caller installed (observe k (enter xs i id hs)) = true ↔
      Grants xs i k ∧ window none offered caller installed (observe k hs) = true := by
  rw [window_pending, window_pending]
  simp only [pending_iff xs i id hs k caller installed fresh]
  exact and_left_comm

theorem capture_iff (coord : Nat → Fin n) (xs : List (Field Key)) (i id : Nat)
    (hs : Masks Key) (k : Key) (caller installed : List Nat) (fresh : id ∉ caller) :
    Capturable [k] (cross (travel coord caller installed (enter xs i id hs)) (raw k)) ↔
      Grants xs i k ∧ Capturable [k] (cross (travel coord caller installed hs) (raw k)) := by
  have h := visible_iff xs i id hs k caller installed fresh true
  simpa only [window_exact coord, true_and] using h

end Yulang.PayloadGrants
