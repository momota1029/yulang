import Yulang.MultiEvidence

/-!
Register calls and shallow handlers in the independent source machine.
Data and returns are in push order. The control path below is in lookup
order. Column lookup applies when no signed boundary is being crossed.
-/
namespace Yulang.RegisterCalls

variable {α κ : Type}

-- A delimiter can cover several operations. A call without a handler
-- contributes a return PC, but never a candidate for a request.
inductive Event (κ : Type) where
  | call (pc : Nat)
  | delimiter (id : Nat) (keys : List κ)

variable [DecidableEq κ]

def column (key : κ) : List (Event κ) → List Nat
  | [] => []
  | .call _ :: rest => column key rest
  | .delimiter id keys :: rest =>
    if key ∈ keys then id :: column key rest else column key rest

def scan (key : κ) : List (Event κ) → Option Nat
  | [] => none
  | .call _ :: rest => scan key rest
  | .delimiter id keys :: rest =>
    if key ∈ keys then some id else scan key rest

theorem head_eq (key : κ) (frames : List (Event κ)) :
    (column key frames).head? = scan key frames := by
  induction frames with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter id keys =>
      by_cases h : key ∈ keys <;> simp [column, scan, h, ih]

theorem install (key : κ) (inner outer : List (Event κ)) :
    column key (inner ++ outer) = column key inner ++ column key outer := by
  induction inner with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | call => exact ih
    | delimiter id keys =>
      by_cases h : key ∈ keys <;> simp [column, h, ih]

-- A shallow cut consumes the whole matching installation. Resuming in
-- a fresh caller keeps every younger column, even for a different key.
theorem rebound (key other : κ) (younger caller : List (Event κ))
    (clear : column key younger = []) :
    scan key (younger ++ caller) = scan key caller ∧
    scan other (younger ++ caller) =
      (column other younger ++ column other caller).head? := by
  simp only [← head_eq, install, clear, List.nil_append, and_self]

-- Base offsets in a suspended action are relative to the first saved
-- register. Different callers may have unrelated layouts and values.
theorem read_saved (caller saved : List α) (i : Nat) :
    (caller ++ saved)[caller.length + i]? = saved[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem rebase (caller saved : List α) (old base pc : Nat) (h : old ≤ base) :
    (caller ++ saved)[caller.length + (base - old) + pc]? =
      saved[base + pc - old]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

-- Every invocation keeps its own stack prefix, including on recapture.
theorem recut (caller saved fresh : List α) (used : Nat) :
    (caller ++ saved.take used ++ fresh).drop caller.length = saved.take used ++ fresh := by
  rw [List.append_assoc, List.drop_left]

theorem caller_unchanged (caller saved : List α) (answer : α) :
    (caller ++ saved ++ [answer]).take caller.length = caller := by
  rw [List.append_assoc, List.take_left]

-- One logical call spends one unit. A tail chain can return to a
-- single physical continuation. The caller's budget is restored intact.
def descend (left : Nat) : Nat → Option Nat
  | 0 => some left
  | count + 1 => if left ≤ 1 then none else descend (left - 1) count

theorem tail_cost (left count : Nat) (positive : 0 < left) :
    descend left count = if count < left then some (left - count) else none := by
  induction count generalizing left with
  | zero => simp [descend, positive]
  | succ count ih =>
    rw [descend]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ih _ (by omega)]
      split <;> split <;> first | rfl | omega | congr 1; omega

theorem restore_depth (left count rest : Nat) (positive : 0 < left)
    (ok : descend left count = some rest) : rest + count = left := by
  rw [tail_cost left count positive] at ok
  split at ok <;> simp_all <;> omega

-- Representation changes at an instruction boundary, including
-- overflow. The exact evaluator receives the *remaining* instructions.
-- A successful step can model a control transfer as well as arithmetic.
section Direct
variable {small exact instr : Type}

def interpret (step : exact → instr → exact) (state : exact) : List instr → exact
  | [] => state
  | i :: rest => interpret step (step state i) rest

def direct (expand : small → exact) (checked : small → instr → Option small)
    (step : exact → instr → exact) (s : small) : List instr → exact
  | [] => expand s
  | i :: rest =>
    match checked s i with
    | some next => direct expand checked step next rest
    | none => interpret step (expand s) (i :: rest)

theorem remaining (expand : small → exact) (checked : small → instr → Option small)
    (step : exact → instr → exact)
    (valid : ∀ s i t, checked s i = some t → step (expand s) i = expand t)
    (s : small) (trace : List instr) :
    direct expand checked step s trace = interpret step (expand s) trace := by
  induction trace generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [direct]
    cases h : checked s i with
    | none => rfl
    | some t => simp only [interpret, valid _ _ _ h, ih]

-- Renumbering local registers during expansion leaves the suspended
-- caller below the active window untouched.
theorem expand_window (expand : small → exact) (caller : List exact)
    (registers : List small) (pos : Nat) :
    (caller ++ registers.map expand)[caller.length + pos]? =
      registers[pos]?.map expand := by
  rw [read_saved, List.getElem?_map]

end Direct

-- Immutable list views have an offset and a bound. Advancing past a
-- matched head changes neither the backing list nor a sibling view.
theorem view (xs : List α) (start len i : Nat) (h : i < len) :
    ((xs.drop start).take len)[i]? = xs[start + i]? := by
  rw [List.getElem?_take, ite_eq_left h, List.getElem?_drop]

theorem rest (xs : List α) (start len : Nat) :
    (((xs.drop start).take (len + 1)).drop 1) =
      (xs.drop (start + 1)).take len := by
  rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel]

-- A local state delimiter has a distinct identity. If it is inside a
-- cut, the selected version lives in the saved window. A state delimiter
-- below the cut continues to name a cell of the current caller.
theorem inner_state (caller saved : List α) (i : Nat) (v : α)
    (ok : i < saved.length) :
    ((caller ++ saved).set (caller.length + i) v).take caller.length = caller ∧
    ((caller ++ saved).set (caller.length + i) v)[caller.length + i]? = some v := by
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.take_left, read_saved]
  simp [ok]

theorem outer_state (caller saved : List α) (i : Nat) (v : α)
    (ok : i < caller.length) :
    ((caller ++ saved).set i v).take caller.length = caller.set i v ∧
    ((caller ++ saved).set i v).drop caller.length = saved := by
  rw [List.set_append_left _ _ ok]
  simp

end Yulang.RegisterCalls
