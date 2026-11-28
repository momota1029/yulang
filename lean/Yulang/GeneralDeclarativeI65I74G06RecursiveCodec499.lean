import Yulang.GeneralDeclarativeI65I74G06RecursiveWhere499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWitnessBound349 (Path Range)

/-- Prefix-code indices for an existing ordinary-bound receipt.
No indices below are trusted without ordinary replay. -/
def encodeG06Bound499 : Path → List Nat
  | .refl atName => [0,atName]
  | .interval row => [1,row]
  | .constraint row => [2,row]
  | .compose l r => [3] ++ encodeG06Bound499 l ++ encodeG06Bound499 r

def parseG06Bound499 : Nat → List Nat → Option (Path × List Nat)
  | 0, _ => none
  | _+1, 0::name::more => some (.refl name,more)
  | _+1, 1::row::more => some (.interval row,more)
  | _+1, 2::row::more => some (.constraint row,more)
  | fuel+1, 3::more => do
    let (l,afterL) ← parseG06Bound499 fuel more
    let (r,afterR) ← parseG06Bound499 fuel afterL
    pure (.compose l r,afterR)
  | _,_ => none

theorem g06_bound_prefix_parser_round_trip499 (w : Path) (suffix : List Nat) (fuel : Nat)
    (enough : (encodeG06Bound499 w).length ≤ fuel) :
    parseG06Bound499 fuel (encodeG06Bound499 w ++ suffix) = some (w,suffix) := by
  induction w generalizing suffix fuel with
  | refl n =>
    cases fuel with
    | zero => simp [encodeG06Bound499] at enough
    | succ _ => rfl
  | interval i =>
    cases fuel with
    | zero => simp [encodeG06Bound499] at enough
    | succ _ => rfl
  | constraint i =>
    cases fuel with
    | zero => simp [encodeG06Bound499] at enough
    | succ _ => rfl
  | compose l r ihL ihR =>
    cases fuel with
    | zero => simp [encodeG06Bound499] at enough
    | succ f =>
      simp only [encodeG06Bound499,List.length_append,List.length_cons,List.length_nil] at enough
      have fl : (encodeG06Bound499 l).length ≤ f := by omega
      have fr : (encodeG06Bound499 r).length ≤ f := by omega
      simp only [encodeG06Bound499,List.cons_append,List.nil_append,List.append_assoc,parseG06Bound499]
      rw [ihL (encodeG06Bound499 r ++ suffix) f fl]
      change (do let rr ← parseG06Bound499 f (encodeG06Bound499 r ++ suffix); pure (Path.compose l rr.1,rr.2)) = _
      rw [ihR suffix f fr]
      rfl

mutual
def encodeG06Read499 : G06ReadWire499 → List Nat
  | .capture there back => [0] ++ encodeG06Bound499 there ++ encodeG06Bound499 back
  | .unary row whereAt child => [1,row,whereAt] ++ encodeG06Read499 child
  | .binary row left right first last => [2,row,left,right] ++ encodeG06Read499 first ++ encodeG06Read499 last
  | .app row children => [3,row] ++ encodeG06Forest499 children
termination_by structural w => w
def encodeG06Forest499 : G06ReadForest499 → List Nat
  | .nil => [0]
  | .cons source focus tail => [1,source] ++ encodeG06Read499 focus ++ encodeG06Forest499 tail
termination_by structural w => w
end

mutual
def parseG06Read499 : Nat → List Nat → Option (G06ReadWire499 × List Nat)
  | 0,_ => none
  | f+1,0::more => do
    let (there,rest) ← parseG06Bound499 f more
    let (back,after) ← parseG06Bound499 f rest
    pure (.capture there back,after)
  | f+1,1::row::source::more => do
    let (child,after) ← parseG06Read499 f more
    pure (.unary row source child,after)
  | f+1,2::row::left::right::more => do
    let (first,rest) ← parseG06Read499 f more
    let (last,after) ← parseG06Read499 f rest
    pure (.binary row left right first last,after)
  | f+1,3::row::more => do
    let (children,after) ← parseG06Forest499 f more
    pure (.app row children,after)
  | _,_ => none
termination_by structural f => f
def parseG06Forest499 : Nat → List Nat → Option (G06ReadForest499 × List Nat)
  | 0,_ => none
  | _+1,0::more => some (.nil,more)
  | f+1,1::source::more => do
    let (focus,rest) ← parseG06Read499 f more
    let (tail,after) ← parseG06Forest499 f rest
    pure (.cons source focus tail,after)
  | _,_ => none
termination_by structural f => f
end

mutual
theorem g06_recursive_read_prefix_parser_round_trip499 (w : G06ReadWire499) (suffix : List Nat)
    (fuel : Nat) (enough : (encodeG06Read499 w).length ≤ fuel) :
    parseG06Read499 fuel (encodeG06Read499 w ++ suffix) = some (w,suffix) := by
  cases w with
  | capture there back =>
    cases fuel with
    | zero => simp [encodeG06Read499] at enough
    | succ f =>
      simp only [encodeG06Read499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06Read499,List.cons_append,List.nil_append,List.append_assoc,parseG06Read499]
      rw [g06_bound_prefix_parser_round_trip499 there (encodeG06Bound499 back ++ suffix) f (by omega)]
      change (do let rr ← parseG06Bound499 f (encodeG06Bound499 back ++ suffix); pure (G06ReadWire499.capture there rr.1,rr.2)) = _
      rw [g06_bound_prefix_parser_round_trip499 back suffix f (by omega)]
      rfl
  | unary row source child =>
    cases fuel with
    | zero => simp [encodeG06Read499] at enough
    | succ f =>
      simp only [encodeG06Read499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06Read499,List.cons_append,List.nil_append,parseG06Read499]
      rw [g06_recursive_read_prefix_parser_round_trip499 child suffix f (by omega)]
      rfl
  | binary row left right first last =>
    cases fuel with
    | zero => simp [encodeG06Read499] at enough
    | succ f =>
      simp only [encodeG06Read499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06Read499,List.cons_append,List.nil_append,List.append_assoc,parseG06Read499]
      rw [g06_recursive_read_prefix_parser_round_trip499 first (encodeG06Read499 last ++ suffix) f (by omega)]
      change (do let rr ← parseG06Read499 f (encodeG06Read499 last ++ suffix); pure (G06ReadWire499.binary row left right first rr.1,rr.2)) = _
      rw [g06_recursive_read_prefix_parser_round_trip499 last suffix f (by omega)]
      rfl
  | app row children =>
    cases fuel with
    | zero => simp [encodeG06Read499] at enough
    | succ f =>
      simp only [encodeG06Read499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06Read499,List.cons_append,List.nil_append,parseG06Read499]
      rw [g06_recursive_forest_prefix_parser_round_trip499 children suffix f (by omega)]
      rfl
termination_by structural w
theorem g06_recursive_forest_prefix_parser_round_trip499 (w : G06ReadForest499) (suffix : List Nat)
    (fuel : Nat) (enough : (encodeG06Forest499 w).length ≤ fuel) :
    parseG06Forest499 fuel (encodeG06Forest499 w ++ suffix) = some (w,suffix) := by
  cases w with
  | nil =>
    cases fuel with
    | zero => simp [encodeG06Forest499] at enough
    | succ f => rfl
  | cons source focus tail =>
    cases fuel with
    | zero => simp [encodeG06Forest499] at enough
    | succ f =>
      simp only [encodeG06Forest499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06Forest499,List.cons_append,List.nil_append,List.append_assoc,parseG06Forest499]
      rw [g06_recursive_read_prefix_parser_round_trip499 focus (encodeG06Forest499 tail ++ suffix) f (by omega)]
      change (do let rr ← parseG06Forest499 f (encodeG06Forest499 tail ++ suffix); pure (G06ReadForest499.cons source focus rr.1,rr.2)) = _
      rw [g06_recursive_forest_prefix_parser_round_trip499 tail suffix f (by omega)]
      rfl
termination_by structural w
end

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
