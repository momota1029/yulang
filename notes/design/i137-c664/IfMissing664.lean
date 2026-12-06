import Std
namespace Dots.I137.C664.IfMissing

def remainingStart (successor leading payload emitted : Nat) : Nat :=
  successor - (leading + payload) + emitted

/-- After consuming all ordinary leading trivia, the recovery starts at the
payload, provided the successor is at or beyond the whole Item extent. -/
theorem allLeading_eq_payloadStart (s l p : Nat) (h : l + p ≤ s) :
    remainingStart s l p l = s - p := by
  simp [remainingStart]
  omega

theorem partialLeading_before_payloadStart (s l p e : Nat)
    (h : l + p ≤ s) (he : e < l) :
    remainingStart s l p e < s - p := by
  simp [remainingStart]
  omega

inductive Head where
  | otherwise | activeElse | close
  deriving DecidableEq, Repr

inductive Decision where
  | unreadMissing | readyNud | other
  deriving DecidableEq, Repr

/-- Local branch priority after fence/newline cases have been ruled out.
The contextual stop defeats the ordinary identifier NUD classification. -/
def condition (head : Head) (nud : Bool) : Decision :=
  if head = .activeElse then .unreadMissing
  else if nud then .readyNud else .other

theorem else_condition_stops_before_nud (nud : Bool) :
    condition .activeElse nud = .unreadMissing := by rfl

def parentFallback (conditionMissing : Bool) : Nat :=
  if conditionMissing then 0 else 1

theorem emitted_condition_prevents_parent_duplicate :
    parentFallback (condition .activeElse true == .unreadMissing) = 0 := by decide

def point (n : Nat) : Nat × Nat := (n,n)

/-- Scoped tape: pre | (if | horizontally emitted gap | else |
horizontally emitted gap | ). Assumes the stated owner branches are selected. -/
def missingPair (pre gapA gapB : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let a := remainingStart (pre + 3 + gapA + 4) gapA 4 gapA
  let b := remainingStart (pre + 3 + gapA + 4 + gapB + 1) gapB 1 gapB
  (point a, point b)

theorem positions_from_selected_branches (pre gapA gapB : Nat) :
    missingPair pre gapA gapB =
      (point (pre + 3 + gapA), point (pre + 3 + gapA + 4 + gapB)) := by
  simp [missingPair, allLeading_eq_payloadStart]

def move (d : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1 + d, p.2 + d)

theorem common_prefix_translate (pre gapA gapB d : Nat) :
    missingPair (pre + d) gapA gapB =
      (move d (missingPair pre gapA gapB).1,
       move d (missingPair pre gapA gapB).2) := by
  simp [positions_from_selected_branches, move, point]
  omega

theorem width_and_order (pre gapA gapB : Nat) :
    let p := missingPair pre gapA gapB
    p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 ∧ p.1.2 + 4 ≤ p.2.1 := by
  simp [positions_from_selected_branches, point]

#print axioms allLeading_eq_payloadStart
#print axioms partialLeading_before_payloadStart
#print axioms else_condition_stops_before_nud
#print axioms emitted_condition_prevents_parent_duplicate
#print axioms positions_from_selected_branches
#print axioms common_prefix_translate
#print axioms width_and_order
end Dots.I137.C664.IfMissing
