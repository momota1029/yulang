import Yulang.GeneralDeclarativeI65I74G21PhysicalSeat536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.CandidateTape485

/-- Fail the read if any written candidate is omitted, duplicated, or
unavailable. This option is not a typed candidate mark or a K2 bit. -/
def readProjectedRows536 (p : FullProblem) :
    List Nat → List ProjectionSeatWire536 → Option (List ProjectedSeat536)
  | [],[] => some []
  | index::indices, w::ws => do
    let head ← readProjectedSeat536 p index w
    let tail ← readProjectedRows536 p indices ws
    pure (head::tail)
  | _,_ => none

inductive ExactProjectedRows536 (p : FullProblem) :
    List Nat → List ProjectionSeatWire536 → List ProjectedSeat536 → Prop
  | nil : ExactProjectedRows536 p [] [] []
  | cons : ExactProjectedSeat536 p i w r → ExactProjectedRows536 p is ws rs →
      ExactProjectedRows536 p (i::is) (w::ws) (r::rs)

theorem projected_roster_replay_iff_every_original_seat_has_its_own_exact_source536
    {p indices ws out} :
    readProjectedRows536 p indices ws = some out ↔ ExactProjectedRows536 p indices ws out := by
  constructor
  · induction indices generalizing ws out with
    | nil =>
      cases ws with
      | nil =>
        intro h
        cases Option.some.inj h
        exact .nil
      | cons w more => simp [readProjectedRows536]
    | cons i is ih =>
      cases ws with
      | nil => simp [readProjectedRows536]
      | cons w rest =>
        intro ran
        cases atHead : readProjectedSeat536 p i w with
        | none => simp [readProjectedRows536,atHead] at ran
        | some top =>
          cases atTail : readProjectedRows536 p is rest with
          | none => simp [readProjectedRows536,atHead,atTail] at ran
          | some tail =>
            have same : top::tail = out :=
              Option.some.inj (by simpa [readProjectedRows536,atHead,atTail] using ran)
            subst out
            exact .cons (projected_seat_reflects_the_two_actual_roster_coordinates536.mp atHead) (ih atTail)
  · intro exact
    induction exact with
    | nil => rfl
    | cons h _ ih =>
      have head := projected_seat_reflects_the_two_actual_roster_coordinates536.mpr h
      simp [readProjectedRows536,head,ih]

def readProjectedRoster536 (p : FullProblem) (ws : List ProjectionSeatWire536) :
    Option (List ProjectedSeat536) :=
  readProjectedRows536 p (List.range (visible485 p).length) ws

private theorem original_rows_lengths536 {p is ws rs} (h : ExactProjectedRows536 p is ws rs) :
    ws.length = is.length ∧ rs.length = is.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons head tail ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem successful_projection_preserves_the_entire_visible_roster_length536 {p ws out}
    (ok : readProjectedRoster536 p ws = some out) :
    ws.length = (visible485 p).length ∧ out.length = (visible485 p).length := by
  have r := original_rows_lengths536
    (projected_roster_replay_iff_every_original_seat_has_its_own_exact_source536.mp ok)
  simpa using r

private theorem original_projection_row_at536 {p is ws rs} (h : ExactProjectedRows536 p is ws rs)
    (j : Nat) {i w r} (atIndex : is[j]? = some i) (atWire : ws[j]? = some w)
    (atResult : rs[j]? = some r) : ExactProjectedSeat536 p i w r := by
  induction h generalizing j with
  | nil => simp at atIndex
  | cons h _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj atIndex
      cases Option.some.inj atWire
      cases Option.some.inj atResult
      exact h
    | succ j => exact ih j atIndex atWire atResult

theorem every_projected_roster_row_points_to_its_actual_uncompressed_source536 {p ws out}
    (ok : readProjectedRoster536 p ws = some out)
    (j : Fin (visible485 p).length) {w r} (atWire : ws[j.val]? = some w)
    (atResult : out[j.val]? = some r) : ExactProjectedSeat536 p j.val w r := by
  have h := projected_roster_replay_iff_every_original_seat_has_its_own_exact_source536.mp ok
  have i : (List.range (visible485 p).length)[j.val]? = some j.val := List.getElem?_range j.isLt
  exact original_projection_row_at536 h j.val i atWire atResult

theorem an_omitted_rival_cannot_be_certified_by_a_shorter_projection_roster536 {p ws}
    (changed : ws.length ≠ (visible485 p).length) :
    readProjectedRoster536 p ws = none := by
  cases h : readProjectedRoster536 p ws with
  | none => rfl
  | some out => exact False.elim (changed (successful_projection_preserves_the_entire_visible_roster_length536 h).1)

end Yulang.G21OriginalKind535
