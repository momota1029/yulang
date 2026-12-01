import Yulang.GeneralDeclarativeI65I74G20RawUnaryVisits534
import Yulang.GeneralDeclarativeI65I74NestedInvariantSource440

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeHead320 (Equation State)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeI65.I72.NestedInvariant440 (rawNominal)

def readSourceUnaryPattern555 : Pattern → Option (List Nat × Nat)
  | .var b => some ([],b)
  | .app key [arg] => (readSourceUnaryPattern555 arg).map fun (tail,b) => (key::tail,b)
  | _ => none

def readUnaryEquation555 (row : Equation) : Option (Nat × Nat × Nat) :=
  match row.right with
  | .nominal key [.variable child] => some (row.left,key,child)
  | _ => none

theorem readUnaryEquation555_is_the_exact_raw_nominal_row (row : Equation) (here key child : Nat) :
    readUnaryEquation555 row = some (here,key,child) ↔ row = rawNominal here key child := by
  constructor
  · intro h
    unfold readUnaryEquation555 at h
    split at h
    · rename_i gotKey gotChild body
      cases row with
      | mk left right =>
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        cases body
        rfl
    · cases h
  · rintro rfl; rfl

def readRawCentrePath555 (s : State) : Nat → List Nat → List Nat → Option Nat
  | here,[],[] => some here
  | here,key::keys,j::js => do
      let row ← s.equations[j]?
      let (left,tag,child) ← readUnaryEquation555 row
      if left = here ∧ tag = key then readRawCentrePath555 s child keys js else none
  | _,_,_ => none

inductive HasRawCentrePath555 (s : State) : Nat → List Nat → List Nat → Nat → Prop where
  | endAt (here) : HasRawCentrePath555 s here [] [] here
  | descend {here key child keys j js last} :
    s.equations[j]? = some (rawNominal here key child) →
    HasRawCentrePath555 s child keys js last →
    HasRawCentrePath555 s here (key::keys) (j::js) last

theorem the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555
    (s : State) (here : Nat) (keys rows : List Nat) (last : Nat) :
    readRawCentrePath555 s here keys rows = some last ↔ HasRawCentrePath555 s here keys rows last := by
  constructor
  · induction keys generalizing here rows with
    | nil =>
      cases rows <;> intro h
      · have e : here = last := Option.some.inj h
        subst last
        exact .endAt _
      · cases h
    | cons key rest ih =>
      cases rows with
      | nil => intro h; cases h
      | cons j tail =>
        intro h
        cases atRow : s.equations[j]? with
        | none =>
          simp [readRawCentrePath555,atRow] at h
        | some written =>
          cases unary : readUnaryEquation555 written with
          | none =>
            simp [readRawCentrePath555,atRow,unary] at h
          | some data =>
            obtain ⟨left,tag,child⟩ := data
            by_cases correct : left = here ∧ tag = key
            · obtain ⟨rfl,rfl⟩ := correct
              have tailOk : readRawCentrePath555 s child rest tail = some last := by
                simpa [readRawCentrePath555,atRow,unary] using h
              have row := (readUnaryEquation555_is_the_exact_raw_nominal_row written _ _ _).mp unary
              exact .descend (by simpa only [row] using atRow) (ih _ _ tailOk)
            · simp [readRawCentrePath555,atRow,unary,correct] at h
  · intro found
    induction found with
    | endAt => rfl
    | descend atRow rec ih =>
      simp [readRawCentrePath555,atRow,readUnaryEquation555,rawNominal,ih]

theorem a_successful_raw_centre_path_has_one_ordinal_for_each_declared_constructor555
    {s : State} {here last : Nat} {keys rows : List Nat}
    (success : readRawCentrePath555 s here keys rows = some last) : keys.length = rows.length := by
  have h := (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555
    s here keys rows last).mp success
  clear success
  induction h with
  | endAt => rfl
  | descend _ _ ih => exact congrArg Nat.succ ih

end Yulang.I107FixedGoals550
