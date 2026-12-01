import Yulang.GeneralDeclarativeI65I74OriginalWhereLocal507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessBound349 (Path)

/-- Separate the graph construction from the endpoint lookups. -/
def queryOldPathTable507 (table : IndexedPathTable506) (a b : Nat) : Option Path :=
  if a=b then some (.refl a) else lookupIndexedPath506 table a b

@[simp] theorem old_path_query_on_original_table507 (s : GeneralDeclarativeHead320.State) (a b : Nat) :
    queryOldPathTable507 (originalIndexedBoundTable506 s) a b = readOriginalIndexedBoundPath506 s a b := rfl

def fixedVariableWireFromTable507 (table : IndexedPathTable506)
    (c : Nat → Capture) (m : Mode) (name binder : Nat) : Option G06ReadWire499 := do
  let lexical := byMode (c binder) m
  let there ← queryOldPathTable507 table name lexical
  let back ← queryOldPathTable507 table lexical name
  pure (.capture there back)

theorem returned_fixed_variable_wire_checks507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (name binder : Nat)
    {w : G06ReadWire499}
    (h : fixedVariableWireFromTable507 (originalIndexedBoundTable506 s) c m name binder = some w) :
    checkG06Read499 s c m name (.variable binder) w = true := by
  unfold fixedVariableWireFromTable507 at h
  change (Option.bind _ (fun l => Option.bind _ (fun r => some (G06ReadWire499.capture l r)))) = _ at h
  obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  simp only [old_path_query_on_original_table507] at hl hr
  exact Bool.and_eq_true_iff.mpr
    ⟨returned_original_indexed_bound_is_an_actual_old_wire_path506 _ _ _ hl,
      returned_original_indexed_bound_is_an_actual_old_wire_path506 _ _ _ hr⟩

theorem old_checked_variable_wire_can_be_rebuilt_locally507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (name binder : Nat)
    (l r : Path) (h : checkG06Read499 s c m name (.variable binder) (.capture l r) = true) :
    (fixedVariableWireFromTable507 (originalIndexedBoundTable506 s) c m name binder).isSome = true := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  let n := byMode (c binder) m
  have there : (readOriginalIndexedBoundPath506 s name n).isSome = true := by
    rw [read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506]
    simpa [OpenTail414.checkDirectBound496] using
      (OpenTail414.check_directed_bound_exact496 s name n).mpr (GeneralDeclarativeWitnessBound349.sound hl)
  have back : (readOriginalIndexedBoundPath506 s n name).isSome = true := by
    rw [read_original_indexed_bound_path_succeeds_exactly_when_old_bound_is_true506]
    simpa [OpenTail414.checkDirectBound496] using
      (OpenTail414.check_directed_bound_exact496 s n name).mpr (GeneralDeclarativeWitnessBound349.sound hr)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp back
  simp [fixedVariableWireFromTable507,n,ha,hb]

/-- A small generic guard used on *one candidate at a time*. -/
def keepCheckedOldWire507 {α : Type} (check : α → Bool) (candidate : Option α) : Option α :=
  candidate.filter check

theorem keep_checked_wire_exact507 {α : Type} (check : α → Bool) (candidate : Option α) (w : α) :
    keepCheckedOldWire507 check candidate = some w ↔ candidate = some w ∧ check w = true := by
  exact Option.filter_eq_some_iff

def firstCheckedOldWire507 {α β : Type} (ls : List α)
    (check : β → Bool) (make : α → Option β) : Option β :=
  ls.findSome? (fun p => keepCheckedOldWire507 check (make p))

theorem first_checked_old_wire_really_checks507 {α β : Type} {ls : List α}
    {check : β → Bool} {make : α → Option β} {b : β}
    (found : firstCheckedOldWire507 ls check make = some b) : check b = true := by
  obtain ⟨_,p,_,_,h,_⟩ := List.findSome?_eq_some_iff.mp found
  exact ((keep_checked_wire_exact507 check (make p) b).mp h).2

theorem first_checked_old_wire_finds_any_checked_candidate507 {α β : Type} {ls : List α}
    {check : β → Bool} {make : α → Option β} {a : α} {b : β}
    (seen : a ∈ ls) (got : make a = some b) (ok : check b = true) :
    (firstCheckedOldWire507 ls check make).isSome = true := by
  rw [firstCheckedOldWire507,List.isSome_findSome?,List.any_eq_true]
  exact ⟨a,seen,Option.isSome_iff_exists.mpr ⟨b,(keep_checked_wire_exact507 ..).mpr ⟨got,ok⟩⟩⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
