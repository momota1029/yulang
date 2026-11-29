import Yulang.GeneralDeclarativeI65I74OriginalWhereClause507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498

/-- The Option traversal preserves length and all value positions, including
duplicate inputs. It never sorts or filters a failing position. -/
theorem successful_ordered_mapM_keeps_getElem_and_length507
    {A B : Type} (search : A → Option B) (as : List A) {bs : List B}
    (found : as.mapM search = some bs) :
    as.length = bs.length ∧ ∀ i : Nat, bs[i]? = as[i]?.bind search := by
  induction as generalizing bs with
  | nil =>
    change some [] = some bs at found
    cases found
    exact ⟨rfl,fun _ => rfl⟩
  | cons a as ih =>
    rw [List.mapM_cons] at found
    change (Option.bind _ (fun b => Option.bind _ (fun later => some (b::later)))) = _ at found
    obtain ⟨b,hb,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨later,hl,found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨lengths,atIx⟩ := ih hl
    refine ⟨congrArg Nat.succ lengths,?_⟩
    intro i
    cases i with
    | zero => exact hb.symm
    | succ i => exact atIx i

theorem ordered_mapM_succeeds_exactly_when_each_position_could_succeed507
    {A B : Type} (search : A → Option B) (as : List A) :
    (as.mapM search).isSome = true ↔ ∀ a ∈ as, (search a).isSome = true := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.mapM_cons]
    change (Option.bind _ (fun b => Option.bind _ (fun later => some (b::later)))).isSome = true ↔ _
    cases h : search a <;> simp [h,← ih]
    cases h' : as.mapM search <;> simp

open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeSourceEmission322 (Names inputs useArg)
open CommonRoleOutermostResolver (All₂)

theorem ordered_original_where_input_search_exact507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (names : Names) (place : Nat → Capture) (i : Nat) (ps : List Pattern) :
    (findOriginalWhereInputs507 s cat interp names place i ps).isSome = true ↔
      All₂ (WhereArg s cat interp names.input) (inputs names place i ps) ps := by
  refine ⟨?_,ordered_original_where_inputs_complete507 s cat interp names place i ps⟩
  intro h
  induction ps generalizing i with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨ws,found⟩ := Option.isSome_iff_exists.mp h
    change (Option.bind _ (fun w => Option.bind _ (fun ws => some (w::ws)))) = _ at found
    obtain ⟨first,hf,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rest,hr,_⟩ := Option.bind_eq_some_iff.mp found
    exact .cons (checked_g06_recursive_where_arg_is_ordinary499
      (returned_local_where_arg_passes_the_old_checker507 hf))
      (ih (i+1) (Option.isSome_iff_exists.mpr ⟨rest,hr⟩))

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
