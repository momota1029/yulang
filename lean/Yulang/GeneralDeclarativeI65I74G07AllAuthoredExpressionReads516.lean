import Yulang.GeneralDeclarativeI65I74G07SelectedReportCoverage516

set_option maxHeartbeats 17000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralNominalCenteredHeadMatExpressions (Expr translate translateMany application)
open GeneralDeclarationPatterns (Pattern variablesArgs)
open GeneralNominalExpressionIntervals237 (reads readsMany)

mutual
def allAuthoredReads516 : Expr → List Nat
  | .variable n => [n]
  | .primitive _ xs | .nominal _ xs => allAuthoredReadsMany516 xs
  | .record _ x y | .join x y => allAuthoredReads516 x ++ allAuthoredReads516 y
  | .variant _ x => allAuthoredReads516 x

def allAuthoredReadsMany516 : List Expr → List Nat
  | [] => []
  | x :: xs => allAuthoredReads516 x ++ allAuthoredReadsMany516 xs
end

theorem all_authored_read_names_including_nominals_are_accumulated_in_source_order516
    (xs : List Expr) : allAuthoredReadsMany516 xs = xs.flatMap allAuthoredReads516 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [allAuthoredReadsMany516,List.flatMap_cons,ih]

theorem successful_application_translations_preserve_all_original_argument_read_names516
    (ok : application constructors interp name args = some e) :
    allAuthoredReads516 e = allAuthoredReadsMany516 args := by
  unfold application at ok
  obtain ⟨decl,_,compiled⟩ := Option.bind_eq_some_iff.mp ok
  split at compiled
  · split at compiled <;> (split at compiled <;> (first | cases Option.some.inj compiled; rfl | contradiction))
  · contradiction

mutual
theorem successful_authored_translation_preserves_all_raw_pattern_variables516
    (p : Pattern) (ok : translate constructors interp p = some e) :
    allAuthoredReads516 e = p.variables := by
  cases p with
  | var name =>
    cases Option.some.inj ok
    rfl
  | app name args =>
    obtain ⟨translated,sub,form⟩ := Option.bind_eq_some_iff.mp ok
    exact (successful_application_translations_preserve_all_original_argument_read_names516 form).trans
      (successful_authored_translations_preserve_all_raw_pattern_variables516 args sub)
  | record label a b =>
    obtain ⟨x,readX,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,readY,returned⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj returned
    change allAuthoredReads516 x ++ allAuthoredReads516 y = a.variables ++ b.variables
    rw [successful_authored_translation_preserves_all_raw_pattern_variables516 a readX,
      successful_authored_translation_preserves_all_raw_pattern_variables516 b readY]
  | variant label p =>
    obtain ⟨x,read,returned⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj returned
    change allAuthoredReads516 x = p.variables
    exact successful_authored_translation_preserves_all_raw_pattern_variables516 p read
  | join a b =>
    obtain ⟨x,readX,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,readY,returned⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj returned
    change allAuthoredReads516 x ++ allAuthoredReads516 y = a.variables ++ b.variables
    rw [successful_authored_translation_preserves_all_raw_pattern_variables516 a readX,
      successful_authored_translation_preserves_all_raw_pattern_variables516 b readY]
termination_by sizeOf p

theorem successful_authored_translations_preserve_all_raw_pattern_variables516
    (ps : List Pattern) (ok : translateMany constructors interp ps = some es) :
    allAuthoredReadsMany516 es = variablesArgs ps := by
  cases ps with
  | nil => cases Option.some.inj ok; rfl
  | cons head tail =>
    obtain ⟨x,readX,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,readRest,returned⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj returned
    change allAuthoredReads516 x ++ allAuthoredReadsMany516 xs = head.variables ++ variablesArgs tail
    rw [successful_authored_translation_preserves_all_raw_pattern_variables516 head readX,
      successful_authored_translations_preserve_all_raw_pattern_variables516 tail readRest]
termination_by sizeOf ps
end

mutual
theorem all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516
    (e : Expr) : reads e ⊆ allAuthoredReads516 e := by
  cases e with
  | «variable» n => exact fun _ => id
  | primitive tag es => exact all_actual_endpoint_read_names_many_are_also_full_authored_reads516 es
  | nominal tag es => exact fun _ h => False.elim (List.not_mem_nil h)
  | record tag a b =>
    intro n h
    rcases List.mem_append.mp h with ha|hb
    · exact List.mem_append_left _ (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 a ha)
    · exact List.mem_append_right _ (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 b hb)
  | variant tag a => exact all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 a
  | join a b =>
    intro n h
    rcases List.mem_append.mp h with ha|hb
    · exact List.mem_append_left _ (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 a ha)
    · exact List.mem_append_right _ (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 b hb)
termination_by sizeOf e

theorem all_actual_endpoint_read_names_many_are_also_full_authored_reads516
    (es : List Expr) : readsMany es ⊆ allAuthoredReadsMany516 es := by
  cases es with
  | nil => exact fun _ => id
  | cons a rest =>
    intro n h
    rcases List.mem_append.mp h with ha|hb
    · exact List.mem_append_left _ (all_actual_endpoint_read_names_are_among_the_full_raw_authored_reads516 a ha)
    · exact List.mem_append_right _ (all_actual_endpoint_read_names_many_are_also_full_authored_reads516 rest hb)
termination_by sizeOf es
end

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
