import VisibilityLedger660

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660

theorem written_where_windows_exclude_row_binder660
    {f : OriginalFile} {b : Block} {h : HeadRead} {pre : String}
    {text : List String} {w : List WhereAt}
    (exactSource : WhereWindowsWritten f b h pre text w) :
    ∀ c ∈ w, RowBinderOutOfWhere h c.clause := by
  induction exactSource with
  | nil _ => intro c hc; exact False.elim (List.not_mem_nil hc)
  | step _ _ kind _ tail ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | inside
    · exact kind
    · exact ih c inside

theorem authentic_candidate_where_uses_only_value_vars660
    {e : ReadEntry} {rs : List Role2} {a : ArgumentRead}
    {m : I133.ImplMethods} {c : WhereCandidate654}
    (tag : WhereCandidateWritten e rs a m c) :
    ∀ w ∈ c.clauses, RowBinderOutOfWhere c.head w.clause := by
  obtain ⟨_,_,whereRead,_,_,_,_,_⟩ := tag
  obtain ⟨_,_,_,_,source⟩ := whereRead
  exact written_where_windows_exclude_row_binder660 source

theorem wrong_kind_where_argument_cannot_authenticate660
    {f : OriginalFile} {b : Block} {h : HeadRead} {w : List WhereAt}
    (bad : ∃ c ∈ w, h.head.binder ∈ c.clause.args.flatMap Pat.vars) :
    readOriginalWhere f b ≠ some (h,w) := by
  rintro check
  obtain ⟨_,_,_,_,source⟩ := (original_where_exact _ _ _ _).mp check
  obtain ⟨c,clause,wrong⟩ := bad
  exact (written_where_windows_exclude_row_binder660 source c clause) wrong

private theorem corresponding_right_has_left
    {A B : Type} {relation : A → B → Prop} {xs : List A} {ys : List B}
    (comp : Corresponds relation xs ys) {y : B} (mem : y ∈ ys) :
    ∃ x ∈ xs, relation x y := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil mem)
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil mem)
    | cons z zs =>
      change relation x z ∧ Corresponds relation xs zs at comp
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨x,List.mem_cons_self,comp.1⟩
      · obtain ⟨a,am,r⟩ := ih comp.2 tail
        exact ⟨a,List.mem_cons_of_mem _ am,r⟩

/-- Applies to every loaded row (including a private one) of any
accepted typed ordinary result, before or independently of a winner. -/
theorem checked_loaded_where_arguments_are_not_row_binders660
    {files : List OriginalFile} {q : OriginalOccurrence} {j : JointReport}
    {p : ScopedTypedWhere654} (ok : checkJoint files q j = true)
    (typed : ordinaryTyped j.decision = some p) :
    ∀ c ∈ p.inputs.rows, ∀ w ∈ c.clauses, RowBinderOutOfWhere c.head w.clause := by
  have w := ordinary_typed_result_is_written660 ((checked_joint_exact659 _ _ _).mp ok).1 typed
  obtain ⟨e,rs,_,_,orig,_⟩ := w.2.2.1.2.2.2.2
  intro c inside
  obtain ⟨m,_,row⟩ := corresponding_right_has_left orig inside
  exact authentic_candidate_where_uses_only_value_vars660 row

#print axioms checked_loaded_where_arguments_are_not_row_binders660
#print axioms written_where_windows_exclude_row_binder660
#print axioms authentic_candidate_where_uses_only_value_vars660
#print axioms wrong_kind_where_argument_cannot_authenticate660
end C660
