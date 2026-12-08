import Yulang.I146CapturedRecordUsePublicC703
import Yulang.I144FamilyHandoffProofC695

/-! Derive eligibility from the old source grammar, not from a
successful traversal or a chosen model. Duplicate record tags remain
outside the old closure grammar even if the ordinary typing relation
has a model for them. -/
namespace Yulang.I146.C703.Capture.Scope

open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I144.C690.Fragment (Program F expr labels variables Binder)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C702.Records.Policy.Trees (ast)
open Yulang.I146.C702.Records.UseModel (Tree)

variable {n : Nat} {table : Table n}

def tags (fs : Spine table) : List Nat := fs.map Prod.fst

theorem data_in_scope_in_any_context (d : Expr table) (ctx : List Binder) :
    expr table.length ctx false d.ast = true := by
  induction d with
  | lit _ | emptyRecord => rfl
  | request op d found =>
    obtain ⟨hit,_⟩ := List.getElem?_eq_some_iff.mp found
    simp [Yulang.I146.C701.FamilyData.Expr.ast,expr,hit]
  | pair a b A B =>
    simp [Yulang.I146.C701.FamilyData.Expr.ast,expr,A,B]
  | variant k a A =>
    simpa only [Yulang.I146.C701.FamilyData.Expr.ast,expr] using A

theorem labels_are_computed_from_the_actual_record_spine (fs : Spine table) :
    labels (source fs) = if (tags fs).Nodup then some (tags fs) else none := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    rw [source,labels,ih]
    change ((if (tags ps).Nodup then some (tags ps) else none).bind fun tail =>
      if p.1 ∈ tail then none else some (p.1::tail)) =
      if (p.1::tags ps).Nodup then some (p.1::tags ps) else none
    by_cases h : (tags ps).Nodup
    · by_cases i : p.1 ∈ tags ps
      · simp only [List.nodup_cons,h,i,ite_true,Option.bind_some,not_true,false_and,ite_false]
      · simp only [List.nodup_cons,h,i,ite_true,Option.bind_some,not_false_eq_true,and_self,ite_false]
    · simp only [List.nodup_cons,h,ite_false,Option.bind_none,and_false]

theorem field_in_scope_iff_every_identity_read_is_the_captured_binder (f : Field table) :
    expr table.length [.ordinary,.ordinary] false f.ast = true ↔ ∀ j ∈ f.reads, j=0 ∨ j=1 := by
  induction f with
  | formal => simp [Field.ast,Field.reads,expr,variables]
  | data e => simp [Field.ast,Field.reads,data_in_scope_in_any_context]
  | via i a A =>
    have eligible : variables [.ordinary,.ordinary] true i = true ↔ i=0 ∨ i=1 := by
      cases i with
      | zero => decide
      | succ j =>
        cases j with
        | zero => decide
        | succ j => simp [variables]
    simp only [Field.ast,expr,Bool.and_eq_true_iff,A,Field.reads,List.forall_mem_cons,eligible]
  | pair l r L R =>
    simp only [Field.ast,expr,Bool.and_eq_true_iff,L,R,Field.reads,List.forall_mem_append]
  | variant k a A => exact A

theorem scope_of_a_record_is_its_distinct_labels_and_in_scope_reads (fs : Spine table) :
    expr table.length [.ordinary,.ordinary] false (source fs) = true ↔
      (tags fs).Nodup ∧ ∀ j ∈ readNames fs, j=0 ∨ j=1 := by
  induction fs with
  | nil => simp [source,expr,tags,readNames]
  | cons p ps ih =>
    have labelsGood : (labels (source (p::ps))).isSome = true ↔ (tags (p::ps)).Nodup := by
      rw [labels_are_computed_from_the_actual_record_spine]
      by_cases h : (tags (p::ps)).Nodup <;> simp [h]
    change ((labels (source (p::ps))).isSome && expr table.length [.ordinary,.ordinary] false p.2.ast &&
      expr table.length [.ordinary,.ordinary] false (source ps)) = true ↔ _
    simp only [Bool.and_eq_true_iff,labelsGood,field_in_scope_iff_every_identity_read_is_the_captured_binder,
      ih,readNames,List.forall_mem_append]
    constructor
    · rintro ⟨⟨tagsOK,left⟩,right⟩
      exact ⟨tagsOK,left,right.2⟩
    · rintro ⟨ok,left,right⟩
      have tail : (tags ps).Nodup := (List.nodup_cons.mp ok).2
      exact ⟨⟨ok,left⟩,tail,right⟩

theorem all_use_leaves_are_in_scope (operations : Nat) (t : Tree) :
    expr operations [.ordinary,.ordinary] false (ast t) = true := by
  induction t with
  | value | call _ => rfl
  | pair l r L R => simp [ast,expr,L,R]

def consistent (table : Table n) : Bool :=
  table.all (fun d => table.all (fun e => decide (d.declaration = e.declaration → d.center = e.center)))

theorem actual_old_source_membership_is_independent_of_any_type_result
    (fs : Spine table) (t : Tree) (known : OneCaptured fs) :
    F (Program.family (s := 1) ⟨table,program fs t⟩) ↔
      (tags fs).Nodup ∧ consistent table = true := by
  change ((true && ((expr table.length [.ordinary,.ordinary] false (source fs)) &&
    expr table.length [.ordinary,.ordinary] false (ast t))) && consistent table) = true ↔ _
  simp only [Bool.true_and,Bool.and_eq_true_iff,scope_of_a_record_is_its_distinct_labels_and_in_scope_reads,
    all_use_leaves_are_in_scope,and_true]
  constructor
  · rintro ⟨⟨h,_⟩,unique⟩
    exact ⟨h,unique⟩
  · rintro ⟨h,unique⟩
    exact ⟨⟨h,fun j m => Or.inr (known j m)⟩,unique⟩

end Yulang.I146.C703.Capture.Scope
