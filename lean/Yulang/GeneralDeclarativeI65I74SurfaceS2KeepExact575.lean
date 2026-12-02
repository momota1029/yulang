import Yulang.GeneralDeclarativeI65I74SurfaceS2SeedExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2Boundary575

/-! Concrete recursive-call witness for the frozen S2 condition. It
retains both real aliases without inserting a reverse RHS inequality. -/

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Keep575
open SurfaceA1Goal570.Positive Positive575
open Yulang.GeneralDeclarativeHead320 (Equation)

private theorem the_pre_call_sources_agree :
    ((List.range 10).all fun i => decide
      (captureFile.statements[i]? = seedFile.statements[i]?)) = true := by
  decide +kernel

theorem actual_keep_rec_lookup {i : Nat} {r : RecBinder} (h : RecAt captureFile i r) :
    i = 9 ∧ r = writtenLoop := by
  have e : atStmt captureFile i = some (.recursive r) := h
  have bound : i < 11 := Emit574.at_stmt_has_original_index e
  by_cases before : i < 10
  · have z : captureFile.statements[i]? = seedFile.statements[i]? :=
      of_decide_eq_true (List.all_eq_true.mp the_pre_call_sources_agree i (List.mem_range.mpr before))
    unfold atStmt at e
    rw [z] at e
    exact Seed575.actual_seed_rec_lookup e
  · have iTen : i = 10 := by omega
    subst i
    change some (Statement.invocation captureCall) = some (Statement.recursive r) at e
    have no := Option.some.inj e
    cases no

private theorem keep_has_no_enum_item (i : Nat) :
    ¬ SourceItem captureFile captureCall.item.value (.inl i) := by
  change (Sum.inl i : Nat ⊕ Nat) ∉ [Sum.inr 9]
  simp

private theorem keep_has_one_recursive_item (i : Nat) :
    SourceItem captureFile captureCall.item.value (.inr i) ↔ i = 9 := by
  change (Sum.inr i : Nat ⊕ Nat) ∈ [Sum.inr 9] ↔ i = 9
  simp

def keepCallTyping : CallTyping :=
  ⟨10,captureCall.site,⟨470,472⟩,.unitArg,.strResult,listKey,receiverType 10,itemType 10,
    .earlierReturn 9 "loop" "n" 0,[(7,"Keep")],some (7,"Keep")⟩

theorem keep_actual_call_typing :
    ExactCallTyping captureFile 10 captureCall keepCallTyping := by
  refine ⟨rfl,rfl,seed_and_keep_have_real_unit_and_str_tokens.2.1,rfl,rfl,rfl,
    rfl,rfl,enum_origin_and_actual_recursive_return_are_distinct.2,rfl,?_,?_⟩
  · intro i n h
    change (i,n) ∈ [(7,"Keep")] at h
    obtain ⟨ei,en⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    subst i; subst n
    exact seed_and_keep_have_real_unit_and_str_tokens.2.2.2
  · intro i n
    change some (7,"Keep") = some (i,n) ↔ [(7,"Keep")] = [(i,n)]
    simp

theorem actual_keep_only_the_written_recursive_annotation (x : RecTyping) :
    WrittenRec captureFile x ↔ x = loopTyping := by
  constructor
  · intro promise
    have shape := promise
    obtain ⟨s,r,loc,sh,_,_,_,_,_,_,_,_,_⟩ := shape
    have read : RecAt captureFile x.owner r := by
      unfold RecAt atStmt
      rw [loc]
      exact congrArg some sh
    exact one_written_recursive_receipt_per_owner promise
      loop_int_is_read_at_the_original_bytes.1 (actual_keep_rec_lookup read).1
  · rintro rfl
    exact loop_int_is_read_at_the_original_bytes.1

def keepTypedPrefix : TypedPrefix :=
  ⟨keepCallTyping,[loopTyping],[RootRow 10, RecRhsRow 9 writtenLoop],
    [(rhsType 9,returned 9),(returned 9,itemType 10),(itemType 10,returned 9)]⟩

theorem keep_all_raw_equations_are_written (e : Equation) :
    e ∈ keepTypedPrefix.equations ↔ SourceEquation captureFile 10 captureCall e := by
  change e ∈ [RootRow 10,RecRhsRow 9 writtenLoop] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨9,writtenLoop,rfl,h⟩)
  · intro h
    rcases h with h | ⟨i,src,eq⟩ | ⟨i,r,src,eq⟩
    · exact Or.inl h
    · exact (keep_has_no_enum_item i src).elim
    · obtain ⟨hi,hr⟩ := actual_keep_rec_lookup src
      subst i; subst r
      exact Or.inr eq

theorem keep_all_raw_intervals_are_written (e : Nat × Nat) :
    e ∈ keepTypedPrefix.intervals ↔ SourceInterval captureFile 10 captureCall e := by
  change e ∈ [(rhsType 9,returned 9),(returned 9,itemType 10),(itemType 10,returned 9)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl ⟨9,writtenLoop,rfl,h⟩
    · exact Or.inr ⟨9,(keep_has_one_recursive_item _).2 rfl,Or.inl h⟩
    · exact Or.inr ⟨9,(keep_has_one_recursive_item _).2 rfl,Or.inr h⟩
  · intro h
    rcases h with ⟨i,r,atRec,e⟩ | ⟨i,src,edges⟩
    · obtain ⟨hi,hr⟩ := actual_keep_rec_lookup atRec
      subst i; subst r
      exact Or.inl e
    · have idx := (keep_has_one_recursive_item _).1 src
      subst i
      exact Or.inr edges

theorem the_written_keep_typed_prefix_meets_every_S2_output_field :
    ExactPrefix captureFile 10 captureCall (Emit574.emittedTape captureFile 10) keepTypedPrefix := by
  refine ⟨⟨rfl,?_⟩,keep_actual_call_typing,?_,by decide,
    keep_all_raw_equations_are_written,keep_all_raw_intervals_are_written⟩
  · exact Emit574.emitted_tape_reads_actual_call
      (Emit574.syntax_scope_has_text_and_spans capture_scope).1 capture_call
  · intro x
    change x ∈ [loopTyping] ↔ WrittenRec captureFile x
    rw [List.mem_singleton,actual_keep_only_the_written_recursive_annotation]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Keep575
