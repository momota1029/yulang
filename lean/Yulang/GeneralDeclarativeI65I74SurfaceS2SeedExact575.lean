import Yulang.GeneralDeclarativeI65I74SurfaceS2Positive575

/-! A hand-authored witness below the fixed goal, only for the actual
seed source. It is not a lowerer for arbitrary S1 tapes. -/

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Seed575
open SurfaceA1Goal570.Positive Positive575
open Yulang.GeneralDeclarativeHead320 (Equation)

private def seedReadRec (i : Nat) : Option RecBinder :=
  (atStmt seedFile i).bind fun | .recursive r => some r | _ => none

private theorem seed_table_rec_rows :
    ((List.range 11).all fun i => decide (seedReadRec i =
      if i = 9 then some writtenLoop else none)) = true := by
  decide +kernel

theorem actual_seed_rec_lookup {i : Nat} {r : RecBinder} (h : RecAt seedFile i r) :
    i = 9 ∧ r = writtenLoop := by
  unfold RecAt at h
  have ib : i < 11 := Emit574.at_stmt_has_original_index h
  have got : seedReadRec i = some r := by simp [seedReadRec,h]
  have test : seedReadRec i = if i = 9 then some writtenLoop else none :=
    of_decide_eq_true (List.all_eq_true.mp seed_table_rec_rows i (List.mem_range.mpr ib))
  rw [test] at got
  by_cases hi : i = 9
  · simp [hi] at got
    exact ⟨hi,got.symm⟩
  · simp [hi] at got

private theorem seed_enum_origin (i : Nat) :
    SourceItem seedFile seedCall.item.value (.inl i) ↔ i = 0 := by
  change (Sum.inl i : Nat ⊕ Nat) ∈ [Sum.inl 0] ↔ i = 0
  simp

private theorem seed_has_no_recursive_item (i : Nat) :
    ¬ SourceItem seedFile seedCall.item.value (.inr i) := by
  change (Sum.inr i : Nat ⊕ Nat) ∉ [Sum.inl 0]
  simp

def seedCallTyping : CallTyping :=
  ⟨10,seedCall.site,⟨478,480⟩,.unitArg,.strResult,listKey,receiverType 10,itemType 10,
    .writtenEnum 0 "seed" "one",[(5,"ShowPack")],some (5,"ShowPack")⟩

theorem seed_actual_call_typing :
    ExactCallTyping seedFile 10 seedCall seedCallTyping := by
  refine ⟨rfl,rfl,seed_and_keep_have_real_unit_and_str_tokens.1,rfl,rfl,rfl,
    rfl,rfl,enum_origin_and_actual_recursive_return_are_distinct.1,rfl,?_,?_⟩
  · intro i n m
    change (i,n) ∈ [(5,"ShowPack")] at m
    obtain ⟨ei,en⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    subst i; subst n
    exact seed_and_keep_have_real_unit_and_str_tokens.2.2.1
  · intro i n
    change some (5,"ShowPack") = some (i,n) ↔ [(5,"ShowPack")] = [(i,n)]
    simp

theorem actual_seed_only_the_written_recursive_annotation (x : RecTyping) :
    WrittenRec seedFile x ↔ x = loopTyping := by
  constructor
  · rintro ⟨s,r,atRow,expr,param,annot,_,_,kind,out,rhs,_,field⟩
    have read : RecAt seedFile x.owner r := by
      unfold RecAt atStmt
      rw [atRow]
      exact congrArg some expr
    obtain ⟨who,recEq⟩ := actual_seed_rec_lookup read
    subst r
    rw [who] at atRow
    have shape : s = ⟨⟨410,442⟩,.recursive writtenLoop⟩ :=
      (Option.some.inj (show some _ = some s from atRow)).symm
    subst s
    cases x with
    | mk i name ann arg res rkey fld =>
      change i = 9 at who
      subst i
      change name = "n" at param
      change ann = ⟨421,424⟩ at annot
      change arg = .intParam at kind
      change res = returned 9 at out
      change rkey = rhsType 9 at rhs
      change fld = labelKey "next" at field
      subst name; subst ann; subst arg; subst res; subst rkey; subst fld
      rfl
  · rintro rfl
    exact ⟨⟨⟨410,442⟩,.recursive writtenLoop⟩,writtenLoop,
      rfl,rfl,rfl,rfl,rfl,by decide +kernel,rfl,rfl,rfl,by decide,rfl⟩

def seedTypedPrefix : TypedPrefix :=
  ⟨seedCallTyping,[loopTyping],
    [RootRow 10,NamedItemRow 10 0,RecRhsRow 9 writtenLoop],[(rhsType 9,returned 9)]⟩

theorem seed_all_raw_equations_are_written (e : Equation) :
    e ∈ seedTypedPrefix.equations ↔ SourceEquation seedFile 10 seedCall e := by
  change e ∈ [RootRow 10,NamedItemRow 10 0,RecRhsRow 9 writtenLoop] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨0,(seed_enum_origin _).2 rfl,h⟩)
    · exact Or.inr (Or.inr ⟨9,writtenLoop,rfl,h⟩)
  · intro h
    rcases h with h | ⟨i,src,eq⟩ | ⟨i,r,src,eq⟩
    · exact Or.inl h
    · have idx := (seed_enum_origin i).1 src
      subst i
      exact Or.inr (Or.inl eq)
    · obtain ⟨hi,hr⟩ := actual_seed_rec_lookup src
      subst i; subst r
      exact Or.inr (Or.inr eq)

theorem seed_all_raw_intervals_are_written (e : Nat × Nat) :
    e ∈ seedTypedPrefix.intervals ↔ SourceInterval seedFile 10 seedCall e := by
  change e ∈ [(rhsType 9,returned 9)] ↔ _
  rw [List.mem_singleton]
  constructor
  · intro h
    exact Or.inl ⟨9,writtenLoop,rfl,h⟩
  · intro h
    rcases h with ⟨i,r,atRec,h⟩ | ⟨i,src,_⟩
    · obtain ⟨hi,hr⟩ := actual_seed_rec_lookup atRec
      subst i; subst r
      exact h
    · exact (seed_has_no_recursive_item i src).elim

theorem the_written_seed_typed_prefix_meets_every_S2_output_field :
    ExactPrefix seedFile 10 seedCall (Emit574.emittedTape seedFile 10) seedTypedPrefix := by
  refine ⟨⟨rfl,?_⟩,seed_actual_call_typing,?_,by decide,
    seed_all_raw_equations_are_written,seed_all_raw_intervals_are_written⟩
  · exact Emit574.emitted_tape_reads_actual_call
      (Emit574.syntax_scope_has_text_and_spans seed_scope).1 seed_call
  · intro x
    change x ∈ [loopTyping] ↔ WrittenRec seedFile x
    rw [List.mem_singleton,actual_seed_only_the_written_recursive_annotation]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Seed575
