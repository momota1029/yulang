import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialRowReader632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderFailure631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 7500
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false

def trialKnownRoleNames632 (f : Source2) : List String :=
  f.rows.filterMap thisBinaryRoleName632

private theorem role_name_reads632 (r : Role2) (lex : (Row2.role r).lex = true) :
    readMultiNameFixed (Row2.role r).emit = some r.declaration.name := by
  have ar := binary_lex_role632 r lex
  have h := binary_role_ingress632 r ar.1 ar.2
  unfold readMultiNameFixed
  rw [trial_row_split_lines632 _ lex]
  simp only [trialRowLines632,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem exact_binary_role_names632 (xs : List Row2) (lex : xs.all Row2.lex = true) :
    ((xs.map Row2.emit).filter declaresMulti).mapM readMultiNameFixed =
      some (xs.filterMap thisBinaryRoleName632) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨lexR,lexXS⟩ : r.lex = true ∧ xs.all Row2.lex = true := by simpa using lex
    have st := binary_dispatch_exact632 r lexR
    cases r with
    | impl d =>
      simp only [List.map_cons,List.filter_cons,st,isBinaryRoleRow632,thisBinaryRoleName632,ih lexXS,
        Bool.false_eq_true,ite_false,List.filterMap_cons]
    | legacy d =>
      simp only [List.map_cons,List.filter_cons,st,isBinaryRoleRow632,thisBinaryRoleName632,ih lexXS,
        Bool.false_eq_true,ite_false,List.filterMap_cons]
    | role r =>
      simp only [List.map_cons,List.filter_cons,st,isBinaryRoleRow632,thisBinaryRoleName632,ih lexXS,
        ite_true,List.filterMap_cons,List.mapM_cons,role_name_reads632 r lexR,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem row_from_mem632 {α : Type} {ls : List α} {x : α} (h : x ∈ ls) :
    ∃ i : Nat, ls[i]? = some x := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,List.getElem?_eq_some_iff.mpr ⟨hi,e⟩⟩

private theorem mem_from_seen632 {α : Type} {ls : List α} {x : α} {i : Nat}
    (h : ls[i]? = some x) : x ∈ ls := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [← e]
  exact List.getElem_mem hi

theorem trial_known_names_occurrences632 (f : Source2) (name : String) :
    name ∈ trialKnownRoleNames632 f ↔
      ∃ (i : Nat) (r : Role2),f.rows[i]? = some (Row2.role r) ∧ r.declaration.name = name := by
  constructor
  · intro h
    obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp h
    cases r with
    | impl d => simp [thisBinaryRoleName632] at eq
    | legacy d => simp [thisBinaryRoleName632] at eq
    | role r =>
      obtain ⟨i,hi⟩ := row_from_mem632 hr
      exact ⟨i,r,hi,Option.some.inj eq⟩
  · rintro ⟨i,r,hr,rfl⟩
    exact List.mem_filterMap.mpr ⟨.role r,mem_from_seen632 hr,rfl⟩

/-- Exact row decoding from the fixed canonical role/impl partition and
ordinary-input lexical readiness, without using a stored decoded row. -/
theorem trial_rows_exact632 (f : Source2) (lex : f.rows.all Row2.lex = true)
    (partition : MultiHeaderPartition f) (ready : ∀ r ∈ f.rows,TrialRowReady632 r) :
    (f.rows.map Row2.emit).mapM (fixedTrialRowReader632 (trialKnownRoleNames632 f)) = some f.rows := by
  apply map_written_parser632
  intro r seen
  have rLex := List.all_eq_true.mp lex r seen
  obtain ⟨i,row⟩ := row_from_mem632 seen
  cases r with
  | role r => exact trial_role_block_exact632 _ _ rLex
  | impl d =>
    have hr : d.role ∈ trialKnownRoleNames632 f := by
      obtain ⟨j,r,jr,nm⟩ := partition.1 i d row
      exact (trial_known_names_occurrences632 f _).mpr ⟨j,r,jr,nm⟩
    exact trial_impl_block_exact632 _ _ rLex hr (ready _ seen)
  | legacy d =>
    apply trial_legacy_block_exact632 _ _ rLex
    intro iD e
    subst d
    intro h
    obtain ⟨j,r,hr,name⟩ := (trial_known_names_occurrences632 f _).mp h
    exact partition.2 i iD row j r hr name

/-- All lexical-readiness premises already follow from the old frozen
independent evidence. In particular a child cannot silently have arity
zero to make emission/parsing agree. -/
theorem raw_implies_trial_row_ready632 {bytes : ByteArray} {q : Nat} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (auth : RawMulti f p x l r) :
    ∀ row ∈ f.rows,TrialRowReady632 row := by
  rintro rd hm
  cases rd with
  | legacy d => trivial
  | role d => trivial
  | impl d =>
    obtain ⟨i,hi⟩ := row_from_mem632 hm
    obtain ⟨_,_,_,_,_,_,_,_,_,_,details,_,_⟩ := auth
    obtain ⟨_,_,_,n,_,_,hw⟩ := details i d hi
    refine ⟨?_,fun w m => raw_where_has_ordinary_input632 can (hw w m)⟩
    intro e
    simp [e] at n

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
