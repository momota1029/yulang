import Yulang.GeneralDeclarativeI65I74G06CompoundWhere498
import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498

set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (bodies surface spanOrigins494 spanRoots494 spanRows494
  tripletAliasRows495 tripletAliasModel495 original_three_named_masks_have_a_fitting_model495)
open OpenTail414 (openRow)
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open Checker408 (Problem)
open RetainedFull445 (liftProblem FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning where_args)
open CommonNominalFullCarrier (subtype_refl)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

private def compoundClause498 : Clause :=
  ⟨401,8,[.var 14,.record 20 (.var 14) (.var 8)],[]⟩

private def actualCompoundDeclaration498 : Declaration :=
  {realDeclaration498 with requirements := [firstClause498,compoundClause498]}

private def writtenCompoundRows498 (upper : Bool) : GeneralDeclarativeHead320.State :=
  {bothBounds498 with equations := bothBounds498.equations ++
    [openRow 30 20 1 2,openRow 31 20 4 5] ++ (if upper then [openRow 32 20 7 8] else [])}

private def sourceCompoundProblem498 (upper : Bool) : Option Problem := do
  let program ← compile bodies
  let base := surface [actualCompoundDeclaration498]
  let source ← GeneralSourceMetadataBareBundle291.compile {base with roles := ⟨0,[⟨7,1,[]⟩,⟨8,2,[]⟩]⟩}
  let e : Environment := ⟨0,0,0,bodies,program,source⟩
  let s : GeneralDeclarativeI65.State := ⟨⟨e,writtenCompoundRows498 upper,[]⟩,[],spanOrigins494,[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[91],⟨7,[spanRoots494],[]⟩⟩⟩

private def compoundFull498 (upper : Bool) : FullProblem :=
  liftProblem ((sourceCompoundProblem498 upper).get rfl)

private def compoundFrame498 (upper : Bool) :
    AuthoredBodyFrame393 (compoundFull498 upper).old.state.core (compoundFull498 upper).old.root := by
  have cell : OriginalRosterCell485 (compoundFull498 upper) 0 (0,actualCompoundDeclaration498) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by cases upper <;> decide +kernel)
  exact ⟨0,actualCompoundDeclaration498,cell.2.2,List.mem_of_getElem? cell.1,
    ⟨fun cl i => if cl.id = 401 ∧ i = 1 then ⟨30,31,32⟩ else ⟨91,92,93⟩,
      fun cl i => 400+cl.id+i⟩,
    fun n => if n = 14 then ⟨1,4,7⟩ else if n = 8 then ⟨2,5,8⟩ else ⟨75,76,77⟩⟩

private def inspectCompoundSource498 (upper : Bool) :=
  readG06OriginalLocation498 (compoundFull498 upper) (compoundFrame498 upper) ⟨0,0,8,1,1⟩

private def compoundSourceSite498 : G06OriginalSite498 (compoundFull498 true) :=
  (inspectCompoundSource498 true).get (by decide +kernel)

def actualCompoundKey498 : G06SiteKey498 :=
  ⟨0,0,0,8,1,401,1,[91,1],8,(2,5,8),[(1,4,7),(30,31,32)],[]⟩

theorem literal_and_compound_where_keep_actual_source_rows_at_three_fresh_names498 :
    (inspectCompoundSource498 true).map G06OriginalSite498.key = some actualCompoundKey498 ∧
    checkG06OriginalSimpleClause498 compoundSourceSite498 = true ∧
    (inspectCompoundSource498 false).map G06OriginalSite498.key = some actualCompoundKey498 ∧
    ((inspectCompoundSource498 false).map checkG06OriginalSimpleClause498).getD true = false := by
  decide +kernel

theorem concrete_compound_clause_has_both_actual_source_meaning_rows498 :
    let p := compoundFull498 true
    let a := compoundSourceSite498
    All₂ (WhereArg p.old.state.core.current.ordinary
      (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
      a.child.demand.arguments a.clause.arguments := by
  exact checked_g06_mixed_original_clause_retains_every_where_input498 _ (by decide +kernel)

private def compoundModel498 : Model :=
  let prior := tripletAliasModel495 99
  {prior with assignment := fun n =>
    prior.assignment (if n = 30 then 0 else if n = 31 then 3 else if n = 32 then 6 else n)}

theorem the_written_compound_where_rows_have_a_real_fitting_model498 :
    Fits (compoundFull498 true).old.state compoundModel498 := by
  have old := original_three_named_masks_have_a_fitting_model495 99
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,old.2⟩
  · intro row mem
    change row ∈ [] at mem
    cases mem
  · intro pair mem
    change pair ∈ [(0,3),(3,6),(2,5),(5,8),(1,4),(4,7)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact old.1.1.1.2 (0,3) (by decide +kernel)
    · exact old.1.1.1.2 (3,6) (by decide +kernel)
    · exact old.1.1.1.2 (2,5) (by decide +kernel)
    · exact old.1.1.1.2 (5,8) (by decide +kernel)
    · exact subtype_refl _
    · exact subtype_refl _
  · intro row mem
    change row ∈ (writtenCompoundRows498 true).equations at mem
    simp only [writtenCompoundRows498,bothBounds498,tripletAliasRows495,spanRows494,ite_true,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem
    change row ∈ [] at mem
    cases mem

theorem the_mixed_where_clause_has_meaning_in_the_same_fitting_compound_model498 :
    let p := compoundFull498 true
    let a := compoundSourceSite498
    All₂ (WhereMeaning (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot)
      a.frame.names.input compoundModel498.assignment) a.child.demand.arguments a.clause.arguments :=
  where_args concrete_compound_clause_has_both_actual_source_meaning_rows498 _
    the_written_compound_where_rows_have_a_real_fitting_model498.1.1


#print axioms g06_compound_record_where_reads_all_actual_modes498
#print axioms g06_simple_where_arg_returns_the_real_placed_argument498
#print axioms g06_mixed_original_where_inputs_are_correlated498
#print axioms checked_g06_mixed_original_clause_retains_every_where_input498
#print axioms literal_and_compound_where_keep_actual_source_rows_at_three_fresh_names498
#print axioms concrete_compound_clause_has_both_actual_source_meaning_rows498
#print axioms the_written_compound_where_rows_have_a_real_fitting_model498
#print axioms the_mixed_where_clause_has_meaning_in_the_same_fitting_compound_model498
end Yulang.GeneralDeclarativeI65.I72.G06Scope498
