import Yulang.GeneralDeclarativeI65I74G06RecursiveNatClause499
import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open Checker408 (Problem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning where_args)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonNominalFullCarrier (subtype_refl variant)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (openRow)
open OpenTail414.SpecX4 (bodies surface spanOrigins494 spanRoots494 spanRows494
  tripletAliasRows495 tripletAliasModel495 original_three_named_masks_have_a_fitting_model495)

private def compoundPattern : Pattern := .variant 99 (.record 20 (.var 14) (.var 8))
private def compoundClause : Clause := ⟨401,8,[.var 14,compoundPattern],[]⟩
private def nestedDeclaration : Declaration :=
  {realDeclaration498 with requirements := [firstClause498,compoundClause]}

private def nestedRows (correctUpper : Bool) : GeneralDeclarativeHead320.State :=
  {bothBounds498 with equations := bothBounds498.equations ++
    [⟨30,.variant 99 (.variable 40)⟩,openRow 40 20 1 2,
     ⟨31,.variant 99 (.variable 41)⟩,openRow 41 20 4 5,
     ⟨32,.variant 99 (.variable 42)⟩,openRow 42 (if correctUpper then 20 else 21) 7 8]}

private def sourceProblem (correctUpper : Bool) : Option Problem := do
  let program ← compile bodies
  let base := surface [nestedDeclaration]
  let source ← GeneralSourceMetadataBareBundle291.compile {base with roles := ⟨0,[⟨7,1,[]⟩,⟨8,2,[]⟩]⟩}
  let e : Environment := ⟨0,0,0,bodies,program,source⟩
  let s : GeneralDeclarativeI65.State := ⟨⟨e,nestedRows correctUpper,[]⟩,[],spanOrigins494,[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[91],⟨7,[spanRoots494],[]⟩⟩⟩

private def nestedFull (correctUpper : Bool) : FullProblem :=
  liftProblem ((sourceProblem correctUpper).get rfl)

private def nestedFrame (flag : Bool) :
    AuthoredBodyFrame393 (nestedFull flag).old.state.core (nestedFull flag).old.root := by
  have cell : OriginalRosterCell485 (nestedFull flag) 0 (0,nestedDeclaration) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by cases flag <;> decide +kernel)
  exact ⟨0,nestedDeclaration,cell.2.2,List.mem_of_getElem? cell.1,
    ⟨fun cl i => if cl.id = 401 ∧ i = 1 then ⟨30,31,32⟩ else ⟨91,92,93⟩,
      fun cl i => 400+cl.id+i⟩,
    fun n => if n = 14 then ⟨1,4,7⟩ else if n = 8 then ⟨2,5,8⟩ else ⟨75,76,77⟩⟩

private def inspectNested (flag : Bool) :=
  readG06OriginalLocation498 (nestedFull flag) (nestedFrame flag) ⟨0,0,8,1,1⟩

private def nestedSite : G06OriginalSite498 (nestedFull true) :=
  (inspectNested true).get (by decide +kernel)

private def legitKey : G06SiteKey498 :=
  ⟨0,0,0,8,1,401,1,[91,1],8,(2,5,8),[(1,4,7),(30,31,32)],[]⟩

private def identity (a : Nat) : G06ReadWire499 := .capture (.refl a) (.refl a)

private def lexical14 : GeneralDeclarativeWitnessBound349.Range := ⟨.interval 4,.interval 5⟩
private def lexical8 : GeneralDeclarativeWitnessBound349.Range := ⟨.interval 2,.interval 3⟩

private def literalWire : G06WhereWire499 := ⟨[lexical14],identity 1,identity 4,identity 7⟩

private def nestedMode (row name fld tail : Nat) : G06ReadWire499 :=
  .unary row name (.binary (row+1) fld tail (identity fld) (identity tail))

private def nestedWire : G06WhereWire499 :=
  ⟨[lexical14,lexical8],nestedMode 10 40 1 2,nestedMode 12 41 4 5,nestedMode 14 42 7 8⟩

private def legitimateNatWire := encodeG06WhereList499 [literalWire,nestedWire]

/-- The original role 8, not a singleton surrogate. Altering only the
nested upper record tag fails at the same true original child location. -/
theorem nested_original_clause_uses_natural_wire_and_exact_index499 :
    (inspectNested true).map G06OriginalSite498.key = some legitKey ∧
    checkG06OriginalWhereNat499 nestedSite legitimateNatWire = true ∧
    (inspectNested false).map G06OriginalSite498.key = some legitKey ∧
    ((inspectNested false).map (fun a => checkG06OriginalWhereNat499 a legitimateNatWire)).getD true = false := by
  decide +kernel

theorem nested_original_clause_rejects_trailing_tokens499 :
    checkG06OriginalWhereNat499 nestedSite (legitimateNatWire ++ [0]) = false := by
  decide +kernel

private def nestedModel : Model :=
  let old := tripletAliasModel495 99
  {old with assignment := fun n =>
    if n = 30 then (variant 99 (old.assignment 0).1, Common.rowEmpty)
    else if n = 31 then (variant 99 (old.assignment 3).1, Common.rowEmpty)
    else if n = 32 then (variant 99 (old.assignment 6).1, Common.rowEmpty)
    else old.assignment (if n = 40 then 0 else if n = 41 then 3 else if n = 42 then 6 else n)}

theorem the_nested_recursive_original_rows_have_a_real_fitting_model499 :
    Fits (nestedFull true).old.state nestedModel := by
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
    change row ∈ (nestedRows true).equations at mem
    simp only [nestedRows,bothBounds498,tripletAliasRows495,spanRows494,ite_true,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem
    change row ∈ [] at mem
    cases mem

theorem nested_original_nat_wire_has_where_meaning_in_same_model499 :
    let p := nestedFull true
    let a := nestedSite
    All₂ (WhereMeaning (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input nestedModel.assignment)
      a.child.demand.arguments a.clause.arguments :=
  where_args ((original_g06_where_nat_wire_exact499 _).mp ⟨legitimateNatWire,
      nested_original_clause_uses_natural_wire_and_exact_index499.2.1⟩) _
    the_nested_recursive_original_rows_have_a_real_fitting_model499.1.1

#print axioms g06_bound_prefix_parser_round_trip499
#print axioms g06_recursive_read_prefix_parser_round_trip499
#print axioms g06_recursive_forest_prefix_parser_round_trip499
#print axioms g06_range_list_prefix_round_trip499
#print axioms g06_where_arg_prefix_round_trip499
#print axioms g06_where_list_prefix_round_trip499
#print axioms decoded_g06_where_list_consumes_the_entire_packet499
#print axioms g06_where_nat_wire_round_trip499
#print axioms original_g06_where_nat_wire_exact499
#print axioms nested_original_clause_uses_natural_wire_and_exact_index499
#print axioms nested_original_clause_rejects_trailing_tokens499
#print axioms the_nested_recursive_original_rows_have_a_real_fitting_model499
#print axioms nested_original_nat_wire_has_where_meaning_in_same_model499

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
