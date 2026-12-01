import Yulang.GeneralDeclarativeI65I74G08LegacyWhereBoundary518
import Yulang.GeneralDeclarativeI65I74G08LiteralBodyRead518
import Yulang.GeneralDeclarativeI65I74G08AttachedFrameFixture518
import Yulang.GeneralDeclarativeWitnessModeDeclaration357

set_option maxHeartbeats 26000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarations (Declaration DeclarationChecked Clause)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open RetainedFull445 (FullProblem liftProblem)
open ResidualScope508 (requestEq509 appendExactRows509)

def literalPlainWhere518 : Clause := ⟨204,8,[],[]⟩
def literalPlainDefinition518 : GeneralDeclarations.Equation := ⟨205,76,.var 101⟩
def literalPlainDecl518 : Declaration :=
  ⟨81,7,[authoredPlainTagTree517 fixtureTag517 threeBinderTree517],
    [literalPlainWhere518],[literalPlainDefinition518],[]⟩
def literalNullaryChildDecl518 : Declaration := ⟨82,8,[],[],[],[]⟩

def literalPlainBundle518 : InputBundle :=
  ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,⟨0,[⟨7,1,[(76,none)]⟩,⟨8,0,[]⟩]⟩,
    [literalPlainDecl518,literalNullaryChildDecl518]⟩

def literalPlainEnv518 := (prepare literalPlainBundle518).get (by decide +kernel)
def literalPlainCore518 : GeneralDeclarativeI65.State :=
  {mergeFixtureCore517 with current := {mergeFixtureCore517.current with environment := literalPlainEnv518}}

def literalPlainRequest518 : I72.Request := ⟨[710],⟨7,[⟨10,11,12⟩],[⟨76,80⟩]⟩⟩
def literalPlainChild518 : I72.Request := ⟨[710,0],⟨8,[],[]⟩⟩
def literalPlainBody518 : Body := .explicit literalPlainDefinition518

def literalPlainPlan518 : B6MixedRhs401 literalPlainCore518 false
    (normalize (bodyPattern literalPlainBody518)) := .binder 101 ()

def literalPlainAtlas518 : B6OccurrenceAtlas401 literalPlainCore518 :=
  ⟨fun q o i body =>
    letI := requestEq509
    if q = literalPlainRequest518 ∧ o = 0 ∧ i.val = 0 then
      if h : literalPlainBody518 = body then some (h ▸ literalPlainPlan518) else none
    else none⟩

def literalPlainState518 : I72.State := ⟨literalPlainCore518,literalPlainAtlas518⟩
def literalPlainProblem518 : FullProblem := liftProblem ⟨literalPlainState518,literalPlainRequest518⟩

theorem literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518 :
    DeclarationReady (authoredRegistry literalPlainCore518.current) literalPlainDecl518 := by
  open GeneralDeclarativeWitnessChecks349 in
    refine ⟨GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
      identified (by decide +kernel),produced (by decide +kernel),output_only (by decide +kernel),
      scope_sound (by decide +kernel),GeneralDeclarativeWitnessModeDeclaration357.scoped_decl
        ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)),?_⟩
  intro cl there
  have specific : cl = literalPlainWhere518 := List.mem_singleton.mp there
  subst cl
  exact ⟨original_nonempty_head_also_has_the_unsubstituted_nullary_descent518 _ _,
    original_nonempty_head_dominates_a_nullary_where_for_every_substitution518 _ _⟩

theorem the_real_plain_where_fixture_is_not_legacy_counts_covered518 :
    ¬ DeclarationChecked (authoredRegistry literalPlainCore518.current).constructors
      (authoredRegistry literalPlainCore518.current).roles literalPlainDecl518 :=
  generic_plain_merges_with_where_cannot_be_forced_through_legacy_counts_coverage518 literalPlainDecl518 0
    fixtureTag517 threeBinderTree517 rfl 101 102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    literalPlainWhere518 List.mem_cons_self

def literalPlainFrame518 : AuthoredBodyFrame393 literalPlainCore518 literalPlainRequest518 :=
  ⟨0,literalPlainDecl518,rfl,by decide +kernel,
    ⟨fun _ _ => ⟨0,0,0⟩,fun _ _ => 0⟩,twoIndependentBodyCaptures518⟩

def literalPlainRead518 : Option (LiteralG08Body518 literalPlainState518 literalPlainRequest518) :=
  readLiteralG08Body518 literalPlainFrame518
    literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518.identified

theorem exact_g08_lexical_body_preserves_its_real_where_and_its_written_associated_rhs518 :
    (literalPlainRead518.map fun b => (b.kids.map (fun q => (q.occurrence,q.demand.role)),
      b.writes.map (fun w => (w.occurrence,w.declarationOrdinal,w.outputOrdinal,w.target.target)))) =
      some ([([710,0],8)],[([710],0,0,80)]) := by
  decide +kernel

def relocatedPlainRequest518 : I72.Request := {literalPlainRequest518 with occurrence := [711]}
def relocatedPlainFrame518 : AuthoredBodyFrame393 literalPlainCore518 relocatedPlainRequest518 :=
  ⟨0,literalPlainDecl518,rfl,by decide +kernel,literalPlainFrame518.placement,literalPlainFrame518.input⟩

theorem the_same_name_and_body_at_a_different_occurrence_do_not_read_the_actual_B6_atlas518 :
    (readLiteralG08Body518 (s:=literalPlainState518) relocatedPlainFrame518
      literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518.identified).isSome =
        false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
