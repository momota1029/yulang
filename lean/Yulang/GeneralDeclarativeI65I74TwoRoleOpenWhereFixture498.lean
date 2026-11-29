import Yulang.GeneralDeclarativeI65I74G06LiteralClause498
import Yulang.GeneralDeclarativeI65I74OriginalMaskTripletExamplesFixture498

set_option maxHeartbeats 12000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (bodies surface spanRows494 spanOrigins494 spanRoots494 tripletAliasRows495)
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open Checker408 (Problem)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (liftProblem FullProblem)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

def firstClause498 : Clause := ⟨88,7,[.var 14],[]⟩
def secondClause498 : Clause := ⟨144,8,[.var 14,.var 8],[]⟩
def realDeclaration498 : Declaration :=
  ⟨81,7,[.record 20 (.var 14) (.var 8)],[firstClause498,secondClause498],[],[]⟩

def bothBounds498 : GeneralDeclarativeHead320.State :=
  let rows := tripletAliasRows495 99
  {rows with normal := ⟨rows.normal.ordinary,rows.normal.intervals ++ [(1,4),(4,7)]⟩}

def originalTwoRoleProblem498 : Option Problem := do
  let program ← compile bodies
  let base := surface [realDeclaration498]
  let source ← GeneralSourceMetadataBareBundle291.compile {base with roles := ⟨0,[⟨7,1,[]⟩,⟨8,2,[]⟩]⟩}
  let e : Environment := ⟨0,0,0,bodies,program,source⟩
  let s : GeneralDeclarativeI65.State := ⟨⟨e,bothBounds498,[]⟩,[],spanOrigins494,[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61,89],⟨7,[spanRoots494],[]⟩⟩⟩

def sourceProblem498 : FullProblem :=
  liftProblem (originalTwoRoleProblem498.get rfl)

def sourceFrame498 : AuthoredBodyFrame393 sourceProblem498.old.state.core sourceProblem498.old.root := by
  have cell : OriginalRosterCell485 sourceProblem498 0 (0,realDeclaration498) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  exact ⟨0,realDeclaration498,cell.2.2,List.mem_of_getElem? cell.1,
    ⟨fun cl i => ⟨100+cl.id+i,200+cl.id+i,300+cl.id+i⟩,fun cl i => 400+cl.id+i⟩,
    fun n => if n = 14 then ⟨1,4,7⟩ else if n = 8 then ⟨2,5,8⟩ else ⟨75,76,77⟩⟩

def originalSixth498 : G06Location498 := ⟨0,0,8,1,1⟩

def exactSite498 : G06OriginalSite498 sourceProblem498 :=
  (readG06OriginalLocation498 sourceProblem498 sourceFrame498 originalSixth498).get (by decide +kernel)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
