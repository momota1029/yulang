import Yulang.GeneralDeclarativeI65I74ResidualWhereValue508
import Yulang.GeneralDeclarativeWitnessHeader349
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496

set_option maxHeartbeats 8000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
open GeneralDeclarativeI65 (B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeOrigins321 (Supported backed_iff)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open SourceSupport502.NativeCenter503 (fixedModes503)
open Checker408 (Problem)
open Fixture508 (int508 str508 endCode508)

def explicit509 : GeneralDeclarations.Equation := ⟨100,76,.app 20 []⟩
def parent509 : Declaration :=
  ⟨81,7,[.record 20 (.var 7) (.record 40 (.var 8) (.var 9)),.variant 60 (.var 9)],[⟨44,8,[.var 9],[]⟩],[explicit509],[]⟩
def leaf509 : Declaration := ⟨82,8,[.var 10],[],[],[]⟩
def bundle509 : InputBundle :=
  let ctor : List Row := [⟨20,some ⟨[],20⟩,.primitive (.scalar .int)⟩]
  ⟨⟨.absent,ctor⟩,⟨.absent,ctor⟩,⟨0,[⟨7,2,[(76,none)]⟩,⟨8,1,[]⟩]⟩,[parent509,leaf509]⟩

def front509 : CommonRoleCanonicalRows.Row Expr := [(20,.variable 51),(30,str508)]
def back509 : CommonRoleCanonicalRows.Row Expr := [(40,.variable 52),(20,str508),(50,int508)]
def selected509 : CommonRoleCanonicalRows.Row Expr := [(20,.variable 51),(40,.variable 52)]
def residual509 : CommonRoleCanonicalRows.Row Expr := [(30,str508),(50,int508)]
def stop509 := endCode508 .exact

def rows509 : List Equation :=
  [⟨0,withTail front509 (.variable 3)⟩,⟨3,withTail back509 stop509⟩,
   ⟨0,withTail selected509 (.variable 21)⟩,⟨21,withTail residual509 stop509⟩,
   ⟨0,.record 20 (.variable 51) (.variable 4)⟩,
   ⟨4,.record 40 (.variable 52) (.variable 21)⟩,⟨10,.variant 60 (.variable 21)⟩]

def envOpt509 : Option Environment := do
  let c ← compile fixedModes503
  let b ← GeneralSourceMetadataBareBundle291.compile bundle509
  pure ⟨0,0,0,fixedModes503,c,b⟩

def core509 : GeneralDeclarativeI65.State :=
  ⟨⟨envOpt509.get (by decide +kernel),⟨⟨[],[]⟩,rows509⟩,[]⟩,
    List.replicate 21 [],[],[]⟩

def use509 : Use core509.current.environment 20 0 :=
  (readUse core509.current.environment 20 0).get (by decide +kernel)

theorem mode509 : use509.mode = .primitive (.scalar .int) := rfl

def plan509 : B6MixedRhs401 core509 false (normalize (bodyPattern (.explicit explicit509))) :=
  .scalar 20 .int use509 mode509

def root509 : I72.Request := ⟨[61,4],⟨7,[⟨0,0,0⟩,⟨10,10,10⟩],[⟨76,89⟩]⟩⟩
def child509 : I72.Request := ⟨[61,4,0],⟨8,[⟨21,21,21⟩],[]⟩⟩

def atlas509 : B6OccurrenceAtlas401 core509 := ⟨fun q o i body =>
  if q.occurrence == [61,4] && o == 0 && i.val == 0 then
    if h : body = .explicit explicit509 then some (h.symm ▸ plan509) else none
  else none⟩

def problem509 : FullProblem := liftProblem ⟨⟨core509,atlas509⟩,root509⟩

def backing509 : Supported problem509.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom e
    | .source => e ∈ rows509
    | .output _ => False
  ordinary := by
    intro e origin h
    cases origin with
    | source => exact h
    | output _ => exact False.elim h

def ledger509 : SourceLedger502 problem509 where
  done := fun _ => False
  backed := backing509
  table := ⟨rows509,[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ h => h,fun _ e => False.elim (List.not_mem_nil e)⟩⟩
  released := by intro _ e; cases e
  visible := by
    intro e
    change e ∈ rows509 ↔ _
    rw [backed_iff]
    exact ⟨fun h => ⟨.source,h,.source⟩,fun ⟨_,h,k⟩ => by
      cases k with
      | source => exact h
      | completed bad => exact False.elim bad⟩

open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessModeCoverage357 (DeclarationCovered)

theorem coveredParent509 : DeclarationCovered core509.current.environment parent509 :=
  (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)

theorem coveredLeaf509 : DeclarationCovered core509.current.environment leaf509 :=
  (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Counterexample509
