import Yulang.GeneralDeclarativeI65I74OriginalG03bMaterializedSearch566
import Yulang.GeneralDeclarativeI65I74OriginalG03bExecutableFixture566

open Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
open Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
open Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.Fixture566

#print axioms Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566.explicitTables_correct
#print axioms Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566.buildBoundTable_matches
#print axioms Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566.buildReturnTable_matches
#print axioms Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566.findOriginalPositiveMaterialized566_matches

#eval [beforeGraph,oneDirectionGraph,afterGraph].map (fun g =>
  [0,1,2,3].map (fun i => (findOriginalPositiveMaterialized566 g i).isSome))

#eval (findOriginalPositiveMaterialized566 afterGraph 1).map (fun wire =>
  (checkOriginalReturn566 afterGraph 1 wire,wire.flatMap returnHopSlots566))
