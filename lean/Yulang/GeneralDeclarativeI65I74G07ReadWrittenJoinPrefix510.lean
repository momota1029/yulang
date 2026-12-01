import Yulang.GeneralDeclarativeI65I74G07OrderedFrameFromTape510
import Yulang.GeneralDeclarativeI65ActualJoinFrame402

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (State WrittenJoinEvent381 OriginalJoinFrame402 ExecutedPrefix402 actualJoinContext402)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessCompiler350 (preparation portNames placed)
open GeneralDeclarations (Declaration)

private theorem compiled_join_prefix_has_the_same_literal_prepared_children510 {s : GeneralDeclarativeI65.State}
    (e : WrittenJoinEvent381 s) (data : GeneralDeclarativeHead320.State × List GeneralDeclarativeClauseBatch327.Port)
    (ran : preparation (actualJoinContext402 e) = some data) :
    e.authored.body.finished.kids = GeneralDeclarativeEmissionForest322.children
      (actualJoinContext402 e).decl (portNames (actualJoinContext402 e) data.2)
      (placed (actualJoinContext402 e) data.2) := by
  obtain ⟨actual⟩ := preoutput_prefix_of_real_execute402 e.authored.body.run
  have same : (actual.beforeWhere,actual.ports) = data := Option.some.inj (actual.ran.symm.trans ran)
  exact (congrArg Prod.snd same) ▸ actual.kids

def readWrittenJoinFrame510 {s : GeneralDeclarativeI65.State} (e : WrittenJoinEvent381 s) : Option (OriginalJoinFrame402 e) :=
  let ds := (authoredRegistry s.current).declarations
  let sameRole := fun d : Declaration => d.role == e.request.demand.role
  if old : (unfilterOrdinal395 sameRole ds 0).isSome then
    let i := (unfilterOrdinal395 sameRole ds 0).get old
    if declared : ds[i]? = some e.row then
      if ran : (preparation (actualJoinContext402 e)).isSome then
        let data := (preparation (actualJoinContext402 e)).get ran
        have replay : preparation (actualJoinContext402 e) = some data := (Option.some_get ran).symm
        some ⟨i,declared,(Option.some_get old).symm,
          ⟨data.1,data.2,replay,compiled_join_prefix_has_the_same_literal_prepared_children510 e data replay⟩⟩
      else none
    else none
  else none

theorem every_old_independent_written_join_has_its_original_preoutput_frame510 {s : GeneralDeclarativeI65.State}
    (e : WrittenJoinEvent381 s) (f : OriginalJoinFrame402 e) :
    readWrittenJoinFrame510 e = some f := by
  cases f with
  | mk i authored filtered storedPrep =>
    cases storedPrep with
    | mk before ports ran kids =>
      simp [readWrittenJoinFrame510,filtered,authored,ran]

theorem readback_of_a_written_join_does_not_need_a_candidate_report510 {s : GeneralDeclarativeI65.State}
    (e : WrittenJoinEvent381 s) : (readWrittenJoinFrame510 e).isSome = true := by
  obtain ⟨f⟩ := source_selected_join_has_preoutput402 e
  simp [every_old_independent_written_join_has_its_original_preoutput_frame510 e f]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
