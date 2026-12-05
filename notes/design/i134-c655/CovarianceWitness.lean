import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

/-- Use the authored callback's exact seed at the source ports, allowing
a single new effect only at the role head and its captured binder. -/
def strictRosterRows655 (b : BodyRow) (extra : String) : GlobalRows
  | .seed _ | .copiedSource _ | .argument _ => b.seed
  | .head _ | .binder _ => fun s => b.seed s ∨ s = extra

theorem strict_roster_rows_valid655 (p : InputRead) (extra : String) :
    SourceRosterRows p (strictRosterRows655 p.argument.body extra) := by
  refine ⟨⟨rfl,fun _ h => h,rfl⟩,?_⟩
  intro h member
  exact ⟨rfl,fun _ x => Or.inl x⟩

theorem strict_roster_rows_not_reverse655 (p : InputRead) (extra : String)
    (fresh : ¬ p.argument.body.seed extra) (head : HeadRead) :
    ¬ subRow (strictRosterRows655 p.argument.body extra (.head head.headerSite))
      (strictRosterRows655 p.argument.body extra (.argument p.argument.argumentSite)) := by
  exact fun back => fresh (back extra (.inr rfl))

/-- For every authorized read, testing a reverse constraint at any one of
its loaded heads loses a model, even though all other roster edges and
the pinned callback seed are kept. The extra label is assumed absent
from the callback, not absent from the file or effect universe. -/
theorem reverse_at_a_loaded_head_loses_model655 (p : InputRead) (extra : String)
    (fresh : ¬ p.argument.body.seed extra) (h : HeadRead) (mem : h ∈ p.loaded) :
    ∃ rows : GlobalRows,
      rows (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel (rosterFlows p) rows ∧
      subRow (rows (.argument p.argument.argumentSite)) (rows (.head h.headerSite)) ∧
      ¬ GlobalModel ((RowKey.head h.headerSite,RowKey.argument p.argument.argumentSite) ::
        rosterFlows p) rows := by
  let rows := strictRosterRows655 p.argument.body extra
  have source : SourceRosterRows p rows := strict_roster_rows_valid655 p extra
  have ⟨seed,global⟩ := (roster_model_exact p rows).mp source
  exact ⟨rows,seed,global,(source.2 h mem).2,fun reverse =>
    strict_roster_rows_not_reverse655 p extra fresh h (reverse _ List.mem_cons_self)⟩

theorem every_callback_in_fragment_has_strict_countermodel655 (p : InputRead) (h : HeadRead)
    (mem : h ∈ p.loaded) :
    ∃ extra : String, ¬ p.argument.body.seed extra ∧
      ∃ rows : GlobalRows, GlobalModel (rosterFlows p) rows ∧
      ¬ GlobalModel ((RowKey.head h.headerSite,RowKey.argument p.argument.argumentSite) ::
        rosterFlows p) rows := by
  have fresh : ∃ extra, ¬ p.argument.body.seed extra := by
    cases kind : p.argument.body with
    | pure => exact ⟨"F",by simp [BodyRow.seed,BodyRow.lower]⟩
    | operation family op =>
      by_cases e : family = "F"
      · exact ⟨"G",by simp [BodyRow.seed,BodyRow.lower,e]⟩
      · exact ⟨"F",by simpa [BodyRow.seed,BodyRow.lower,eq_comm] using e⟩
  obtain ⟨extra,notMember⟩ := fresh
  obtain ⟨r,_,whole,_,no⟩ := reverse_at_a_loaded_head_loses_model655 p extra notMember h mem
  exact ⟨extra,notMember,r,whole,no⟩

theorem checked_dictionary_reverse_loses_model655 {files : List OriginalFile}
    {q : OriginalOccurrence} {v : FinalView655} {d : GeneratedDictionary655}
    {r : MixedRoleResult655} (okay : checkFinalView655 files q v = true)
    (released : v.generatedDictionary = some d) (route : v.ruling = .delayed r)
    (extra : String) (fresh : ¬ r.source.inputs.source.argument.body.seed extra) :
    ∃ rows : GlobalRows,
      rows (.seed r.source.inputs.source.argument.callbackSite) =
        r.source.inputs.source.argument.body.seed ∧
      GlobalModel d.rowEdges rows ∧
      ¬ GlobalModel ((RowKey.head d.tape.selected.head.headerSite,
        RowKey.argument r.source.inputs.source.argument.argumentSite) :: d.rowEdges) rows := by
  obtain ⟨wr,wd⟩ := (checked_final_view_exact655 _ _ _).mp okay
  rw [route] at wr wd
  rw [released] at wd
  have auth : MixedRoleWritten655 files q r := wr.2.2
  have dict : GeneratedDictionaryWritten655 files q r d := wd
  obtain ⟨attached,_,_,_,_,_,_,_,_,_,flow⟩ := dict
  have selected := auth.2
  rw [attached] at selected
  obtain ⟨k,_,kept,_,_⟩ := selected
  have candidate : d.tape.selected ∈ r.source.inputs.rows := by
    have loc : d.tape.selected ∈ selectedMixedCandidates655 r.source.inputs k := by
      rw [kept]
      exact List.mem_cons_self
    exact (List.mem_filter.mp loc).1
  have roster := auth.1.2.2.1.2.1
  have load : d.tape.selected.head ∈ r.source.inputs.source.loaded := by
    rw [← roster]
    exact List.mem_map.mpr ⟨d.tape.selected,candidate,rfl⟩
  obtain ⟨rows,seed,all,_,no⟩ := reverse_at_a_loaded_head_loses_model655
    r.source.inputs.source extra fresh d.tape.selected.head load
  exact ⟨rows,seed,by simpa [flow] using all,by simpa [flow] using no⟩

#print axioms reverse_at_a_loaded_head_loses_model655
#print axioms every_callback_in_fragment_has_strict_countermodel655
#print axioms checked_dictionary_reverse_loses_model655
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
