import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairTokenSound633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 7800
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

/-- Intermediate observations recovered from the actual byte reader.
They are conclusions about successful decoding, not input premises. -/
structure TrialFrame633 (bytes : ByteArray) (f : Source2) where
  body : String
  callText : String
  recursionText : String
  producerText : String
  consumerText : String
  rawRows : List String
  known : List String
  exactBytes : bytes = f.emit.toUTF8
  framed : unframe f.emit "" "\n" = some body
  blocks : (splitAll body "\n\n").reverse = callText :: recursionText :: rawRows.reverse
  calls : splitAll callText "\n" = [producerText,consumerText]
  producer : parseCall producerText = some (.call f.producer)
  names : (rawRows.filter declaresMulti).mapM readMultiNameFixed = some known
  rows : rawRows.mapM (fixedTrialRowReader632 known) = some f.rows
  recursive : I121.parseRec recursionText = some f.recursion
  consumer : parseCall2 consumerText = some f.consumer

/-- Every successful byte read gives its exact lexical frame, both calls,
all declaration parsers and the binary-role pass on the original blocks. -/
theorem actual_trial_frame_recovers633 {bytes : ByteArray} {f : Source2}
    (h : decodeTrial bytes = some f) : Nonempty (TrialFrame633 bytes f) := by
  change (do
    let text ← String.fromUTF8? bytes
    let blocks := splitAll (← unframe text "" "\n") "\n\n"
    let calls::recur::reverseDecls := blocks.reverse | none
    let [pd,co] := splitAll calls "\n" | none
    let .call producer ← parseCall pd | none
    let rows := reverseDecls.reverse
    let multiNames ← (rows.filter declaresMulti).mapM readMultiNameFixed
    let f : Source2 := ⟨← rows.mapM (fixedTrialRowReader632 multiNames),← I121.parseRec recur,
      producer,← parseCall2 co⟩
    if f.emit == text then some f else none) = some f at h
  obtain ⟨txt,utf,h⟩ := Option.bind_eq_some_iff.mp h
  have be : txt.toUTF8 = bytes := by
    unfold String.fromUTF8? at utf
    split at utf
    · cases utf; rfl
    · contradiction
  obtain ⟨body,bf,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  generalize hb : (splitAll body "\n\n").reverse = blocks at h
  cases blocks with
  | nil => simp [hb] at h
  | cons call rows =>
    cases rows with
    | nil => simp [hb] at h
    | cons recursive remaining =>
      dsimp only at h
      generalize hcs : splitAll call "\n" = calls at h
      cases calls with
      | nil => simp [hb,hcs] at h
      | cons producer rest =>
        cases rest with
        | nil => simp [hb,hcs] at h
        | cons consumer t =>
          cases t with
          | cons a b => simp [hb,hcs] at h
          | nil =>
            simp only [hb,hcs] at h
            obtain ⟨cp,hp,h⟩ := Option.bind_eq_some_iff.mp h
            cases cp <;> try contradiction
            rename_i cp
            obtain ⟨known,kn,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨rows,hr,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨rc,hrec,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · rename_i eq
              have exactShape := Option.some.inj h
              subst f
              have text := beq_iff_eq.mp eq
              refine ⟨⟨body,call,recursive,producer,consumer,remaining.reverse,known,?_,?_,?_,
                hcs,hp,kn,hr,hrec,hc⟩⟩
              · exact be.symm.trans (congrArg String.toUTF8 text.symm)
              · rw [text]; exact bf
              · simpa using hb
            · contradiction

/-- All lexical flags are recovered from successful parsing without
assuming a byte-canonical source witness. -/
theorem trial_frame_lexical633 {bytes : ByteArray} {f : Source2} (fr : TrialFrame633 bytes f) :
    f.rows.all Row2.lex = true ∧ f.recursion.lexical = true ∧
    (Row.call f.producer).lexical = true ∧
    (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex && f.consumer.second.lex) = true :=
  ⟨mapM_lexical633 (fun _ _ h => trial_row_parser_sound633 h) fr.rows,
    old_rec_parser_sound633 fr.recursive,old_call_parser_sound633 fr.producer,
    paired_call_parser_sound633 fr.consumer⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
