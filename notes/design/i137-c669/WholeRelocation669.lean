import MarkRelocate669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666 Dots.I137.C666.DocJudge

theorem tape_fuel_map_all (d fuel : Nat) (stack : List Char) (base : Nat) (t : List Char) :
    tapeFuel fuel stack (d+base) t =
      (tapeFuel fuel stack base t).map (List.map (moveZone d)) := by
  induction fuel generalizing stack base t with
  | zero => rfl
  | succ f ih =>
    cases t with
    | nil =>
      cases stack <;> rfl
    | cons c rest =>
      by_cases plain : tapeStep stack (c::rest) = none
      · simp [tapeFuel,plain]
      · cases st : tapeStep stack (c::rest) with
        | none => contradiction
        | some step =>
          have lifted := ih step.stack (base+utf8Width step.owned) step.tail
          rw [← Nat.add_assoc] at lifted
          cases tail : tapeFuel f step.stack (base+utf8Width step.owned) step.tail with
          | none => simp [tapeFuel,st,lifted,tail]
          | some zs => simp [tapeFuel,st,lifted,tail,move_zone_add]

theorem tape_masks_commute_with_prefix (pre raw before line : Bytes)
    (shape : TerminalWindow.Shape raw before line)
    (e : TerminalWindow.Boundary pre) (old : IncomingWritten raw) (clean : IncomingWritten (pre++raw)) :
    maskTape (pre++raw) = (maskTape raw).map (List.map (moveZone pre.length)) := by
  have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
  have q := (TerminalWindow.split_written_fixture _ _ _).mpr (terminal_insert_shape _ _ _ _ e shape)
  have a := (incoming_written_exact _).mpr old
  have b := (incoming_written_exact _).mpr clean
  cases d : String.fromUTF8? line.toByteArray with
  | none => simp [maskTape,a,b,p,q,d]
  | some t =>
    by_cases same : t.toByteArray.data.toList = line
    · simp [maskTape,a,b,p,q,d,same,tape_fuel_map_all]
    · simp [maskTape,a,b,p,q,d,same]

theorem raw_selector_commutes_with_prefix (pre raw before line : Bytes)
    (shape : TerminalWindow.Shape raw before line)
    (e : TerminalWindow.Boundary pre) (old : IncomingWritten raw) (clean : IncomingWritten (pre++raw)) :
    fixedSourcePlan (pre++raw) = (fixedSourcePlan raw).map (moveField pre.length) := by
  have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
  have q := (TerminalWindow.split_written_fixture _ _ _).mpr (terminal_insert_shape _ _ _ _ e shape)
  have mark : terminalMy (pre++raw) = terminalMy raw := by simp [terminalMy,p,q]
  have win : TerminalWindow.window raw = some (before.length,before.length+line.length) := by
    simp [TerminalWindow.window,p]
  have win' := terminal_window_relocation pre raw _ _ e win
  have mask := tape_masks_commute_with_prefix pre raw before line shape e old clean
  unfold fixedSourcePlan
  rw [mark]
  split
  · rfl
  · simp only [win,win',Option.bind_eq_bind,Option.bind_some,mask]
    cases mh : maskTape raw with
    | none => rfl
    | some zones =>
      simp only [Option.map_some,Option.bind_some]
      have eqZones : (zones.map (moveZone pre.length)).map Zone.range =
          (zones.map Zone.range).map (moveRange pre.length) := by
        simp [List.map_map,moveZone,Function.comp_def]
      rw [eqZones]
      let w : Range := ⟨before.length,before.length+line.length⟩
      have wh : 0 < w.hi := by
        have h : 0 < line.length := List.length_pos_iff.mpr shape.2.2.1
        simp [w]; omega
      let zs := zones.map Zone.range
      change (onlyNat (openers (pre++raw) (moveRange pre.length w)
        (zs.map (moveRange pre.length)))).bind _ = _
      rw [all_openers_relocate,only_mapped]
      cases o : onlyNat (openers raw w zs) with
      | none => rfl
      | some op =>
        simp only [Option.map_some,Option.bind_some]
        change (onlyNat (scopedCandidates (pre++raw) [41,46] (moveRange pre.length w)
          (zs.map (moveRange pre.length)))).bind _ = _
        rw [all_scoped_candidates_relocate,only_mapped]
        cases m : onlyNat (scopedCandidates raw [41,46] w zs) with
        | none => rfl
        | some k =>
          simp only [Option.map_some,Option.bind_some]
          change (fixedFieldAt (pre++raw) (moveRange pre.length w) (pre.length+op) (pre.length+k)
            (zs.map (moveRange pre.length))).bind _ = _
          rw [fixed_field_at_relocates pre raw w op k zs wh]
          cases p : fixedFieldAt raw w op k zs with
          | none => rfl
          | some x => rfl

theorem full_raw_call_commutes (pre raw before line : Bytes)
    (shape : TerminalWindow.Shape raw before line)
    (e : TerminalWindow.Boundary pre) (old : IncomingWritten raw) (clean : IncomingWritten (pre++raw)) :
    fullCall (pre++raw) = (fullCall raw).map (moveCall pre.length) := by
  unfold fullCall
  rw [raw_selector_commutes_with_prefix pre raw before line shape e old clean]
  cases q : fixedSourcePlan raw with
  | none => rfl
  | some a => exact full_at_rebase pre raw a

theorem byte_insertion_never_authorizes_using_old_native_snapshot
    (pre raw : Bytes) (path : String) (snap : OriginalWindowGuard.Observation)
    (previous : snap.sourceBytes = raw) (added : pre ≠ []) :
    checkFullCall path (pre++raw) snap = none := by
  have lengths : snap.sourceBytes.length ≠ (pre++raw).length := by
    rw [previous,List.length_append]
    have pos := List.length_pos_iff.mpr added
    omega
  have wrong : snap.sourceBytes ≠ pre++raw := fun h => lengths (congrArg List.length h)
  simp [checkFullCall,alignFixedSource,OriginalWindowGuard.inspectOriginal,wrong]

#print axioms tape_fuel_map_all
#print axioms tape_masks_commute_with_prefix
#print axioms raw_selector_commutes_with_prefix
#print axioms full_raw_call_commutes
#print axioms byte_insertion_never_authorizes_using_old_native_snapshot


theorem terminal_body_factorization (raw pre line : Bytes)
    (shape : TerminalWindow.Shape raw pre line) (clean : IncomingWritten raw) :
    fullCall raw = (fullCall (line++[10])).map (moveCall pre.length) := by
  have naked : TerminalWindow.Shape (line++[10]) [] line :=
    ⟨by simp,Or.inl rfl,shape.2.2⟩
  have empty : IncomingWritten (line++[10]) := ⟨[],line,"",naked,by decide,rfl,Or.inl rfl⟩
  have moved : pre++(line++[10]) = raw := by rw [shape.1,List.append_assoc]
  have h := full_raw_call_commutes pre (line++[10]) [] line naked shape.2.1 empty (moved ▸ clean)
  rwa [moved] at h

/-- Distinct clean prefixes of the same terminal body may yield different
absolute byte positions. Both raw verdicts factor through exactly the
same unprefixed terminal body; parsed ownership is explicitly separate. -/
theorem raw_occurrence_independent_of_clean_prefix
    (raw other pre after line : Bytes) (first : TerminalWindow.Shape raw pre line)
    (second : TerminalWindow.Shape other after line)
    (a : IncomingWritten raw) (b : IncomingWritten other) :
    (fullCall raw).isSome = (fullCall other).isSome := by
  rw [terminal_body_factorization _ _ _ first a,terminal_body_factorization _ _ _ second b]
  cases fullCall (line++[10]) <;> rfl

#print axioms terminal_body_factorization
#print axioms raw_occurrence_independent_of_clean_prefix

end Dots.I137.C669
