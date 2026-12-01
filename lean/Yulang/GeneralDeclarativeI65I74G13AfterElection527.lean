import Yulang.GeneralDeclarativeI65I74G13ActualPostfit527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524
open OriginalDefault526
open CandidateTape485

def sourceVariableNames527 : List Pattern → Option (List Nat)
  | [] => some []
  | .var n :: tail => (sourceVariableNames527 tail).map (n :: ·)
  | _ :: _ => none

theorem source_variable_head_reader_checks_the_whole_original_syntax527
    (head : List Pattern) (ns : List Nat) :
    sourceVariableNames527 head = some ns ↔ head = ns.map Pattern.var := by
  induction head generalizing ns with
  | nil =>
    cases ns <;> simp [sourceVariableNames527]
  | cons p ps ih =>
    cases ns with
    | nil => cases p <;> simp [sourceVariableNames527]
    | cons n ns =>
      cases p <;> simp [sourceVariableNames527,Option.map_eq_some_iff,ih,and_assoc,and_comm]

def readOriginalVariableRow527 (q : Request) (d : Declaration) : Option (RepeatedRow403 q d) :=
  match hit : sourceVariableNames527 d.head with
  | none => none
  | some bs =>
    if h : bs.length = q.demand.arguments.length then
      some ⟨bs,(source_variable_head_reader_checks_the_whole_original_syntax527 ..).mp hit,h⟩
    else none

theorem the_existing_head_and_arity_reconstruct_exactly_its_original_variable_row527
    {q : Request} {d : Declaration} (row : RepeatedRow403 q d) :
    readOriginalVariableRow527 q d = some row := by
  have h := (source_variable_head_reader_checks_the_whole_original_syntax527 d.head row.binders).mpr row.literal
  unfold readOriginalVariableRow527
  split
  · rename_i absent
    rw [h] at absent
    cases absent
  · rename_i bs present
    have names : bs = row.binders := Option.some.inj (present.symm.trans h)
    subst bs
    rw [dite_eq_left row.sameArity]

structure AfterElectionCenterReport527 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) where
  chosen : Seat524
  frame : SelectedOutputFrame526 read chosen
  row : RepeatedRow403 p.old.root frame.frame.decl
  report : List CenterReceipt527

def prepareExactCentersAfterOriginalG10527 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) :
    Option (AfterElectionCenterReport527 read) := do
  let ⟨chosen,fr⟩ ← readSelectedOutputFrame526 read gate
  let row ← readOriginalVariableRow527 p.old.root fr.frame.decl
  pure ⟨chosen,fr,row,produceCenterTape527 Capture.center row.binders p.old.root.demand.arguments⟩

theorem original_winner_is_decided_before_the_report_reads_the_actual_center_rows527
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (out : AfterElectionCenterReport527 read) :
    prepareExactCentersAfterOriginalG10527 read gate = some out ↔
      ExactG10Winner524 read gate out.chosen ∧
      ExactCenterTape527 Capture.center out.row.binders p.old.root.demand.arguments out.report := by
  constructor
  · intro run
    obtain ⟨⟨seat,f⟩,original,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨row,rowRead,quoted⟩ := Option.bind_eq_some_iff.mp rest
    have same := Option.some.inj quoted
    subst out
    exact ⟨(selected_output_frame_reflects_original_complete_head_election526 ..).mp original,
      produce_center_tape_has_every_original_repetition_in_source_order527 ..⟩
  · rintro ⟨winner,rows⟩
    obtain ⟨seat,f,row,ws⟩ := out
    have selected := (selected_output_frame_reflects_original_complete_head_election526 read gate seat f).mpr winner
    have same := one_exact_ordered_center_tape_for_the_same_original_source527 rows
      (produce_center_tape_has_every_original_repetition_in_source_order527 ..)
    simp [prepareExactCentersAfterOriginalG10527,selected,
      the_existing_head_and_arity_reconstruct_exactly_its_original_variable_row527 row]
    exact same.symm

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
