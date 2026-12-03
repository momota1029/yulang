import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootGuard606

/-! Read the actual sole ordinary child row after the root gate.
This receipt neither compares a named output nor authorizes a write. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Ground
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (Located)

structure ChildReceipt where
  demand : Demand
  head : OuterRead
  attempt : Attempt
  row : S3.TypedRow
  deriving DecidableEq, Repr

/-- A narrow read may produce no receipt; absence is not a new
diagnosis. Multiple true marks are not collapsed by output. -/
def readSoleOrdinaryChild (b : ByteArray) (q : Nat) : Option ChildReceipt := do
  let .ordinaryProbe (.inspected d h@(.named _ _ _) attempts) ← guardOriginalFirstProbe b q | none
  let [a] := attempts.filter Attempt.affirmed | none
  let (p,_) ← rosterOriginal b q
  let row ← p.declarations[a.implOrdinal]?
  if row.source == a.implOwner then some ⟨d,h,a,row⟩ else none

private theorem written_attempt_reads_its_exact_source_row
    {f : File} {w : Where} {a : Attempt} {rows : List S3.TypedRow}
    (table : S3.ExactTable f rows) (written : WrittenAttempt f w a) :
    ∃ row, rows[a.implOrdinal]? = some row ∧ row.source = a.implOwner ∧
      ∃ authored, S3.WrittenRow f a.implOwner row.span authored row ∧ authored.role = w.role := by
  obtain ⟨d,atImpl,role,ordinal,_⟩ := written
  obtain ⟨located,atLoc,descr⟩ := Option.map_eq_some_iff.mp atImpl
  have location : f.rows[a.implOwner]? = some (⟨located.span,.impl d⟩ : Located Stmt) := by
    cases located
    simp_all
  obtain ⟨row,hit,verified⟩ := table.forward _ _ _ location
  have idx : a.implOrdinal = I116.priorImplCount f a.implOwner := ordinal
  exact ⟨row,idx.symm ▸ hit,verified.1,d,verified.2.2.1.symm ▸ verified,role⟩

/-- Once the matched ordinary roster is in fact a singleton, the
reader retrieves the original written child row associated with that
true mark. No typed row or dictionary supplied by the caller is used. -/
theorem original_single_ground_child_supplies_its_actual_typed_source_row
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {d : Demand}
    {i k port : Nat} {attempts : List Attempt} {a : Attempt}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (observed : guardOriginalFirstProbe b q =
      some (.ordinaryProbe (.inspected d (.named i k port) attempts)))
    (one : attempts.filter Attempt.affirmed = [a]) :
    ∃ p ss w row, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      WrittenDemand b f q c p d w ∧ ExactOuter f q c p (.named i k port) ∧
      readSoleOrdinaryChild b q = some ⟨d,.named i k port,a,row⟩ ∧
      p.declarations[a.implOrdinal]? = some row ∧
      WrittenAttempt f w a ∧ a.expected = .rigid k ∧ a.affirmed = true ∧
      ∃ authored, S3.WrittenRow f a.implOwner row.span authored row ∧ authored.role = w.role := by
  obtain ⟨p,ss,reached,flag,got,roster,exactRoster,_,_,run,meaning⟩ :=
    original_file_root_gate_precedes_the_ordinary_first_probe b f q c auth call
  have same := Option.some.inj (run.symm.trans observed)
  subst got
  have exactBefore := meaning.2.2.1
  obtain ⟨_,w,whereD,exactOuter,_,exactMarks,_⟩ := exactBefore
  have isMember : a ∈ attempts.filter Attempt.affirmed := by simp [one]
  obtain ⟨inAttempts,passed⟩ := List.mem_filter.mp isMember
  obtain ⟨written,truth⟩ := (exactMarks a).mp inAttempts
  obtain ⟨other,j,q',sameOuter,expected⟩ := truth.mp passed
  have equalK := (OuterRead.named.inj sameOuter).2.1
  obtain ⟨row,hit,which,authored,isRow,isRole⟩ :=
    written_attempt_reads_its_exact_source_row exactRoster.prepared.declarations written
  exact ⟨p,ss,w,row,roster,exactRoster,whereD,exactOuter,
    by simp [readSoleOrdinaryChild,observed,one,roster,hit,which],
    hit,written,expected.trans (congrArg ExpectedHead.rigid equalK.symm),passed,authored,isRow,isRole⟩


private theorem singleton_child_reader_has_a_real_ground_probe
    {b : ByteArray} {q : Nat} {answer : ChildReceipt}
    (read : readSoleOrdinaryChild b q = some answer) :
    ∃ d i k port attempts a,
      guardOriginalFirstProbe b q = some (.ordinaryProbe (.inspected d (.named i k port) attempts)) ∧
      attempts.filter Attempt.affirmed = [a] := by
  cases root : guardOriginalFirstProbe b q with
  | none => simp [readSoleOrdinaryChild,root] at read
  | some obs =>
    cases obs with
    | stopsAtRecursiveRoot _ _ _ => simp [readSoleOrdinaryChild,root] at read
    | ordinaryProbe old =>
      cases old with
      | noUniqueRoot | noWrittenWhere | noChildHead => simp [readSoleOrdinaryChild,root] at read
      | inspected d h attempts =>
        cases h with
        | recordRoot _ _ _ _ => simp [readSoleOrdinaryChild,root] at read
        | named i k port =>
          cases passed : attempts.filter Attempt.affirmed with
          | nil => simp [readSoleOrdinaryChild,root,passed] at read
          | cons first rest =>
            cases rest with
            | nil => exact ⟨d,i,k,port,attempts,first,rfl,passed⟩
            | cons another more => simp [readSoleOrdinaryChild,root,passed] at read

/-- A successful file-first receipt certifies all of its own written
payload; an external caller need not furnish a matched roster. -/
theorem computed_child_receipt_certifies_its_own_written_payload
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {answer : ChildReceipt}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (read : readSoleOrdinaryChild b q = some answer) :
    ∃ p ss w i k port attempts,
      rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      guardOriginalFirstProbe b q = some (.ordinaryProbe (.inspected answer.demand answer.head attempts)) ∧
      answer.head = .named i k port ∧ ExactOuter f q c p answer.head ∧
      attempts.filter Attempt.affirmed = [answer.attempt] ∧
      WrittenDemand b f q c p answer.demand w ∧
      p.declarations[answer.attempt.implOrdinal]? = some answer.row ∧
      WrittenAttempt f w answer.attempt ∧ answer.attempt.expected = .rigid k ∧ answer.attempt.affirmed = true ∧
      ∃ authored, S3.WrittenRow f answer.attempt.implOwner answer.row.span authored answer.row ∧
        authored.role = w.role := by
  obtain ⟨d,i,k,port,attempts,a,old,one⟩ := singleton_child_reader_has_a_real_ground_probe read
  obtain ⟨p,ss,w,row,roster,exactRoster,whereD,head,ran,atRow,written,kind,passed,authored,stem,role⟩ :=
    original_single_ground_child_supplies_its_actual_typed_source_row auth call old one
  have same := Option.some.inj (read.symm.trans ran)
  subst answer
  exact ⟨p,ss,w,i,k,port,attempts,roster,exactRoster,old,rfl,head,one,whereD,atRow,written,
    kind,passed,authored,stem,role⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead.Ground
