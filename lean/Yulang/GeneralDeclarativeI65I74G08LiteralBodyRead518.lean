import Yulang.GeneralDeclarativeI65I74G07MaterializeTape509
import Yulang.GeneralDeclarativeI65I74G07ReadOriginalOutputs509
import Yulang.GeneralDeclarativeI65I74G08OutputNames518

set_option maxHeartbeats 23000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarativeI65
  (AuthoredBodyFrame393 NamedMixedOutput401 frameWhereKids400)
open GeneralDeclarations (DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)
open ResidualScope508 (appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509 decodeRowWrite509)

structure LiteralG08Body518 (s : I72.State) (q : I72.Request) where
  frame : AuthoredBodyFrame393 s.core q
  identified : frame.decl.Identified
  outputs : ∀ i : Fin q.demand.outputs.length, NamedMixedOutput401 s.b6 frame i

def LiteralG08Body518.kids {s q} (body : LiteralG08Body518 s q) : List I72.Request :=
  frameWhereKids400 body.frame

def LiteralG08Body518.rows {s q} (body : LiteralG08Body518 s q) : List (RetainedEquation s) :=
  List.ofFn fun i => ⟨q,body.frame,i,body.outputs i⟩

def LiteralG08Body518.writes {s q} (body : LiteralG08Body518 s q) : List Check408.Write :=
  body.rows.map decodeRowWrite509

def readLiteralG08Body518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified) : Option (LiteralG08Body518 s q) :=
  (readAllOriginalOutputs518 f identified).map fun outputs => ⟨f,identified,outputs⟩

theorem each_genuine_body_replays_the_old_typed_atlas_without_an_output_witness518
    {s q} (body : LiteralG08Body518 s q) :
    readLiteralG08Body518 body.frame body.identified = some body := by
  cases body with
  | mk f identified outputs =>
    unfold readLiteralG08Body518
    rw [all_named_outputs_read_back_from_their_real_frame518 f identified outputs]
    rfl

theorem the_body_reader_preserves_original_frame_and_where_requests518
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q)
    (identified : f.decl.Identified)
    (b : LiteralG08Body518 s q) (run : readLiteralG08Body518 f identified = some b) :
    b.frame = f ∧ b.kids = frameWhereKids400 f := by
  obtain ⟨outputs,_,here⟩ := Option.map_eq_some_iff.mp run
  cases here
  exact ⟨rfl,rfl⟩

theorem plain_body_rows_at_each_index_have_exact_original_occurrence_and_literal_target518
    {s q} (b : LiteralG08Body518 s q) (i : Fin q.demand.outputs.length) :
    b.rows[i.val]? = some ⟨q,b.frame,i,b.outputs i⟩ ∧
    b.writes[i.val]? = some
      ⟨q.occurrence,b.frame.ordinal,i.val,q.demand.outputs[i],(b.outputs i).body,Check408.encodeRhs (b.outputs i).rhs⟩ := by
  have atI : b.rows[i.val]? = some ⟨q,b.frame,i,b.outputs i⟩ := by
    simp [LiteralG08Body518.rows,i.isLt]
  exact ⟨atI,by simp [LiteralG08Body518.writes,List.getElem?_map,atI]; rfl⟩

theorem literal_frame_writes_are_the_unmodified_legacy_B6_encoding_when_given_the_same_body518
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles e.frame.decl) :
    (LiteralG08Body518.mk e.frame checked.identified e.outputs).writes = Check408.encodedEventWrites e := by
  simp only [LiteralG08Body518.writes,LiteralG08Body518.rows,List.map_ofFn,Check408.encodedEventWrites]
  rfl

theorem actual_plain_body_output_targets_hold_in_all_fits_after_its_same_literal_rows518
    {p : FullProblem} {q : I72.Request} (b : LiteralG08Body518 p.old.state q)
    (m : I72.Model) (fit : FitsFull (appendExactRows509 p b.rows).state m) :
    FitsFull p.state m ∧ ∀ i : Fin q.demand.outputs.length,
      (⟨q,b.frame,i,b.outputs i⟩ : RetainedEquation p.old.state).Means m := by
  have same := (appending_original_target_rows_keeps_all_old_constraints509 p b.rows m).mp fit
  exact ⟨same.1,fun i => same.2 _ (List.mem_of_getElem?
      (plain_body_rows_at_each_index_have_exact_original_occurrence_and_literal_target518 b i).1)⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
