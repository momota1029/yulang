import Yulang.GeneralDeclarativeI65I74G07CheckedFrameFootprint516

set_option maxHeartbeats 17000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 State Request visible)
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

abbrev CaptureWord516 := Nat × Nat × Nat

def packCaptureWord516 (c : Capture) : CaptureWord516 := (c.lower,c.center,c.upper)

def unpackCaptureWord516 (word : CaptureWord516) : Capture := ⟨word.1,word.2.1,word.2.2⟩

theorem the_capture_word_keeps_all_three_original_names516 (c : Capture) :
    unpackCaptureWord516 (packCaptureWord516 c) = c := by cases c; rfl

structure PositionalClauseWords516 where
  arguments : List CaptureWord516
  targets : List Nat

structure PositionalFrameWords516 where
  input : List CaptureWord516
  whereRows : List PositionalClauseWords516

def encodePositionalClauseWords516 (pl : Placement) (cl : Clause) : PositionalClauseWords516 :=
  ⟨List.ofFn (fun i : Fin cl.arguments.length => packCaptureWord516 (pl.compound cl i.val)),
    cl.outputs.map (fun e => pl.targets cl e.id)⟩

def encodePositionalFrameWords516 {s q} (f : AuthoredBodyFrame393 s q) : PositionalFrameWords516 :=
  ⟨(originalInputFootprintNames516 f.decl).map fun n => packCaptureWord516 (f.input n),
    f.decl.requirements.map (encodePositionalClauseWords516 f.placement)⟩

def decodePositionalClauseWords516 :
    List Clause → List PositionalClauseWords516 → Option (List OriginalClauseFootprint516)
  | [],[] => some []
  | c::cs,w::ws => do
    if w.arguments.length = c.arguments.length ∧ w.targets.length = c.outputs.length then
      let rest ← decodePositionalClauseWords516 cs ws
      some (⟨c,w.arguments.map unpackCaptureWord516,
        c.outputs.zipWith (fun e n => (e.id,n)) w.targets⟩ :: rest)
    else none
  | _,_ => none

def decodePositionalFrameWords516 (d : Declaration) (w : PositionalFrameWords516) :
    Option OriginalFrameFootprint516 :=
  let names := originalInputFootprintNames516 d
  if w.input.length = names.length then
    (decodePositionalClauseWords516 d.requirements w.whereRows).map fun original =>
      ⟨names.zipWith (fun n packed => (n,unpackCaptureWord516 packed)) w.input,original⟩
  else none

private theorem finite_name_zipping_uses_only_original_coordinate_keys516 {A B C : Type}
    (xs : List A) (encode : A → B) (read : A → B → C) :
    xs.zipWith read (xs.map encode) = xs.map (fun a => read a (encode a)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]

theorem decoding_numeric_where_cells_retains_all_authoritative_clause_and_equation_ids516
    (cs : List Clause) (pl : Placement) :
    decodePositionalClauseWords516 cs (cs.map (encodePositionalClauseWords516 pl)) =
      some (cs.map (captureWhereFootprint516 pl)) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons,decodePositionalClauseWords516,encodePositionalClauseWords516,
      List.length_map,List.length_ofFn,true_and,↓reduceIte,ih,Bind.bind,Option.bind,
      captureWhereFootprint516,List.map_ofFn,Function.comp_def,the_capture_word_keeps_all_three_original_names516,
      finite_name_zipping_uses_only_original_coordinate_keys516]

theorem the_numeric_payload_roundtrips_exactly_as_the_finite_observed_frame_footprint516
    {s q} (f : AuthoredBodyFrame393 s q) :
    decodePositionalFrameWords516 f.decl (encodePositionalFrameWords516 f) =
      some (captureOriginalFootprint516 f) := by
  simp only [decodePositionalFrameWords516,encodePositionalFrameWords516,List.length_map,↓reduceIte,
    decoding_numeric_where_cells_retains_all_authoritative_clause_and_equation_ids516,
    Option.map_some,captureOriginalFootprint516,finite_name_zipping_uses_only_original_coordinate_keys516,
    the_capture_word_keeps_all_three_original_names516]

theorem malformed_numeric_binder_width_preserves_no_physical_frame516
    (d : Declaration) (w : PositionalFrameWords516)
    (bad : w.input.length ≠ (originalInputFootprintNames516 d).length) :
    decodePositionalFrameWords516 d w = none := by simp [decodePositionalFrameWords516,bad]

/-- Construct the finite body-frame data only after the original declared
row and its visible scope are independently established. -/
def rebuildFrameFromOriginalOrdinalWords516 {s : GeneralDeclarativeI65.State} {q : Request}
    (ordinal : Nat) (d : Declaration)
    (authored : (authoredRegistry s.current).declarations[ordinal]? = some d)
    (visibleRow : d ∈ visible s q) (w : PositionalFrameWords516) :
    Option (AuthoredBodyFrame393 s q) :=
  (decodePositionalFrameWords516 d w).map fun f =>
    ⟨ordinal,d,authored,visibleRow,decodePlacementFootprint516 f,decodeInputFootprint516 f⟩

theorem original_authorized_declaration_and_numeric_words_rebuild_its_same_finite_frame516
    {s q} (f : AuthoredBodyFrame393 s q) :
    rebuildFrameFromOriginalOrdinalWords516 f.ordinal f.decl f.authored f.inScope
      (encodePositionalFrameWords516 f) = some (restoreFiniteOriginalFrame516 f) := by
  cases f
  unfold rebuildFrameFromOriginalOrdinalWords516
  rw [the_numeric_payload_roundtrips_exactly_as_the_finite_observed_frame_footprint516]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
