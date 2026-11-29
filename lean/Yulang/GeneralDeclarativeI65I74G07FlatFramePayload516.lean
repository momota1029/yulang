import Yulang.GeneralDeclarativeI65I74G07PositionalFrameWords516

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Declaration Clause)

def flattenCaptureWords516 : List CaptureWord516 → List Nat
  | [] => []
  | (a,b,c) :: rest => a :: b :: c :: flattenCaptureWords516 rest

def takeCaptureWords516 : Nat → List Nat → Option (List CaptureWord516 × List Nat)
  | 0, rest => some ([],rest)
  | count+1, a::b::c::rest => do
    let (words,left) ← takeCaptureWords516 count rest
    some ((a,b,c)::words,left)
  | _+1, _ => none

theorem taking_three_literals_per_original_capture_never_changes_the_following_fields516
    (words : List CaptureWord516) (suffix : List Nat) :
    takeCaptureWords516 words.length (flattenCaptureWords516 words ++ suffix) = some (words,suffix) := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨a,b,c⟩
    simp only [List.length_cons,flattenCaptureWords516,List.cons_append,takeCaptureWords516,ih,Bind.bind,Option.bind]

def takeLiteralTargetWords516 : Nat → List Nat → Option (List Nat × List Nat)
  | 0,rest => some ([],rest)
  | n+1,x::rest => do
    let (written,suffix) ← takeLiteralTargetWords516 n rest
    some (x::written,suffix)
  | _+1,[] => none

theorem taking_original_target_ordinals_keeps_the_exact_remaining_suffix516
    (words suffix : List Nat) :
    takeLiteralTargetWords516 words.length (words++suffix) = some (words,suffix) := by
  induction words with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons,List.cons_append,takeLiteralTargetWords516,ih,Bind.bind,Option.bind]

def flattenPositionalWhereWords516 : List PositionalClauseWords516 → List Nat
  | [] => []
  | w::rest => flattenCaptureWords516 w.arguments ++ w.targets ++ flattenPositionalWhereWords516 rest

def takeOriginalWhereWords516 : List Clause → List Nat →
    Option (List PositionalClauseWords516 × List Nat)
  | [],suffix => some ([],suffix)
  | c::cs,raw => do
    let (args,afterArgs) ← takeCaptureWords516 c.arguments.length raw
    let (targets,afterTargets) ← takeLiteralTargetWords516 c.outputs.length afterArgs
    let (rest,suffix) ← takeOriginalWhereWords516 cs afterTargets
    some (⟨args,targets⟩::rest,suffix)

theorem authored_clause_lengths_parse_each_actual_where_payload_and_leave_the_exact_tail516
    (declared : List Clause) (pl : GeneralDeclarativeEmissionForest322.Placement) (tail : List Nat) :
    takeOriginalWhereWords516 declared
      (flattenPositionalWhereWords516 (declared.map (encodePositionalClauseWords516 pl)) ++ tail) =
      some (declared.map (encodePositionalClauseWords516 pl),tail) := by
  induction declared with
  | nil => rfl
  | cons c rest ih =>
    let w := encodePositionalClauseWords516 pl c
    have args : w.arguments.length = c.arguments.length := by simp [w,encodePositionalClauseWords516]
    have targets : w.targets.length = c.outputs.length := by simp [w,encodePositionalClauseWords516]
    change takeOriginalWhereWords516 (c::rest)
      (((flattenCaptureWords516 w.arguments ++ w.targets) ++
        flattenPositionalWhereWords516 (rest.map (encodePositionalClauseWords516 pl))) ++ tail) =
      some (w::rest.map (encodePositionalClauseWords516 pl),tail)
    simp only [List.append_assoc,takeOriginalWhereWords516,← args,← targets,
      taking_three_literals_per_original_capture_never_changes_the_following_fields516,
      taking_original_target_ordinals_keeps_the_exact_remaining_suffix516,Bind.bind,Option.bind,ih]

def flattenPositionalFrameWords516 (w : PositionalFrameWords516) : List Nat :=
  flattenCaptureWords516 w.input ++ flattenPositionalWhereWords516 w.whereRows

def readPositionalFrameWithSuffix516 (d : Declaration) (wire : List Nat) :
    Option (PositionalFrameWords516 × List Nat) := do
  let (names,rest) ← takeCaptureWords516 (originalInputFootprintNames516 d).length wire
  let (clauses,suffix) ← takeOriginalWhereWords516 d.requirements rest
  some (⟨names,clauses⟩,suffix)

def readLiteralFramePayload516 (d : Declaration) (wire : List Nat) : Option OriginalFrameFootprint516 := do
  let (w,suffix) ← readPositionalFrameWithSuffix516 d wire
  if suffix = [] then decodePositionalFrameWords516 d w else none

theorem parsing_the_original_nat_frame_payload_has_an_exact_consumption_boundary516
    {s q} (f : AuthoredBodyFrame393 s q) (suffix : List Nat) :
    readPositionalFrameWithSuffix516 f.decl
      (flattenPositionalFrameWords516 (encodePositionalFrameWords516 f) ++ suffix) =
      some (encodePositionalFrameWords516 f,suffix) := by
  let n := (originalInputFootprintNames516 f.decl).map fun key => packCaptureWord516 (f.input key)
  let ws := f.decl.requirements.map (encodePositionalClauseWords516 f.placement)
  have len : n.length = (originalInputFootprintNames516 f.decl).length := by simp [n]
  unfold readPositionalFrameWithSuffix516
  change (takeCaptureWords516 (originalInputFootprintNames516 f.decl).length
    ((flattenCaptureWords516 n ++ flattenPositionalWhereWords516 ws) ++ suffix)).bind _ =
      some (encodePositionalFrameWords516 f,suffix)
  simp only [List.append_assoc,← len,
    taking_three_literals_per_original_capture_never_changes_the_following_fields516,Bind.bind,Option.bind,
    ws,authored_clause_lengths_parse_each_actual_where_payload_and_leave_the_exact_tail516]
  rfl

theorem literal_payload_without_extra_words_recovers_the_exact_finite_footprint516
    {s q} (f : AuthoredBodyFrame393 s q) :
    readLiteralFramePayload516 f.decl (flattenPositionalFrameWords516 (encodePositionalFrameWords516 f)) =
      some (captureOriginalFootprint516 f) := by
  have read := parsing_the_original_nat_frame_payload_has_an_exact_consumption_boundary516 f []
  simp only [List.append_nil] at read
  simp only [readLiteralFramePayload516,read,Bind.bind,Option.bind,↓reduceIte,
    the_numeric_payload_roundtrips_exactly_as_the_finite_observed_frame_footprint516]

theorem the_original_payload_rejects_any_nonempty_trailing_data516
    {s q} (f : AuthoredBodyFrame393 s q) (suffix : List Nat) (notEmpty : suffix ≠ []) :
    readLiteralFramePayload516 f.decl
      (flattenPositionalFrameWords516 (encodePositionalFrameWords516 f) ++ suffix) = none := by
  simp [readLiteralFramePayload516,parsing_the_original_nat_frame_payload_has_an_exact_consumption_boundary516,notEmpty]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
