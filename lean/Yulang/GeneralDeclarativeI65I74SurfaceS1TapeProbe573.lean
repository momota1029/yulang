import Yulang.GeneralDeclarativeI65I74SurfaceS1Positive573

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

/-! A hand-addressed corpus probe, not an emitter for arbitrary files.
Coordinates and ownership below are written explicitly. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Probe573
open SurfaceA1Goal570.Positive
open Positive573

private def top (lo hi : Nat) (h : Header) : Top :=
  ⟨⟨⟨lo,hi⟩,sourceSlice seedFile ⟨lo,hi⟩⟩,h⟩

private def child (owner lo hi : Nat) (p : Piece) : Child :=
  ⟨owner,⟨⟨lo,hi⟩,sourceSlice seedFile ⟨lo,hi⟩⟩,p⟩

def seedTapeProbe : Tape :=
  ⟨481,[
    top 0 15 (.enumDecl "seed" "one"),
    top 16 35 (.enumDecl "stone" "pebble"),
    top 37 85 (.roleDecl "ShowAtom" "a" "x" "show_atom"),
    top 86 136 (.implDecl "ShowAtom" (.named "seed") "show_atom" "x" "u"),
    top 137 189 (.implDecl "ShowAtom" (.named "stone") "show_atom" "x" "u"),
    top 191 239 (.roleDecl "ShowPack" "a" "x" "show_pack"),
    top 240 319 (.implDecl "ShowPack" (.list "a") "show_pack" "xs" "u"),
    top 321 360 (.roleDecl "Keep" "a" "x" "keep"),
    top 361 408 (.implDecl "Keep" (.list "a") "keep" "xs" "u"),
    top 410 442 (.recursiveDecl "loop" "n" "next" "loop" "n"),
    top 444 480 (.callDecl "result" "show_pack")],[
    child 2 59 85 .roleSignature,
    child 3 130 136 (.memberQuoted "seed"),
    child 4 182 189 (.memberQuoted "stone"),
    child 5 213 239 .roleSignature,
    child 6 269 287 (.clause ⟨"a","ShowAtom"⟩),
    child 6 313 319 (.memberQuoted "pack"),
    child 7 339 360 .roleSignature,
    child 8 402 408 (.memberQuoted "kept"),
    child 9 428 442 .recursiveExpr,
    child 10 456 480 .callExpr,
    child 10 457 466 (.listItem (.variant "seed" "one"))],
    [3,4,6,8],[
      ⟨3,.implRole,2⟩,⟨3,.rigidHead,0⟩,⟨4,.implRole,2⟩,⟨4,.rigidHead,1⟩,
      ⟨6,.implRole,5⟩,⟨6,.whereRole,2⟩,⟨6,.whereBinder,6⟩,⟨8,.implRole,7⟩,
      ⟨9,.selfCallee,9⟩,⟨9,.selfArgument,9⟩,⟨10,.methodRole,5⟩,⟨10,.receiverSource,0⟩],
    [[],[10],[10,10],[10],[10],[10,10],[10],[10,10],[10],[10,10],[10,10],[10]],10⟩

theorem seed_probe_reads_the_whole_literal_file :
    seedTapeProbe.rebuildStatements = some seedFile.statements ∧
    seedTapeProbe.rebuildBytes = seedFile.text.toUTF8.data.toList ∧
    seedTapeProbe.registry = (registryOrigins seedFile).map Prod.snd ∧
    (seedTapeProbe.atStatement seedTapeProbe.callOwner).map Located.value = some (.invocation seedCall) := by
  decide +kernel

theorem seed_where_and_member_have_distinct_sites_under_one_impl :
    OriginalPieceAt seedFile 6 (.clause ⟨"a","ShowAtom"⟩) ⟨269,287⟩ ∧
    OriginalPieceAt seedFile 6 (.memberQuoted "pack") ⟨313,319⟩ ∧
    OriginalLink seedFile ⟨6,.whereRole,2⟩ ∧
    OriginalLink seedFile ⟨6,.whereBinder,6⟩ := by
  refine ⟨⟨_,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl⟩,?_,?_⟩
  · exact ⟨seedImpl2,_,rfl,rfl,"show_atom","a","x",_,rfl⟩
  · exact ⟨seedImpl2,_,rfl,rfl,rfl,rfl⟩

/-- Even with the actual medium bytes and the actual finite interval,
the same evidence cannot turn a sibling owner into the author. -/
theorem exact_body_bytes_do_not_move_the_owner :
    ¬ OriginalPieceAt seedFile 4 (.memberQuoted "pack") ⟨313,319⟩ := by
  rintro ⟨row,read,inside,claim⟩
  have actual : row = ⟨⟨137,189⟩,.implementation seedImpl1⟩ :=
    (Option.some.inj (show some ⟨⟨137,189⟩,.implementation seedImpl1⟩ = some row from read)).symm
  subst row
  cases inside

def ownerMovedTape : Tape :=
  let moved := child 4 313 319 (.memberQuoted "pack")
  {seedTapeProbe with children := seedTapeProbe.children.set 5 moved}

theorem moving_only_the_body_owner_breaks_the_same_readback :
    ownerMovedTape.rebuildBytes = seedTapeProbe.rebuildBytes ∧
    ownerMovedTape.rebuildStatements = none := by
  decide +kernel

theorem no_tape_with_the_moved_body_can_be_exact :
    ¬ ExactTape seedFile 10 seedCall ownerMovedTape := by
  intro accepted
  have h : child 4 313 319 (.memberQuoted "pack") ∈ ownerMovedTape.children := by
    decide +kernel
  exact exact_body_bytes_do_not_move_the_owner ((accepted.childrenExact _).mp h).1

def keepOneDuplicateOut : Tape := {seedTapeProbe with registry := [3,4,7,9]}

theorem the_duplicate_impl_cannot_be_filtered_from_the_frozen_output (t : Tape)
    (skips : t.registry = keepOneDuplicateOut.registry) : ¬ ExactTape dupFile 11 dupCall t := by
  intro accepted
  have all := accepted.allRegistry
  rw [skips,duplicate_input_keeps_both_original_seats.2.2.1] at all
  have size := congrArg List.length all
  cases size

/-- The parent and payload can agree while only the raw child slice is
forged. Whole-file round trips alone do not authenticate that slice. -/
def wrongBytesChild : Child := ⟨6,⟨⟨313,319⟩,[34,116,97,112,101,34]⟩,.memberQuoted "pack"⟩

def wrongChildBytesTape : Tape :=
  {seedTapeProbe with children := seedTapeProbe.children.set 5 wrongBytesChild}

theorem wrong_child_bytes_can_pass_both_round_trips :
    wrongChildBytesTape.rebuildStatements = some seedFile.statements ∧
    wrongChildBytesTape.rebuildBytes = seedFile.text.toUTF8.data.toList := by
  decide +kernel

theorem frozen_exact_tape_rejects_a_same_span_byte_substitution :
    ¬ ExactTape seedFile 10 seedCall wrongChildBytesTape := by
  intro good
  have h : wrongBytesChild ∈ wrongChildBytesTape.children := by decide +kernel
  have same := ((good.childrenExact _).mp h).2
  have unequal : wrongBytesChild.raw.bytes ≠ sourceSlice seedFile wrongBytesChild.raw.span := by
    decide +kernel
  exact unequal same

def wrongRoleLink : Link := ⟨6,.whereRole,5⟩

def wrongRoleTape : Tape :=
  {seedTapeProbe with links := seedTapeProbe.links.set 5 wrongRoleLink}

theorem changing_only_the_referenced_role_cannot_pass_exact_tape :
    ¬ ExactTape seedFile 10 seedCall wrongRoleTape := by
  intro good
  have mem : wrongRoleLink ∈ wrongRoleTape.links := by decide +kernel
  obtain ⟨d,clause,seen,atClause,kind⟩ := (good.allLinks _).mp mem
  change some (Statement.implementation seedImpl2) = some (Statement.implementation d) at seen
  have hd : d = seedImpl2 := Statement.implementation.inj (Option.some.inj seen).symm
  subst d
  have hc : clause = ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ :=
    (Option.some.inj (show some ⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ = some clause from atClause)).symm
  subst clause
  obtain ⟨m,b,r,span,role⟩ := kind
  change some (Statement.role "ShowPack" "a" "x" "show_pack" ⟨213,239⟩) =
    some (Statement.role "ShowAtom" b r m span) at role
  have bad : "ShowPack" = "ShowAtom" := (Statement.role.inj (Option.some.inj role)).1
  exact (show "ShowPack" ≠ "ShowAtom" by decide +kernel) bad

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Probe573
