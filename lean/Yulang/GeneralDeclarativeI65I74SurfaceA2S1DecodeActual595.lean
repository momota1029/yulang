import Yulang.GeneralDeclarativeI65I74SurfaceA2S1Decode595
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1TapeActual595

/-! Apply the byte-side literal decoder at actual Rust-observed sites.
A closed enum word stays distinct from a fresh apostrophe binder;
decoding these tokens does not choose an implementation or solve an equation. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.DecodeActual

open SurfaceA2Goal594 (File TypePiece)
open SurfaceA2Goal594.Actual (positive wrongAzure)
open Cst
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

theorem every_real_parser_rhs_decodes
    {e : (String × File) × List Mark} {m : Mark}
    (h : e ∈ cstFixtures) (obs : m ∈ e.2) (tag : isRhs m.site = true) :
    ∃ t, decodeOriginalRhs e.1.2 m = some t := by
  have scope := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Actual.fixture_keeps_syntax_scope
    (cst_fixture_is_complete h).2
  exact certified_rhs_has_a_decoded_literal scope (rust_cst_certifies_original_file h obs).1 tag

def readRustRhs (f : File) (xs : List Mark) (i : Nat) (s : Site) : Option TypePiece := do
  let m ← xs.find? (fun m => decide (m.owner = i ∧ m.site = s))
  decodeOriginalRhs f m

theorem actual_capture_and_late_mismatch_have_different_literal_tokens :
    readRustRhs positive rustSeed 7 .whereRhs = some (.outVar "r") ∧
    readRustRhs positive rustSeed 7 .implRhs = some (.outVar "r") ∧
    readRustRhs wrongAzure rustMismatch 7 .whereRhs = some (.named "azure") ∧
    readRustRhs wrongAzure rustMismatch 7 .implRhs = some (.named "rose") := by decide

theorem the_named_argument_whole_is_not_itself_a_decoded_rhs :
    readRustRhs positive rustSeed 7 .whereArg = none := by decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.DecodeActual
