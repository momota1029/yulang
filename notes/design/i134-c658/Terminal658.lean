import Entry658
import OrdinaryArgument

open C658Raw C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C658Source
set_option maxRecDepth 34000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def receiver : FieldLit := ⟨"w","z","ok"⟩
def parts : CallParts655 := ⟨"b",receiver.emit,"v","x"⟩
def term : UpperTerminal655 := slots655 finalBlock parts (.field receiver)
def front : Frontier655 := ⟨root,finalBlock,parts⟩
def row : BoundRow655 :=
  boundRow655 term (atBlock 12) (atBlock 9) (atBlock 11) "x" "A" "f" "f" "r"
    (.operation "E" "o") (some (atBlock 10,"E","o"))

theorem call_written : CallWritten root q finalBlock :=
  ⟨tailBlock,"my a = [e::t].p ()",finalBlock.text,rfl,by cbv,rfl,rfl,rfl,last_window⟩

theorem parts_written : PartsWritten655 finalBlock.text parts :=
  (parse_parts_exact655 _ _).mp (by cbv)

theorem front_seen : FrontierWritten655 files q front := ⟨root_written,call_written,parts_written⟩

theorem term_written : TerminalWritten655 root q term := by
  refine ⟨call_written,parts_written,(upper_receiver_exact655 _ _).mp (by cbv),rfl,?_,?_,?_⟩
  · exact suffix_cut 15 551 566 parts.receiver (by decide) (by decide) (by decide) (by cbv)
  · exact suffix_cut 15 568 569 "v" (by decide) (by decide) (by decide) (by cbv)
  · exact suffix_cut 15 571 572 "x" (by decide) (by decide) (by decide) (by cbv)

theorem term_read : readTerminal655 root q = some term :=
  (terminal_exact655 _ _ _).mpr term_written

theorem row_written : BoundRowWritten655 root term row := by
  refine ⟨atBlock 12,"x","A","f","f",atBlock 9,"A","r","f",atBlock 11,"f",
    .operation "E" "o",some (atBlock 10,"E","o"),construction,declaration,callback,operation,
    rfl,by decide,by decide,?_,rfl,?_⟩
  · intro loc eq; cases Option.some.inj eq; decide
  · refine ⟨suffix_cut 15 571 572 "x" (by decide) (by decide) (by decide) (by cbv),?_,?_,?_,?_,?_,?_⟩
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 9 407 409 "'r" (by decide) (by decide) (by cbv)) (by decide)
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 9 422 424 "'r" (by decide) (by decide) (by cbv)) (by decide)
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 12 489 490 "A" (by decide) (by decide) (by cbv)) (by decide)
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 11 474 480 "E::o()" (by decide) (by decide) (by cbv)) (by decide)
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 10 438 439 "E" (by decide) (by decide) (by cbv)) (by decide)
    · exact prefix_cut (C656OrdinaryBytes.entry_cut 10 449 450 "o" (by decide) (by decide) (by cbv)) (by decide)

theorem row_read : readBoundRow655 root term = some row :=
  (bound_row_exact655 _ _ _).mpr row_written

#print axioms front_seen
#print axioms term_written
#print axioms row_written
end C658Source
