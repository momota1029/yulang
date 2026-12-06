import Lean

namespace I137Intake660

def original : ByteArray := (include_str "fixtures/baseline-entry.yu").toUTF8
def commented : ByteArray := (include_str "fixtures/open-block-comment.yu").toUTF8
def oldLine : ByteArray := original.extract 1145 1202
def commentedLine : ByteArray := commented.extract 1148 1205

/-- Equal byte windows cannot carry evidence of different incoming lexical states. -/
theorem no_isolated_window_classifier_separates660
    {left right : ByteArray} (h : left = right) (judge : ByteArray → Bool) :
    ¬ (judge left = true ∧ judge right = false) := by
  subst right
  intro h
  exact Bool.noConfusion (h.1.symm.trans h.2)

#print axioms no_isolated_window_classifier_separates660

end I137Intake660

open I137Intake660 in
def main : IO Unit := do
  unless oldLine == commentedLine && oldLine.size == 57 &&
      commented.extract 1144 1148 == " /*\n".toUTF8 do
    throw <| IO.userError "the pinned input windows or opener differ"
  IO.println "I-137 exact windows agree in Lean runtime; opener physically precedes the selected window"
