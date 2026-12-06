import Yulang.I137C661Transport

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
open I137Terminal661

/-- An intentionally conservative scope screen, not a declaration parser.
The exact archived parser controls use an empty external syntax
environment. No such promise can be inferred for arbitrary inputs. -/
def headingWords : Nat → List Char → List String
  | 0, _ => []
  | fuel+1, cs =>
    match cs.dropWhile horizontal with
    | [] => []
    | c::tail =>
      if nameHead c then
        String.ofList (c::tail.takeWhile nameTail) :: headingWords fuel (tail.dropWhile nameTail)
      else []

private def isVisibility (s : String) : Bool := ["pub","our","my"].contains s
private def isFixity (s : String) : Bool := ["prefix","infix","suffix","nullfix"].contains s

def afterVisibility : List String → List String
  | x::xs => if isVisibility x then xs else x::xs
  | [] => []

def afterLazy : List String → List String
  | "lazy"::xs => xs
  | xs => xs

def flagsOperatorHeader (line : String) : Bool :=
  (afterLazy (afterVisibility (headingWords 3 line.toList))).head?.any isFixity

def readsOperatorEnvelope (left : String) : Bool :=
  (left.splitOn "\n").all (fun line => !(flagsOperatorHeader line))

def OperatorEnvelopeWritten (left : String) : Prop :=
  ∀ line ∈ left.splitOn "\n", flagsOperatorHeader line = false

theorem operator_envelope_exact (left : String) :
    readsOperatorEnvelope left = true ↔ OperatorEnvelopeWritten left := by
  simp only [readsOperatorEnvelope,OperatorEnvelopeWritten,List.all_eq_true,Bool.not_eq_true']

def operatorScreen (files : List OriginalFile) (q : OriginalOccurrence) : Bool :=
  (lexicalPack files q).any (fun p =>
    (sourceSlices files p.call).any (fun (left,_) => readsOperatorEnvelope left))

def ScreenWritten (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p left line, LexicalPackWritten files q p ∧
    SlicesWritten files p.call left line ∧ OperatorEnvelopeWritten left

private theorem option_true (o : Option α) (pred : α → Bool) :
    o.any pred = true ↔ ∃ a, o = some a ∧ pred a = true := by
  cases o <;> simp [Option.any]

theorem operator_screen_exact (files : List OriginalFile) (q : OriginalOccurrence) :
    operatorScreen files q = true ↔ ScreenWritten files q := by
  simp only [operatorScreen,ScreenWritten,option_true,lexical_pack_exact]
  constructor
  · rintro ⟨p,pack,⟨left,line⟩,sl,g⟩
    exact ⟨p,left,line,pack,(slices_exact _ _ _ _).mp sl,
      (operator_envelope_exact _).mp g⟩
  · rintro ⟨p,left,line,pack,sl,g⟩
    exact ⟨p,pack,⟨left,line⟩,(slices_exact _ _ _ _).mpr sl,
      (operator_envelope_exact _).mpr g⟩

/-- Optional pre-freeze narrowing of the diagnostic pilot. This filters
only obvious declaration-shaped starts, including conservative false
negatives in opaque text. It neither proves the actual environment
empty nor establishes complete Rust parity. -/
def runScoped661 (files : List OriginalFile) (q : OriginalOccurrence) : Option Pilot650 := do
  let o ← runPilot661 files q
  match o with
  | .resolved _ => some o
  | .staticRejected _ => if operatorScreen files q then some o else none

def checkScoped661 (files : List OriginalFile) (q : OriginalOccurrence) (o : Pilot650) : Bool :=
  decide (runScoped661 files q = some o)

theorem scoped_diagnostic_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (ds : List MethodFault) :
    checkScoped661 files q (.staticRejected ds) = true ↔
      DiagnosticWritten files q ds ∧ ScreenWritten files q := by
  rw [← diagnostic_written_iff, ← operator_screen_exact]
  cases h : runPilot661 files q with
  | none => simp [checkScoped661,runScoped661,checkPilot661,h]
  | some out =>
    cases out with
    | resolved a => simp [checkScoped661,runScoped661,checkPilot661,h]
    | staticRejected old =>
      by_cases h' : operatorScreen files q = true <;>
        simp [checkScoped661,runScoped661,checkPilot661,h,h']

theorem scoped_resolved_unchanged (files : List OriginalFile) (q : OriginalOccurrence)
    (a : Pilot648) :
    checkScoped661 files q (.resolved a) = true ↔ checkPilot661 files q (.resolved a) = true := by
  cases h : runPilot661 files q with
  | none => simp [checkScoped661,runScoped661,checkPilot661,h]
  | some out =>
    cases out with
    | resolved a => simp [checkScoped661,runScoped661,checkPilot661,h]
    | staticRejected old =>
      by_cases h' : operatorScreen files q = true <;>
        simp [checkScoped661,runScoped661,checkPilot661,h,h']

#print axioms operator_screen_exact
#print axioms scoped_diagnostic_exact
#print axioms scoped_resolved_unchanged

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
