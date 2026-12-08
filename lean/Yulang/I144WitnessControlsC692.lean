import Yulang.I144EscapeValidationC692

namespace Yulang.I144.C692.Finite.WitnessGate.Controls
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I141.C675 (Resolved)
open BaseUnionCode (mask)
open C692.ValidationControls (atBool atInt boolSample intSample opaqueSample)
open C692.PolyControls (tbl sendAST)

def valueTypeInput : SymbolicEntry.Input 1 := ⟨tbl,.letE (.lam (.app sendAST (.var 0))) (.var 0)⟩
def valueTypeProgram : Program 1 1 := .family valueTypeInput
def valuePlan : Escape.Plan valueTypeInput.table valueTypeInput.ast :=
  (Escape.compile valueTypeInput.table valueTypeInput.ast).get (by rfl)

theorem actual_exposed_value : Escape.candidate valueTypeProgram = .symbolic valueTypeInput valuePlan := rfl

def request (s : Sample) : Choice valuePlan := ⟨s.computation,s.immediate⟩

theorem bool_witness_works :
    (chosen (s := 1) atBool valueTypeInput valuePlan (request boolSample)).label = "witness checked" := rfl

theorem int_witness_unsuitable_at_bool :
    (chosen (s := 1) atBool valueTypeInput valuePlan (request intSample)).label = "witness unsuitable" := rfl

theorem int_witness_works_at_int :
    (chosen (s := 1) atInt valueTypeInput valuePlan (request intSample)).label = "witness checked" := rfl

theorem opaque_purity_pending :
    (chosen (s := 1) atBool valueTypeInput valuePlan (request opaqueSample)).label = "model pending" := rfl

theorem same_bool_fiber_inhabited : ∃ out, Typed valueTypeProgram (valuation atBool) out :=
  ⟨_,checked_source valueTypeInput atBool
    (chosen atBool valueTypeInput valuePlan (request boolSample)) _ rfl⟩

def two := C692.EscapeControls.twiceInput

def twoPlan : Escape.Plan two.table two.ast :=
  .lambda C692.EscapeControls.exposedTwiceBody C692.EscapeControls.twiceBody

def twoPicked : Choice twoPlan :=
  (effectSample (mask [.unit]) 99,
    ⟨C692.EscapeControls.twoPicks intSample.computation boolSample.computation,
      ((intSample.immediate,boolSample.immediate),())⟩)

theorem both_values_checked :
    (chosen (s := 1) atBool two twoPlan twoPicked).label = "witness checked" := rfl

end Yulang.I144.C692.Finite.WitnessGate.Controls
