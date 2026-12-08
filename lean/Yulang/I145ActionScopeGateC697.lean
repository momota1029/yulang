import Yulang.I145TailReceiptBoundaryC697

/-! An independent syntactic refinement for just the immediate action of a
handler. It does not invoke inference, read the residual, or distinguish
the operation or fixture names. Other uses of functions are unaffected. -/
namespace Yulang.I145.C697.ActionScope

open Yulang.I144
open C690.Fragment (Program)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C696.Structural (CandidateF)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding Expr Typing SemanticSignature)

def bounded (env : List Bool) : Resolved s → Bool
  | .var j => env[j]?.getD false
  | .lit _ | .emptyRecord | .lam _ => true
  | .fst a | .snd a | .field _ a | .variant _ a | .request _ a =>
    bounded env a
  | .pair a b | .record _ a b => bounded env a && bounded env b
  | .letE a b => bounded env a && bounded (true :: env) b
  | .branch a b c => bounded env a && bounded env b && bounded env c
  | .handler _ _ a r q => bounded env a && bounded (true :: env) r && bounded (true :: true :: env) q
  | .app _ _ | .boundary _ _ => false

def allActions (env : List Bool) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam body => allActions (false :: env) body
  | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a =>
    allActions env a
  | .app a b | .pair a b | .record _ a b => allActions env a && allActions env b
  | .letE a b => allActions env a && allActions (true :: env) b
  | .branch a b c => allActions env a && allActions env b && allActions env c
  | .handler _ _ a r q =>
    bounded env a && allActions env a && allActions (true :: env) r &&
    allActions (true :: true :: env) q

def actionGate : Program s n → Bool
  | .ground i => allActions (i.context.map (fun _ => true)) i.body
  | .family i => allActions [] i.ast

def boundary (i : Program s n) : Bool :=
  Yulang.I145.C696.Structural.boundary i && actionGate i

def Proposed (i : Program s n) : Prop := boundary i = true
instance (i : Program s n) : Decidable (Proposed i) :=
  inferInstanceAs (Decidable (boundary i = true))

theorem narrower (i : Program s n) (h : Proposed i) : CandidateF i :=
  (Bool.and_eq_true_iff.mp h).1

namespace Controls
open C690.Controls (ground echo both one strip strip2 field branchPair send)
open Yulang.I145.C696.Controls (polyId recordChoice badCallee)

theorem keeps_required :
    Proposed (ground echo) ∧ Proposed (ground both) ∧ Proposed (ground one) ∧
    Proposed (ground strip) ∧ Proposed (ground strip2) ∧ Proposed (ground polyId) ∧
    Proposed (ground recordChoice) ∧ Proposed (ground field) ∧ Proposed (ground branchPair) ∧
    Proposed (ground badCallee) ∧ Proposed (Program.family (s := 1) send) ∧
    Proposed C692.PolyControls.escaping ∧ Proposed C693.Structural.RecordGap.program := by decide +kernel

theorem marks_actual_obstruction :
    ¬ Proposed Tail.Actual.selected ∧ CandidateF Tail.Actual.selected := by decide +kernel

end Controls
end Yulang.I145.C697.ActionScope
