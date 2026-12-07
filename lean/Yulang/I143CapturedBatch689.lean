import Yulang.I143IntervalPacket689

/-! Repeat the authored captured-let use arbitrarily many times
without merging the local operation rows. Each closure takes a new
local instantiation of the original poly-bound run, while all have
the same captured outer row. -/
namespace Yulang.I143.C689.CapturedBatch
open Yulang.I143.C687
open Common (Ty Row rowLe rowJoin rowEmpty)
open CommonEffectRecursiveSource (Expr Typing Binding)
open CommonEffectRequestGeneration (Computation)
open C680.FreeAxisFamily (row)
open C679.LetEta (pure comp_refl)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative infer)
open CapturedBoth (runAST useAST capturedEnv outerEnv run_at use_at
  thunk runResult closure flip other declaration sig signatures unit)

def index : Bool → Nat | false => 0 | true => 1
def key : Bool → Nat | false => flip | true => other
theorem lookup (use : Bool) : signatures[index use]? = some (sig (key use)) := by cases use <;> rfl

def tuple : List Bool → Resolved 1
  | [] => .lit .unit
  | b::tail => .pair (useAST (index b)) (tuple tail)

def tupleTy (cap : Row) : List Bool → Ty
  | [] => unit
  | b::tail => Common.pair (closure cap (row (key b))).1 (tupleTy cap tail)

def author (uses : List Bool) : Resolved 1 :=
  .lam (.letE runAST (tuple uses))

def input (uses : List Bool) : Input 1 := ⟨[declaration flip,declaration other],[],author uses⟩

def witnessed (cap : Row) (uses : List Bool) : Computation :=
  pure (Comp.arrow Common.model (thunk cap) (pure (tupleTy cap uses)))

theorem tuple_typed (cap : Row) (uses : List Bool) :
    Typing signatures (capturedEnv cap) (tuple uses).embed (pure (tupleTy cap uses)) := by
  induction uses with
  | nil => exact .lit (comp_refl _)
  | cons b tail ih =>
    refine .pair (use_at cap (index b) (key b) (lookup b)) ih ?_
    exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩

theorem all_uses (cap : Row) (uses : List Bool) : Declarative (input uses) (witnessed cap uses) := by
  change Typing signatures [] (author uses).embed (witnessed cap uses)
  refine .lam (a := thunk cap) (b := pure (tupleTy cap uses)) ?_ (comp_refl _)
  exact .letValue (a := (CapturedBoth.runValue cap rowEmpty).1) rfl (run_at cap rowEmpty) (tuple_typed cap uses)

theorem admissible (uses : List Bool) : (input uses).Admissible := ⟨rfl,by change [flip,other].Nodup; decide⟩

theorem actual_if_checked (uses : List Bool) (cert : DirectReceipt.checked (input uses) = true) (cap : Row) :
    PipelineImage.Image (infer (input uses)) (witnessed cap uses) :=
  DirectReceipt.readback _ (admissible _) cert _ (all_uses cap uses)

def atUse (cap : Row) (uses : List Bool) (i : Fin uses.length) : Computation :=
  closure cap (row (key uses[i]))

theorem per_use_row (cap : Row) (uses : List Bool) (i : Fin uses.length) (p : Common.Occurrence) :
    (runResult cap (row (key uses[i]))).2 p ↔ cap p ∨ row (key uses[i]) p := Iff.rfl

theorem capture_present (cap : Row) (uses : List Bool) (p : Common.Occurrence) (seen : cap p) :
    ∀ i : Fin uses.length, (runResult cap (row (key uses[i]))).2 p :=
  fun _ => Or.inl seen

theorem no_cross_site (cap : Row) (uses : List Bool) (i : Fin uses.length)
    (p : Common.Occurrence) (notCaptured : ¬ cap p) (notOwn : p.1 ≠ key uses[i]) :
    ¬ (runResult cap (row (key uses[i]))).2 p := by
  intro h
  exact h.elim notCaptured (CapturedBothComparison.no_wrong_key _ _ notOwn)

end Yulang.I143.C689.CapturedBatch
