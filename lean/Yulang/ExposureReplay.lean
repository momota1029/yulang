import Yulang.ExposureSeed
import Yulang.WeakReplay

/-!
# Check the entire weak decision starting with raw roots

The producer lists used by all three passes must coincide. The trace
carries observed marks even for the non-emitting predecessor mode.
Neither a table of inherited products nor a list of exposed positions
is accepted on trust.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Replay

open WeakDisplays (Demands Role)
open WeakDisplays.Replay (Sample)
open Upper.History (edges edges_iff)

structure Trial where
  layout : Layout
  requests : Requests
  count : Nat
  marks : Array Pair
  result : Sample

def Trial.roots (t : Trial) := separate t.requests

def same (a b : Demands) := decide (a.display = b.display ∧ a.debug = b.debug)

theorem same_iff (a b : Demands) : same a b ↔ a = b := by
  cases a; cases b; simp [same]

def check (t : Trial) : Bool :=
  let g := t.layout
  edges (expanded g) &&
    t.roots.ids.all (fun i => decide (i < g.size)) &&
    decide (t.result.graph = sources g) &&
    decide (PackedDispatch.Rust.visit (expanded g) t.count (prepare g t.requests) = some t.marks) &&
    same t.result.receivers (outputs g t.marks) &&
    WeakDisplays.Replay.check t.result

structure Verified (t : Trial) : Prop where
  valid : Valid t.layout
  given : ∀ i ∈ t.roots.ids, i < t.layout.size
  shares : t.result.graph = sources t.layout
  installed : Stage t.layout t.roots t.count ⟨t.marks,[]⟩
  receivers : t.result.receivers = outputs t.layout t.marks
  solver : WeakDisplays.Replay.check t.result

variable {t : Trial}

theorem verified (ok : check t) : Verified t := by
  simp only [check,prepare_eq,Bool.and_eq_true,edges_iff,← valid_iff,List.all_eq_true,
    decide_eq_true_eq,PackedDispatch.Rust.visit_iff,same_iff] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem raw (ok : check t) :
    Steps t.layout t.result.low t.result.before t.roots
      t.count t.result.pops t.result.order t.result.out := by
  have v := verified ok
  have last := (WeakDisplays.Replay.verified v.solver).execution
  rw [v.shares,v.receivers] at last
  exact ⟨_,v.installed,last⟩

theorem cost_and_outcome (ok : check t) :
    Judgment t.layout t.result.low t.result.before t.roots t.result.out ∧
    Limit t.layout t.count t.result.pops t.result.order :=
  stages (verified ok).valid (raw ok)

theorem describes (ok : check t) : Describes t.layout t.roots t.result.receivers := by
  have v := verified ok
  have table := congrArg Packed.Buffer.table (measured v.valid v.installed).1
  change t.marks = _ at table
  rw [v.receivers,table]
  exact selected_iff v.valid t.roots

theorem decision (ok : check t) :
    t.result.error = none ↔ AllKnown t.layout t.result.low t.result.before t.roots := by
  have v := verified ok
  rw [WeakDisplays.Replay.decision v.solver,v.shares]
  exact (describes ok).ready

theorem per_role (ok : check t) (r : Role) (i : Nat) :
    i ∈ Exposure.given t.result.receivers r ↔ Selected t.layout t.roots r i :=
  describes ok r i

end Yulang.UnifiedInference.SccProjection.Exposure.Replay
