import Yulang.OutputReplay
import Yulang.PortProjection

/-!
# §4.7, §6.3. A binding can carry a polymorphic dictionary demand

An initializer is an additional root of the value interface when
selecting a dictionary. A use can contribute new producers to any
unannotated negative slot. This includes slots inside a stored product.
A positive result, or an annotated argument with a rigid contract, does
not by itself justify waiting.

The replay consumes raw layout tables and a concrete pre-read graph.
It checks the signed traversal independently, then checks that the
actual pending set covers it. Additional reasons to wait are permitted.
The completion model is the one of `AssociatedBounds.Wave`. Connecting
all source substitutions to that model remains a separate obligation.
-/
namespace Yulang.UnifiedInference.InitializerInputs

open BoundaryShape (Path InterfaceEdge)
open OutputReplay (Snapshot Read)
open Fresh (Base)
open AssociatedBounds (atom)
open AssociatedBounds.Wave (Ready)

def check (ports : List BoundaryShape.Port) (root : Nat) (order : List Nat)
    (s : Snapshot) (r : Read) :=
  BoundaryShape.checkRoot ports root order &&
    order.all (fun n => n % 2 == 0 || (s.port (n / 2)).waiting) &&
    OutputReplay.check s r

variable {ports : List BoundaryShape.Port} {root i : Nat} {order : List Nat}
    {s : Snapshot} {r : Read}

/-- All paths through arrows, exposed products, lists, constructor
arguments and positive bounds are covered, including nested arrows. -/
theorem negative (ok : check ports root order s r)
    (path : Path (InterfaceEdge ports) (root,true) (i,false)) :
    (s.port i).waiting := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  have seen := (BoundaryShape.root_exact ok.1.1 (i,false)).mpr path
  have cov := ok.1.2 _ seen
  have odd : BoundaryShape.code (i,false) % 2 = 1 := by simp [BoundaryShape.code]
  have id : BoundaryShape.code (i,false) / 2 = i := by simp [BoundaryShape.code]; omega
  simpa only [odd, id, Nat.reduceBEq, Bool.false_or] using cov

theorem must_wait (ok : check ports root order s r)
    (path : Path (InterfaceEdge ports) (root,true) (i,false))
    (flex : (s.port i).annotated = false)
    (feeds : SccProjection.Path s.query.graph s.query.start i) :
    ¬ Ready s.pending s.query := by
  intro ready
  have blocked := ready i feeds
  simp [Snapshot.pending, negative ok path, flex] at blocked

theorem no_early_dictionary (ok : check ports root order s r)
    (path : Path (InterfaceEdge ports) (root,true) (i,false))
    (flex : (s.port i).annotated = false)
    (feeds : SccProjection.Path s.query.graph s.query.start i)
    (b : Base) :
    ¬ (r.blocked = false ∧ r.exact = some (atom b)) := by
  intro early
  have reads := (Bool.and_eq_true _ _ |>.mp ok).2
  have stable := (OutputReplay.selects reads b).mp early
  exact must_wait ok path flex feeds (AssociatedBounds.Wave.fixed.mp stable).1

end Yulang.UnifiedInference.InitializerInputs
