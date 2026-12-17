import Yulang.RustSweep
import Yulang.SccKosaraju
import Yulang.SccKernel
import Yulang.SccCache

/-! Two independently usable entry points.

* `Input.fast_eq` needs only the bounds of the original arrays. Both
  partitions and all alias and empty-component decisions are computed.
* `Input.replay_eq` accepts external tables, including the observations
  from Rust. The kernel checks them against the original arrays.

Both preserve the original order of individual input identities.
The proof is independent of the lattice at a value or row input. -/
namespace Yulang.UnifiedInference.SccProjection

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)

variable {n : Nat} {Key α : Type} {g : Graph} {ss : List Nat}

def algorithm (g : Graph) (ss : List Nat) :=
  Sweep.Rust.project g ss (Kosaraju.partition g)

theorem algorithm_ok (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size) :
    Local.check (algorithm g ss) = true :=
  Sweep.Rust.correct valid seeds (Kosaraju.schedule valid)

theorem seeds_exact (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size)
    (i : Fin g.size) :
    (algorithm g ss).table[(algorithm g ss).root i]? =
      some (ss.filter (reachable g i).contains) := by
  obtain ⟨_, ok⟩ := search_total g i
  rw [Trace.table_exact (Local.accepts (algorithm_ok valid seeds)) i]
  change ((search g i).bind fun seen => some (ss.filter seen.contains)) = _
  simp [reachable, ok]

/-- Account for the first DFS's fuel, the second DFS's emitted vertices
and inspected edges, the merge pass and the two normalization scans.
This is not a bound for all consumers reading the resulting graph. -/
def graphScans (g : Graph) (ss : List Nat) :=
  let parts := Kosaraju.partition g
  let all := parts.flatMap Sweep.Group.members
  Kosaraju.budget (Kosaraju.reverse g) +
    all.length + (all.flatMap (next g)).length +
    Sweep.work g ss parts + Sweep.normalizationScans (Sweep.reduce g ss parts).after

theorem graph_bound (valid : Bounded g) (ss : List Nat) :
    graphScans g ss ≤ 14 * g.size + ss.length + 6 * Local.arcCount g := by
  have order := Kosaraju.schedule valid
  have := Sweep.total_bound valid order ss
  have := Kosaraju.reverse_budget g
  simp only [graphScans, (Sweep.perm valid order).length_eq, List.length_range,
    Sweep.scan_once valid order]
  omega

namespace Input

variable (d : Input α)

def fast : Ports α :=
  ⟨algorithm d.values d.valueSeeds, algorithm d.rows d.rowSeeds, d.valueAt, d.rowAt⟩

theorem fast_valid : d.fast.Valid ↔ d.Valid :=
  ⟨fun ok => ⟨Trace.input_bounds ok.1, Trace.input_bounds ok.2⟩,
    fun ok => Local.ports (algorithm_ok ok.1.1 ok.1.2) (algorithm_ok ok.2.1 ok.2.2)⟩

theorem fast_eq (valid : d.Valid) (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    d.fast.shared v r = d.reference v r :=
  (Ports.shared_eq (d.fast_valid.mpr valid) v r).trans (d.reference_eq v r)

/-- External tables supply only results. Original edges, seeds and
queries are taken from the problem, not from a second copy. -/
def replay (vRoots rRoots : Array Nat) (vRows rRows : Graph) : Ports α :=
  ⟨⟨d.values, d.valueSeeds, vRoots, vRows⟩,
    ⟨d.rows, d.rowSeeds, rRoots, rRows⟩, d.valueAt, d.rowAt⟩

variable {vRoots rRoots : Array Nat} {vRows rRows : Graph}

theorem replay_eq
    (hv : Kernel.check ⟨d.values, d.valueSeeds, vRoots, vRows⟩)
    (hr : Kernel.check ⟨d.rows, d.rowSeeds, rRoots, rRows⟩)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    let p := d.replay vRoots rRoots vRows rRows
    p.shared v r = d.fast.shared v r ∧ p.shared v r = d.reference v r := by
  have accepted : (d.replay vRoots rRoots vRows rRows).Valid :=
    ⟨Kernel.accepts hv, Kernel.accepts hr⟩
  have base := (Ports.shared_eq accepted v r).trans (d.reference_eq v r)
  have valid : d.Valid := ⟨Trace.input_bounds accepted.1, Trace.input_bounds accepted.2⟩
  exact ⟨base.trans (d.fast_eq valid v r).symm, base⟩

end Input

end Yulang.UnifiedInference.SccProjection
