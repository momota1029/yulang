import Fresh.EffectLinkPrune
import Fresh.IntervalPairSolver

/-! Decide joint feasibility of specialized uses without committing
    to any one choice of the captured types. -/
namespace Fresh.Interval

def Center.feasible (d : Center.Declarations) (cs : Center.System) :=
  Rigid.Pair.accepts (Center.fixed d) (Center.compile d cs)

theorem Center.feasible_eq (d cs) : feasible d cs = (solve d cs).isSome := by
  rw [feasible,Rigid.Pair.equivalent,solve_reference,Option.isSome_map]

def Scc.Exports.feasible (x : Scc.Exports) (qs : Scc.Requests) :=
  Center.feasible x.variance (x.query qs).clauses

theorem Scc.Exports.feasible_eq (x : Scc.Exports) (qs) :
    x.feasible qs = (x.solve qs).isSome := by
  rw [feasible,Center.feasible_eq,solve,Option.isSome_map]

theorem Scc.Exports.feasible_exact (x : Scc.Exports) (qs) :
    x.feasible qs = true ↔ ∃ ρ, (x.query qs).Sat x.variance ρ := by
  rw [feasible_eq,Option.isSome_iff_exists,solve_exact]

end Fresh.Interval

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval

theorem available_feasible (x : Scc.Output) (r : Route) :
    x.exports.feasible (requests r) = available x r :=
  x.exports.feasible_eq _

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
