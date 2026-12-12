import Fresh.ScalarFast
import Fresh.IntervalPairQuery
import Fresh.IntervalPairPathCost

/-! Keep a closed graph in the captured environment. No substitution
    is materialized while probing or compiling the client. -/
namespace Fresh.Mono.Compact
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Fresh.Interval

def solve (x : Scc.Exports) (qs : Scc.Requests) : Option Named.Env :=
  let d := x.variance
  let cs := Center.compile d (x.query qs).clauses
  (Rigid.Pair.prepare (Center.fixed d) cs).map fun g i =>
    Center.decode d (Rigid.Pair.decode (Center.fixed d) g (LetPoly.outer i))

theorem solve_eq (x qs) : solve x qs = x.solve qs := by
  rw [solve,Scc.Exports.solve,Center.solve_reference,← Rigid.Pair.decode_eq]
  simp only [Option.map_map,Function.comp_def]

def probe (x : Scc.Output) (i : Nat) :=
  signatures.filter fun s => x.exports.feasible (requests [(i,s)])

theorem probe_eq (x i) : probe x i = profile x i :=
  List.filter_congr fun _ _ => available_feasible _ _

def profiles (x : Scc.Output) (t : Profiles) : List Nat → Profiles
  | [] => t
  | i::is => match t.read i with
    | some _ => profiles x t is
    | none => profiles x (t.write i (probe x i)) is

theorem profiles_eq (x t is) : profiles x t is = survey x t is := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih => rw [profiles,survey,probe_eq]; cases t.read i <;> apply ih

def search {fs : Functions} (x : Scc.Output) (accept : Route → Option Local.Choice) :
    Uses fs → Route → Option Local.Choice
  | .result _, rev => accept rev.reverse
  | .letVal _ _ b, rev | .apply _ _ _ b, rev | .call _ _ _ b, rev =>
      search x accept b rev
  | .invoke _ i _ b, rev =>
    if rev.isEmpty || x.exports.feasible (requests rev) then
      signatures.findSome? fun sig => search x accept b ((i,sig)::rev)
    else none

theorem search_eq (x accept) {fs} (b : Uses fs) (rev) :
    search x accept b rev = b.search x accept rev := by
  induction b generalizing rev with
  | result => rfl
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih rev
  | invoke i k t b ih =>
    simp only [search,Uses.search,keep,available_feasible,ih]
    <;> rfl

def accept (s : Store) (b : Uses []) (x : Scc.Output) (r : Route) : Option Local.Choice := do
  let out ← Local.run (Local.initial s) b r
  let w ← solve x.exports (requests r)
  return ⟨r,out,w⟩

theorem accept_eq (s b x) : accept s b x = Local.accept s b x := by
  funext r
  simp only [accept,Local.accept,solve_eq]

theorem fallback {g x} (ok : Scc.Online.infer g = some x) (s b) :
    search x (accept s b x) b [] = Local.choose g s b x := by
  rw [search_eq,accept_eq,Uses.search_eq ok _ (Local.accepts s b x),Local.choose_first s b ok]
  simp

end Fresh.Mono.Compact
