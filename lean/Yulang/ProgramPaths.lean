import Fresh.ModuleScope

/-!
# Qualified values of prebound modules (§2.2–4 and §2.6)

A reference and a named import both request their module. Only the
import introduces a local name. Resolve the lexical root before looking
for a prebound module. Its final lookup may fail or be ambiguous.

The inputs are complete paths to registered programs, lexical roots and
candidate lists with re-exports already identified by origin. File and
parser discovery, the choice of band, type names and the set of
declarations actually emitted by either backend are outside this model.
-/
namespace Yulang.ProgramPaths
open Fresh.ModuleScope (Access Origin Result Frame search visible)

variable {M V : Type}

structure Request (M : Type) where
  roots : List (Frame M)
  program : M

def request (q : Request M) : Option M :=
  match search q.roots with
  | .missing => some q.program
  | _ => none

theorem requested_iff (qs : List (Request M)) (m : M) :
    m ∈ qs.filterMap request ↔
      ∃ q ∈ qs, search q.roots = .missing ∧ q.program = m := by
  rw [List.mem_filterMap]
  apply exists_congr
  intro q
  cases e : search q.roots <;> simp [request, e]

structure Export (V : Type) where
  value : V
  access : Access

def candidates (o : Origin) (xs : List (Export V)) :=
  (xs.filter fun x => visible o x.access).map Export.value

def select (xs : List V) : Result V :=
  match xs with
  | [] => .missing
  | [x] => .found x
  | _ => .ambiguous

theorem select_iff (xs : List V) (v : V) :
    select xs = .found v ↔ xs = [v] := by
  cases xs with
  | nil => simp [select]
  | cons x xs => cases xs <;> simp [select]

def lookup (lexical : M → Result V) (exports : M → List V) (loaded : M → Prop)
    [DecidablePred loaded] (q : Request M) : Result V :=
  match search q.roots with
  | .found m => lexical m
  | .ambiguous => .ambiguous
  | .missing => if loaded q.program then select (exports q.program) else .missing

theorem shadow (lexical : M → Result V) (exports : M → List V) (loaded : M → Prop)
    [DecidablePred loaded] (q : Request M) (m : M) (root : search q.roots = .found m) :
    request q = none ∧ lookup lexical exports loaded q = lexical m := by
  simp [request, lookup, root]

theorem same_export [DecidableEq M] (lexical : M → Result V) (exports : M → List V)
    (qs : List (Request M)) (q : Request M) (here : q ∈ qs)
    (root : search q.roots = .missing) :
    lookup lexical exports (· ∈ qs.filterMap request) q = select (exports q.program) := by
  have mem := (requested_iff qs q.program).mpr ⟨q, here, root, rfl⟩
  simp [lookup, root, mem]

theorem exact_iff [DecidableEq M] (lexical : M → Result V)
    (o : Origin) (table : M → List (Export V)) (qs : List (Request M))
    (q : Request M) (here : q ∈ qs) (root : search q.roots = .missing) (v : V) :
    lookup lexical (fun m => candidates o (table m)) (· ∈ qs.filterMap request) q = .found v ↔
      candidates o (table q.program) = [v] := by
  rw [same_export _ _ qs q here root, select_iff]

theorem private_hidden (o : Origin) (outside : o ≠ .lexical) (x : V)
    (xs ys : List (Export V)) :
    candidates o (xs ++ ⟨x, .privateName⟩ :: ys) = candidates o (xs ++ ys) := by
  cases o <;> simp_all [candidates, visible]

theorem order [DecidableEq M] (lexical : M → Result V) (exports : M → List V)
    {xs ys : List (Request M)} (perm : xs.Perm ys) (q : Request M) :
    lookup lexical exports (· ∈ xs.filterMap request) q =
      lookup lexical exports (· ∈ ys.filterMap request) q := by
  have h := (perm.filterMap request).mem_iff (a := q.program)
  cases e : search q.roots <;> simp [lookup, e, h]

end Yulang.ProgramPaths
