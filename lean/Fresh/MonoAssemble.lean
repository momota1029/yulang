import Fresh.MonoOwner
import Fresh.MonoIndex

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-! Three traversals. Each declaration installs a draft. Each choice
    only touches its caller. The last traversal discards pending keys
    and produces code with direct call targets. -/
abbrev Table := Index Code

def install (ds : Definitions) (t : Index Draft) (i : Nat) := t.write i (sketch ds i)

def patch (t : Index Draft) (s : Pick) : Index Draft :=
  let i := s.1.site.caller
  match t.read i with
  | none => t
  | some a => t.write i (a.choose s)

def emit (t : Index Draft) (out : Table) (i : Nat) : Table :=
  match (t.read i).bind Draft.finish with
  | none => out
  | some b => out.write i b

def assemble (ds : Definitions) (plan : Scc.Plan) : Table :=
  let templates := ds.names.foldl (install ds) .empty
  let ready := plan.foldl patch templates
  ds.names.foldl (emit ready) .empty

theorem install_exact (ds : Definitions) (names : List Nat) (t : Index Draft) (i) :
    (names.foldl (install ds) t).read i =
      if i ∈ names then some (sketch ds i) else t.read i := by
  induction names generalizing t with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,install,Index.read_write]
    by_cases eq : i = j <;> simp [eq]

theorem patch_same {t : Index Draft} {i a} (hit : t.read i = some a)
    (ok : a.Owned i) (s) : (patch t s).read i = some (a.choose s) := by
  by_cases eq : i = s.1.site.caller
  · subst i
    simp [patch,hit]
  · rw [ok.other eq]
    cases e : t.read s.1.site.caller <;> simp [patch,e,eq,hit]

theorem patch_exact (plan : Scc.Plan) {t : Index Draft} {i a}
    (hit : t.read i = some a) (ok : a.Owned i) :
    ((plan.foldl patch t).read i).bind Draft.finish = a.resolve plan := by
  induction plan generalizing a t with
  | nil => rw [List.foldl_nil,hit,Option.bind_some,Draft.nil]
  | cons s plan ih =>
    rw [List.foldl_cons,ih (patch_same hit ok s) (ok.chosen s),Draft.cons]

theorem emit_exact (names : List Nat) (t : Index Draft) (out : Table) (i) :
    (names.foldl (emit t) out).read i =
      if i ∈ names then ((t.read i).bind Draft.finish).or (out.read i) else out.read i := by
  induction names generalizing out with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : i = j
    · subst j
      cases hit : (t.read i).bind Draft.finish <;> simp [emit,hit]
    · cases e : (t.read j).bind Draft.finish <;> simp [emit,e,eq]

theorem assembled (ds : Definitions) (plan) (i) :
    (assemble ds plan).read i = if i ∈ ds.names then (sketch ds i).resolve plan else none := by
  rw [assemble,emit_exact]
  split
  next mem =>
    have installed := install_exact ds ds.names .empty i
    rw [ite_eq_left mem] at installed
    rw [patch_exact plan installed (sketch_owned ..),Index.read_empty,Option.or_none]
  · rfl

end Fresh.Mono
