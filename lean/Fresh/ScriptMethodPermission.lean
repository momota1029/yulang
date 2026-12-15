import Fresh.ScriptMethodBody

/-! §5.5, §6.1. The role checker traverses the type annotation with a
    stack. Only bracket rows refer to the named permission entries.
    The positions are computed from the tree, including nested arrows. -/
namespace Fresh.Effect.ScriptRows.MethodPermission

inductive Kind where
  | expr
  | tail
  | row (fixed slots : List Nat)
  | other

inductive Tree where
  | node (kind : Kind) (children : List Tree)

def Tree.kind : Tree → Kind
  | .node k _ => k

def Kind.isTail : Kind → Bool
  | .tail => true
  | _ => false

def Kind.isRow : Kind → Bool
  | .row .. => true
  | _ => false

def arrow (k : Kind) (cs : List Tree) : Bool :=
  match k, cs.getLast? with
  | .expr, some last => last.kind.isTail
  | _, _ => false

/-- A leading row belongs to the expression. The trailing row inside
    the arrow tail belongs to the domain. The result keeps its polarity. -/
def domain (k : Kind) (cs : List Tree) (child : Tree) : Bool :=
  if k.isTail then child.kind.isRow
  else arrow k cs && !(child.kind.isTail || child.kind.isRow)

def here (neg : Bool) : Kind → List Site
  | .row fixed slots => [⟨neg,fixed,slots⟩]
  | _ => []

/-- Declarative order is the source order. -/
def sites (neg : Bool) : Tree → List Site
  | .node k cs => here neg k ++ cs.flatMap fun c =>
      sites (if domain k cs c then !neg else neg) c

def count : Tree → Nat
  | .node _ cs => 1 + (cs.map count).sum

abbrev Stack := List (Tree × Bool)

def push (neg : Bool) (k : Kind) (cs : List Tree) : Stack :=
  (cs.map fun c => (c, neg ^^ domain k cs c)).reverse

def budget (todo : Stack) := (todo.map fun t => count t.1).sum

def flatten (todo : Stack) := todo.flatMap fun t => sites t.2 t.1

def rejects (neg : Bool) : Kind → Bool
  | .row _ slots => neg && !slots.isEmpty
  | _ => false

/-- Inspect each popped node exactly once, stopping at the first error.
    An exhausted budget is a separate outcome. -/
def scan : Nat → Stack → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | fuel+1, (.node k cs, neg) :: rest =>
    if rejects neg k then some false else scan fuel (push neg k cs ++ rest)

private theorem step_cost (k : Kind) (cs : List Tree) (neg : Bool) (rest : Stack) :
    budget ((.node k cs, neg) :: rest) = budget (push neg k cs ++ rest) + 1 := by
  simp [budget,push,count,List.map_reverse,Function.comp_def,Nat.add_assoc,
    Nat.add_left_comm,Nat.add_comm]

private theorem here_ok (k : Kind) (neg : Bool) :
    check (here neg k) = !rejects neg k := by
  cases k <;> simp [here,check,rejects]
  rename_i _ slots
  cases slots <;> rfl

private theorem children_ok (k : Kind) (cs : List Tree) (neg : Bool) :
    check (flatten (push neg k cs)) =
      check (cs.flatMap fun c => sites (if domain k cs c then !neg else neg) c) := by
  have flip (b : Bool) : (neg ^^ b) = (if b then !neg else neg) := by cases b <;> simp
  simp [check,flatten,push,List.all_flatMap,flip,Function.comp_def]

private theorem pop (k : Kind) (cs : List Tree) (neg : Bool) (rest : Stack) :
    check (flatten ((.node k cs,neg) :: rest)) =
      (!rejects neg k && check (flatten (push neg k cs ++ rest))) := by
  have cat (a b : List Site) : check (a ++ b) = (check a && check b) := by
    simp [check]
  rw [show flatten ((Tree.node k cs,neg) :: rest) =
      sites neg (.node k cs) ++ flatten rest by rfl,
    show flatten (push neg k cs ++ rest) = flatten (push neg k cs) ++ flatten rest by
      simp only [flatten,List.flatMap_append],
    sites,cat,cat,cat,here_ok,children_ok,Bool.and_assoc]

theorem total (fuel : Nat) (todo : Stack) (enough : budget todo ≤ fuel) :
    scan fuel todo = some (check (flatten todo)) := by
  induction fuel generalizing todo with
  | zero =>
    cases todo with
    | nil => rfl
    | cons head rest =>
      obtain ⟨⟨k,cs⟩,neg⟩ := head
      rw [step_cost] at enough
      omega
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons head rest =>
      obtain ⟨⟨k,cs⟩,neg⟩ := head
      rw [step_cost] at enough
      rw [scan,pop,ih _ (Nat.le_of_succ_le_succ enough)]
      cases rejects neg k <;> rfl

def accepts (t : Tree) := scan (count t) [(t,false)]

def Independent (t : Tree) :=
  ∀ s ∈ sites false t, s.negative = true →
    ∀ a b k, (read s a).allows k = (read s b).allows k

theorem verdict (t : Tree) : accepts t = some (check (sites false t)) := by
  rw [accepts,total _ _ (by simp [budget])]
  simp [flatten]

theorem exact_tree (t : Tree) : accepts t = some true ↔ Independent t := by
  rw [verdict,Option.some.injEq,exact_check]
  rfl

theorem rejected (t : Tree) : accepts t = some false ↔ ¬ Independent t := by
  rw [← exact_tree,verdict]
  cases check (sites false t) <;> simp

end Fresh.Effect.ScriptRows.MethodPermission
