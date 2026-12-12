import Fresh.Components

namespace Fresh.Components
open Horn

variable {α : Type} [DecidableEq α]

/-- A dependency graph may contain extra edges, e.g. method references
    whose return slot has no lower bound yet. -/
def Covers (home : α → Nat) (g : Graph) (rs : List (Clause α)) :=
  ∀ r ∈ rs, ∀ a ∈ r.needs, Path g (home r.head) (home a)

def part (home : α → Nat) (p : Nat → Bool) (rs : List (Clause α)) :=
  rs.filter fun r => p (home r.head)

def before (g : Graph) (i j : Nat) : Bool := decide (i ∉ reachable g j)
def fromNode (g : Graph) (i j : Nat) : Bool := decide (j ∈ reachable g i)

/-- First solve declarations that cannot reach the pivot. Among the rest,
    the pivot can reach precisely its own SCC. The callers come last. -/
private def visit (home : α → Nat) (g : Graph) (fuel : Nat)
    (rs : List (Clause α)) (xs : List α) : List α :=
  match fuel, rs with
  | 0, _ | _, [] => xs
  | n+1, r :: _ =>
    let i := home r.head
    let pre := part home (before g i) rs
    let rest := part home (fun j => !(before g i j)) rs
    let block := part home (fromNode g i) rest
    let post := part home (fun j => !(fromNode g i j)) rest
    let ys := visit home g n pre xs
    visit home g n post (close block ys)

def splitSolve (home : α → Nat) (g : Graph) (rs : List (Clause α)) :=
  visit home g rs.length rs []

omit [DecidableEq α] in
theorem block_exact (home : α → Nat) (g : Graph) (rs : List (Clause α)) (i r) :
    r ∈ part home (fromNode g i) (part home (fun j => !(before g i j)) rs) ↔
    r ∈ rs ∧ same g i (home r.head) = true := by
  simp only [part, List.mem_filter, before, fromNode, same, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,Decidable.byContradiction b⟩, fun ⟨a,b,c⟩ => ⟨⟨a,fun h => h c⟩,b⟩⟩

private def Correct (rs : List (Clause α)) (xs ys : List α) :=
  ∀ a, a ∈ ys ↔ a ∈ close rs xs

private theorem combine {home : α → Nat} {g : Graph} {rs : List (Clause α)}
    {xs ys zs : List α} (covers : Covers home g rs) (p : Nat → Bool)
    (down : ∀ i j, Path g i j → p i = true → p j = true)
    (first : Correct (part home p rs) xs ys)
    (second : Correct (part home (fun j => !(p j)) rs) ys zs) :
    Correct rs xs zs := by
  have sub : ys ⊆ close rs xs := by
    intro a m
    exact least (P := (· ∈ close rs xs)) (rs := part home p rs)
      (fun r hr => closed rs xs r (List.mem_filter.mp hr).1)
      (fun _ h => keep _ _ h) a ((first a).mp m)
  have keepY : ys ⊆ zs := fun a h => (second a).mpr (keep _ _ h)
  intro a
  constructor
  · intro h
    exact least (P := (· ∈ close rs xs)) (rs := part home (fun j => !(p j)) rs)
      (fun r hr => closed rs xs r (List.mem_filter.mp hr).1)
      (fun _ h => sub h) a ((second a).mp h)
  · apply least (P := (· ∈ zs)) _ (fun b h => keepY ((first b).mpr (keep _ _ h))) a
    intro r hr pre
    cases e : p (home r.head) with
    | false =>
      apply (second _).mpr
      exact closed _ _ r (List.mem_filter.mpr ⟨hr, by simp [e]⟩)
        (fun b hb => (second b).mp (pre b hb))
    | true =>
      apply keepY
      apply (first _).mpr
      apply closed _ _ r (List.mem_filter.mpr ⟨hr, e⟩)
      intro b hb
      apply (first b).mp
      rcases origin ((second b).mp (pre b hb)) with base | ⟨q,m,rfl⟩
      · exact base
      · have eq := down _ _ (covers r hr _ hb) e
        have no := (List.mem_filter.mp m).2
        simp [eq] at no

omit [DecidableEq α] in
private theorem covers_part {home : α → Nat} {g : Graph} {rs : List (Clause α)}
    (h : Covers home g rs) (p) : Covers home g (part home p rs) :=
  fun r m => h r (List.mem_filter.mp m).1

private theorem visit_ok (home : α → Nat) (g : Graph) (fuel : Nat) (rs : List (Clause α))
    (xs : List α) (len : rs.length ≤ fuel) (h : Covers home g rs) :
    Correct rs xs (visit home g fuel rs xs) := by
  induction fuel generalizing rs xs with
  | zero =>
    have e : rs = [] := by simpa using len
    subst rs; intro a; rw [visit, close]; simp
  | succ n ih =>
    cases rs with
    | nil => intro a; simp [visit, close]
    | cons r tail =>
      let i := home r.head
      let rest := part home (fun j => !(before g i j)) (r :: tail)
      have self := (reach_exact g i i).mpr .refl
      have small : (part home (before g i) (r :: tail)).length ≤ n := by
        have ht := List.length_filter_le (fun t : Clause α => before g i (home t.head)) tail
        have no : before g i (home r.head) = false := by simp [before, ← show i = home r.head from rfl, self]
        simp only [part, List.filter_cons, no, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans ht (by simpa using len)
      have small' : (part home (fun j => !(fromNode g i j)) rest).length ≤ n := by
        have inRest : r ∈ rest := List.mem_filter.mpr ⟨by simp, by
          change (!before g i i) = true; simp [before, self]⟩
        have lt : (part home (fun j => !(fromNode g i j)) rest).length < rest.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨r, inRest, by change ¬(!fromNode g i i) = true; simp [fromNode,self]⟩
        have le : rest.length ≤ (r :: tail).length := List.length_filter_le _ _
        omega
      rw [visit]
      refine combine h (before g i) ?_ (ih _ _ small (covers_part h _)) ?_
      · simp only [before, decide_eq_true_eq, reach_exact]
        exact fun _ _ a hn b => hn (a.trans b)
      refine combine (covers_part h _) (fromNode g i) ?_
        (fun _ => Iff.rfl) (ih _ _ small' (covers_part (covers_part h _) _))
      simp only [fromNode, decide_eq_true_eq, reach_exact]
      exact fun _ _ a b => b.trans a

theorem split_exact {home : α → Nat} {g : Graph} {rs : List (Clause α)}
    (h : Covers home g rs) (a) :
    a ∈ splitSolve home g rs ↔ a ∈ close rs [] :=
  visit_ok home g rs.length rs [] (Nat.le_refl _) h a

end Fresh.Components
