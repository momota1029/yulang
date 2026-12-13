import Fresh.IntervalComponentOrder
import Fresh.UnionReach

/-! Schedule on the full reference graph before dropping inline helpers.
    Keep the scheduling graph distinct from the resolved invocation graph.
    Edges run from each declaration to the declarations that it needs. -/
namespace Fresh.ScriptDependencies
open Components Interval.Scc
open Interval.UnionFlow (walk reach path linear)

variable {p : Program} {cs : Cache} {i j : Nat}

/-- The newest component is at the head of the cache, but is emitted last. -/
def emit (keep : Nat → Bool) : Cache → List Nat
  | [] => []
  | f :: rest => emit keep rest ++ f.ids.filter keep

theorem member (keep : Nat → Bool) (cs : Cache) (i : Nat) :
    i ∈ emit keep cs ↔ (fetch cs i).isSome = true ∧ keep i = true := by
  induction cs with
  | nil => simp [emit,fetch]
  | cons f rest ih =>
    by_cases hit : i ∈ f.ids
    · simp only [emit,List.mem_append,ih,List.mem_filter,hit,fetch,↓reduceIte,
        Option.isSome_some,true_and]
      exact ⟨fun h => h.elim And.right id,Or.inr⟩
    · simp [emit,fetch,ih,hit]

theorem step (built : p.Built cs) (hit : (fetch cs i).isSome = true)
    (edge : (i,j) ∈ p.graph) : (fetch cs j).isSome = true := by
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp edge
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  induction built with
  | nil => contradiction
  | @push old root _ _ _ ready ih =>
    by_cases dst : c.target ∈ p.members root
    · simp [fetch,Program.frame,dst]
    · simp only [fetch,Program.frame,dst,↓reduceIte]
      by_cases src : c.caller ∈ p.members root
      · exact ready c mem src dst
      · exact ih (by simpa [fetch,Program.frame,src] using hit)

theorem closed (built : p.Built cs) (hit : (fetch cs i).isSome = true)
    (dep : Path p.graph i j) : (fetch cs j).isSome = true := by
  induction dep with
  | refl => exact hit
  | next _ edge ih => exact step built ih edge

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨fun h => by
      have ne := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      rw [show (x == x) = true from beq_iff_eq.mpr rfl] at ne
      contradiction,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem unique (keep : Nat → Bool) (built : p.Built cs) : (emit keep cs).Nodup := by
  induction built with
  | nil => simp [emit]
  | @push old root built _ miss _ ih =>
    rw [emit,List.nodup_append]
    refine ⟨ih,((distinct p.names).filter _).filter _,?_⟩
    intro x h y m eq
    subst y
    have back := ((p.members_exact root x).mp (List.mem_filter.mp m).1).2.2
    have hit := closed built ((member ..).mp h).1 back
    rw [miss] at hit
    contradiction

private theorem split {xs ys pre post : List Nat}
    (cut : xs ++ ys = pre ++ i :: post) :
    (∃ tail, xs = pre ++ i :: tail) ∨ (i ∈ ys ∧ xs ⊆ pre) := by
  rcases List.append_eq_append_iff.mp cut with ⟨zs,a,b⟩ | ⟨zs,a,b⟩
  · right
    rw [a,b]
    exact ⟨by simp,fun _ m => List.mem_append_left _ m⟩
  · cases zs with
    | nil =>
      rw [List.append_nil] at a
      rw [List.nil_append] at b
      exact .inr ⟨by rw [← b]; simp,by rw [a]; exact List.Subset.refl _⟩
    | cons x rest =>
      have eq : i = x := (List.cons.inj b).1
      subst x
      exact .inl ⟨rest,a⟩

/-- At every occurrence of a selected caller, all selected dependencies
    outside its own SCC have already been emitted. Internal vertices of
    the dependency path need not be selected. -/
theorem before {keep : Nat → Bool} (built : p.Built cs)
    (dep : Path p.graph i j) (external : ¬ Path p.graph j i)
    (selected : keep j = true) {pre post : List Nat}
    (cut : emit keep cs = pre ++ i :: post) : j ∈ pre := by
  induction built generalizing pre post with
  | nil => simp [emit] at cut
  | @push old root prev dec miss ready ih =>
    rw [emit] at cut
    rcases split cut with ⟨tail,left⟩ | ⟨mem,sub⟩
    · exact ih left
    · have src : i ∈ p.members root := (List.mem_filter.mp mem).1
      have out : j ∉ p.members root := fun dst =>
        external (((p.members_exact root j).mp dst).2.2.trans
          ((p.members_exact root i).mp src).2.1)
      have hit := closed (Program.Built.push prev dec miss ready)
        (i := i) (by simp [fetch,Program.frame,src]) dep
      exact sub ((member ..).mpr ⟨by simpa [fetch,Program.frame,out] using hit,selected⟩)

def schedule (p : Program) (keep : Nat → Bool) := emit keep p.schedule

theorem exact (ok : p.Closed) (keep : Nat → Bool) (i : Nat) :
    i ∈ schedule p keep ↔ i ∈ p.names ∧ keep i = true := by
  rw [schedule,member]
  obtain ⟨built,all⟩ := p.scheduled ok
  refine and_congr_left' ⟨?_,all i⟩
  clear all
  generalize p.schedule = cs at *
  induction built with
  | nil => intro h; contradiction
  | @push old root _ _ _ _ ih =>
    by_cases m : i ∈ p.members root
    · exact fun _ => ((p.members_exact root i).mp m).1
    · simpa [fetch,Program.frame,m] using ih

def roots (p : Program) (keep : Nat → Bool) := p.names.filter keep

/-- The worklist visits exactly the references reachable from some
    declaration in the projected schedule, including dropped helpers. -/
theorem visited (ok : p.Closed) (keep : Nat → Bool) (k : Nat) :
    k ∈ reach p.graph (roots p keep) ↔ ∃ r ∈ schedule p keep, Path p.graph r k := by
  rw [path]
  simp only [roots,List.mem_filter,exact ok]

/-- The discovery bound counts queue removals, excluding adjacency lookup,
    name resolution, SCC construction and checking individual bodies. -/
theorem compile (ok : p.Closed) (keep : Nat → Bool) :
    (walk p.graph [] (roots p keep)).pops ≤ (roots p keep).length + p.graph.length ∧
    (∀ k, k ∈ reach p.graph (roots p keep) ↔ ∃ r ∈ schedule p keep, Path p.graph r k) ∧
    (schedule p keep).Nodup ∧
    (∀ k, k ∈ schedule p keep ↔ k ∈ p.names ∧ keep k = true) ∧
    ∀ pre a post, schedule p keep = pre ++ a :: post →
      ∀ b, Path p.graph a b → ¬ Path p.graph b a → keep b = true → b ∈ pre :=
  ⟨linear ..,visited ok keep,unique keep (p.scheduled ok).1,exact ok keep,
   fun _ _ _ cut _ dep ext kept => before (p.scheduled ok).1 dep ext kept cut⟩

end Fresh.ScriptDependencies
