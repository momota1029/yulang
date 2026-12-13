import Fresh.UnionTail

/-! Finiteness of specialization by saved continuation, before assigning
    context-specific ids. The relation uses just the original call edges
    and the work to be performed on return. It ignores all assigned stacks,
    handler choices, and runtime tests. -/
namespace Fresh.Interval.UnionFlow.Tail.Package
open Components (Path)
variable {n : Nat} (p : Package n)

inductive Route (p : Package n) (r : Nat) : Nat → List Nat → Prop where
  | start : Route p r r []
  | call {i j ks post} : Route p r i ks → i ∈ p.names →
      (j,post) ∈ (p.decl i).part.links → Route p r j (post ++ ks)

def FiniteContexts (r : Nat) :=
  ∃ table : List (Nat × List Nat), ∀ i ks, p.Route r i ks → (i,ks) ∈ table

def Stationary (r : Nat) := ∀ i ∈ p.names, Path p.graph r i →
  ∀ e ∈ (p.decl i).part.links, Path p.graph e.1 i → e.2 = []

def stationary (r : Nat) :=
  let seen := (p.scan r).seen
  p.names.all fun i => !decide (i ∈ seen) || (p.decl i).part.links.all fun e =>
    e.2.isEmpty || !decide (i ∈ (p.scan e.1).seen)

theorem stationary_iff (r) : p.stationary r = true ↔ p.Stationary r := by
  simp [stationary,Stationary,visited]
  constructor
  · intro h i m reach j post k back
    exact ((h i m).resolve_left (fun nr => nr reach) j post k).resolve_right (fun nr => nr back)
  · intro h i m
    by_cases yes : i ∈ (p.scan r).seen
    · refine .inr (fun j post k => ?_)
      by_cases back : i ∈ (p.scan j).seen
      · exact .inl (h i m ((p.visited ..).mp yes) j post k ((p.visited ..).mp back))
      · exact .inr (fun path => back ((p.visited ..).mpr path))
    · exact .inl (fun path => yes ((p.visited ..).mpr path))

private theorem edge {i j post} (m : i ∈ p.names) (h : (j,post) ∈ (p.decl i).part.links) :
    (i,j) ∈ p.graph := (p.graph_iff ..).mpr ⟨m,List.mem_map.mpr ⟨_,h,rfl⟩⟩

theorem route_path {r i ks} (h : p.Route r i ks) : Path p.graph r i := by
  induction h with
  | start => exact .refl
  | call _ m e ih => exact .next ih (p.edge m e)

private theorem follow {r i j ks} (initial : p.Route r i ks) (path : Path p.graph i j) :
    ∃ out, p.Route r j out ∧ ks.length ≤ out.length := by
  induction path with
  | refl => exact ⟨ks,initial,Nat.le_refl _⟩
  | next _ e ih =>
    obtain ⟨s,h,len⟩ := ih
    obtain ⟨m,a⟩ := (p.graph_iff ..).mp e
    obtain ⟨⟨v,k⟩,hit,rfl⟩ := List.mem_map.mp a
    exact ⟨_,.call h m hit,by rw [List.length_append]; omega⟩

private theorem bounded_stationary {r cap} (bound : ∀ i ks, p.Route r i ks → ks.length ≤ cap) :
    p.Stationary r := by
  rintro i m path ⟨j,post⟩ hit back
  by_cases empty : post = []
  · exact empty
  have pos := List.length_pos_iff.mpr empty
  have arbitrarily (k : Nat) : ∃ ks, p.Route r i ks ∧ k ≤ ks.length := by
    induction k with
    | zero => exact p.follow .start path
    | succ k ih =>
      obtain ⟨ks,here,len⟩ := ih
      obtain ⟨out,there,grow⟩ := p.follow (.call here m hit) back
      rw [List.length_append] at grow
      exact ⟨out,there,by omega⟩
  obtain ⟨ks,here,large⟩ := arbitrarily (cap+1)
  have := bound _ _ here
  omega

def weight (i : Nat) := ((p.decl i).part.links.map fun e => e.2.length).sum

def remainingFrames (r : Nat) (ns : List Nat) :=
  (ns.map fun i => if i ∈ (p.scan r).seen then p.weight i else 0).sum

private theorem step_le {i j} (e : (i,j) ∈ p.graph) (ns) :
    p.remainingFrames j ns ≤ p.remainingFrames i ns := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    simp only [remainingFrames,List.map_cons,List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    by_cases h : k ∈ (p.scan j).seen
    · have mem : k ∈ (p.scan i).seen :=
        (p.visited ..).mpr ((Path.next .refl e).trans ((p.visited ..).mp h))
      rw [ite_eq_left h,ite_eq_left mem]; exact Nat.le_refl _
    · rw [ite_eq_right h]; exact Nat.zero_le _

private theorem spend {i j} (e : (i,j) ∈ p.graph) (no : ¬ Path p.graph j i)
    {ns} (m : i ∈ ns) :
    p.weight i + p.remainingFrames j ns ≤ p.remainingFrames i ns := by
  have absent := mt (p.visited j i).mp no
  have self := (p.visited i i).mpr Path.refl
  induction ns with
  | nil => contradiction
  | cons k ks ih =>
    have hl := p.step_le e [k]
    have hr := p.step_le e ks
    simp only [remainingFrames,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero] at hl hr ih ⊢
    rcases List.mem_cons.mp m with h | h
    · subst k; rw [ite_eq_right absent,ite_eq_left self]; omega
    · specialize ih h; omega

private theorem weight_le {α} (w : α → Nat) {x xs} (mem : x ∈ xs) :
    w x ≤ (List.map w xs).sum := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

def capacity (r) := p.remainingFrames r p.names.eraseDups

theorem stack_bound {r i ks} (ok : p.Stationary r) (h : p.Route r i ks) :
    ks.length + p.capacity i ≤ p.capacity r := by
  induction h with
  | start => simp
  | @call i j ks post path m hit ih =>
    have e := p.edge m hit
    rw [List.length_append]
    by_cases emp : post = []
    · have le : p.capacity j ≤ p.capacity i := p.step_le e _
      subst post; simp only [List.length_nil]; omega
    · have no : ¬Path p.graph j i :=
        fun back => emp (ok _ m (p.route_path path) _ hit back)
      have taken : p.weight i + p.capacity j ≤ p.capacity i :=
        p.spend e no (List.mem_eraseDups.mpr m)
      have cost : post.length ≤ p.weight i := weight_le (fun x => x.2.length) hit
      omega

def alphabet := p.names.eraseDups.flatMap fun i =>
  (p.decl i).part.links.flatMap Prod.snd

private theorem letters {r i ks} (h : p.Route r i ks) : ks ⊆ p.alphabet := by
  induction h with
  | start => exact List.nil_subset _
  | call _ m hit ih =>
    intro k mem
    rcases List.mem_append.mp mem with a|a
    · exact List.mem_flatMap.mpr ⟨_,List.mem_eraseDups.mpr m,List.mem_flatMap.mpr ⟨_,hit,a⟩⟩
    · exact ih a

-- A finite cover for the proof. The implementation only inserts pairs
-- actually reached. It never constructs the Cartesian product.
private def words (xs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap (fun x => (words xs k).map (x :: ·))

private theorem cover {xs s : List Nat} {k : Nat} (bound : s.length ≤ k) (subset : s ⊆ xs) :
    s ∈ words xs k := by
  induction k generalizing s with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    rw [empty]; exact .head _
  | succ k ih =>
    cases s with
    | nil => exact .head _
    | cons h t =>
      refine .tail _ (List.mem_flatMap.mpr ⟨h,subset (.head _),List.mem_map.mpr ⟨t,?_,rfl⟩⟩)
      exact ih (Nat.le_of_succ_le_succ bound) (fun _ a => subset (.tail _ a))

theorem finite_iff (r) : p.FiniteContexts r ↔ p.Stationary r := by
  constructor
  · rintro ⟨table,all⟩
    apply p.bounded_stationary (cap := (table.map fun e => e.2.length).sum)
    intro i ks hit
    exact weight_le (fun e => e.2.length) (all i ks hit)
  · intro ok
    let ws := words p.alphabet (p.capacity r)
    refine ⟨(p.scan r).seen.flatMap fun i => ws.map (i,·),?_⟩
    intro i ks h
    have mem := (p.visited _ _).mpr (p.route_path h)
    refine List.mem_flatMap.mpr ⟨i,mem,List.mem_map.mpr ⟨ks,?_,rfl⟩⟩
    exact cover (Nat.le_trans (Nat.le_add_right ..) (p.stack_bound ok h)) (p.letters h)

theorem termination (r) : p.stationary r = true ↔ p.FiniteContexts r :=
  (p.stationary_iff r).trans (p.finite_iff r).symm

theorem linked_stationary (ok : p.Linked) (r) : p.Stationary r := by
  rintro i m _ ⟨j,post⟩ hit back
  exact p.cycle_tail ok m hit back

theorem route_stack {r i ks} (ok : p.Linked) (h : p.Route r i ks) :
    (p.decl i).part.stack = ks ++ (p.decl r).part.stack := by
  induction h with
  | start => rfl
  | call _ m hit ih =>
    rw [ok _ m _ hit,ih,List.append_assoc]

/-- In a linked graph the existing method scan already enumerates exactly
    the reachable pairs. No extra context search is needed. -/
theorem scan_contexts {r} (ok : p.Linked) (empty : (p.decl r).part.stack = []) (i ks) :
    p.Route r i ks ↔ i ∈ (p.scan r).seen ∧ (p.decl i).part.stack = ks := by
  have stack {j s} (h : p.Route r j s) : (p.decl j).part.stack = s := by
    rw [p.route_stack ok h,empty,List.append_nil]
  constructor
  · exact fun h => ⟨(p.visited ..).mpr (p.route_path h),stack h⟩
  · rintro ⟨mem,rfl⟩
    obtain ⟨s,h,_⟩ := p.follow .start ((p.visited ..).mp mem)
    rw [stack h]
    exact h

end Fresh.Interval.UnionFlow.Tail.Package
