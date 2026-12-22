import Yulang.SccKosaraju
import Yulang.SccSweepWork

/-!
# The second DFS of the Rust component partitioner

The order argument is the vector of completed vertices, oldest first.
The index uses `none` for the machine sentinel. A fresh vertex receives
the current component number *before* it enters the stack. Scanning a
whole row from left to right determines exactly which neighbor is popped
next, even with parallel edges.

The instruction sequence drives the interpreter and the Rust printer.
The backend assumptions are addressable input, successful allocation and
faithful vector, iterator and machine-word primitives. The proof establishes
the operand bounds and shows that the loop fuel never truncates a search.
-/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju.RustCollect

open Sweep (Group)

/-- The stack top and most recent member are at the head. The last
three fields count actual pushes, successful pops and edge inspections.
The Rust printer erases this instrumentation. -/
structure State where
  index : Array (Option Nat)
  members : Array (List Nat) := #[]
  stack : List Nat := []
  component : List Nat := []
  pushes : Nat := 0
  pops : Nat := 0
  scans : Nat := 0

def initial (n : Nat) : State := { index := Array.replicate n none }

def mark (s : State) (v : Nat) : State :=
  {s with index := s.index.setIfInBounds v (some s.members.size)
          stack := v :: s.stack
          pushes := s.pushes + 1}

def enqueue (s : State) (v : Nat) :=
  if s.index[v]?.join = none then mark s v else s

inductive Visit where
  | append
  | neighbors

def Visit.eval (g : Graph) (w : Nat) (s : State) : Visit → State
  | .append => {s with component := w :: s.component}
  | .neighbors =>
    (next g w).foldl enqueue {s with scans := s.scans + (next g w).length}

def drain (g : Graph) (body : List Visit) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    match s.stack with
    | [] => s
    | w :: rest =>
      drain g body fuel (body.foldl (Visit.eval g w) {s with stack := rest, pops := s.pops + 1})

inductive Step where
  | start
  | flood (body : List Visit)
  | emit

def body : List Visit := [.append, .neighbors]

def program : List Step := [.start, .flood body, .emit]

def Step.eval (g : Graph) (v : Nat) (s : State) : Step → State
  | .start => mark s v
  | .flood ops => drain g ops g.size s
  | .emit => {s with members := s.members.push s.component.reverse, component := []}

def step (g : Graph) (s : State) (v : Nat) :=
  if s.index[v]?.join = none then program.foldl (Step.eval g v) s else s

def run (g : Graph) (order : List Nat) :=
  order.reverse.foldl (step g) (initial g.size)

def collect (g : Graph) := run g (finish (reverse g)).reverse

theorem run_eq (g : Graph) (order : List Nat) (h : order.reverse = finish (reverse g)) :
    run g order = collect g := by
  simp only [run,collect,List.reverse_reverse,h]

private def InGroup (groups : List Group) (i id : Nat) : Prop :=
  ∃ group, groups[id]? = some group ∧ i ∈ group.members

/-- Couple the dense index to the seen set and the *exact* pending
stack of the reference DFS. Completed groups are in publication order.
Only the new component has members split across two lists. -/
private structure Matches (g : Graph) (gs : List Group) (q : Queue)
    (acc : List Nat) (s : State) : Prop where
  size : s.index.size = g.size
  members : s.members.toList = gs.map Group.members
  stack : s.stack = q.stack
  component : s.component = acc
  seen : ∀ i, i ∈ q.seen ↔ s.index[i]?.join ≠ none
  label : ∀ i id, s.index[i]?.join = some id ↔
    InGroup gs i id ∨ id = gs.length ∧ i ∈ q.stack ++ acc
  once : (q.stack ++ acc).Nodup
  bounded : ∀ i ∈ q.stack ++ acc, i < g.size
  pushes : s.pushes = s.pops + q.stack.length
  pops : s.pops = (gs.flatMap Group.members).length + acc.length
  scans : s.scans = ((gs.flatMap Group.members ++ acc).flatMap (next g)).length

variable {g : Graph} {gs : List Group} {q : Queue} {acc : List Nat} {s : State}
  {v : Nat} {seen : Seen}

private theorem Matches.count (h : Matches g gs q acc s) : s.members.size = gs.length := by
  simpa using congrArg List.length h.members

private theorem Matches.fresh (h : Matches g gs q acc s) (hv : v < g.size)
    (new : v ∉ q.seen) :
    Matches g gs ⟨q.seen.insert v, v :: q.stack⟩ acc (mark s v) := by
  have miss : s.index[v]?.join = none := by
    apply Classical.byContradiction
    intro ne
    exact new ((h.seen _).mpr ne)
  have absent : v ∉ q.stack ++ acc := by
    intro mem
    have eq := (h.label v gs.length).mpr (.inr ⟨rfl,mem⟩)
    simp [miss] at eq
  have bound : v < s.index.size := by rwa [h.size]
  refine ⟨by simp [mark,h.size],h.members,by simp [mark,h.stack],h.component,
    ?_,?_,List.nodup_cons.mpr ⟨absent,h.once⟩,?_,?_,h.pops,h.scans⟩
  · intro i
    by_cases eq : i = v
    · subst i
      simp [mark,bound]
    · simp [mark,Ne.symm eq,h.seen]
  · intro i id
    by_cases eq : i = v
    · subst i
      have old : ¬ InGroup gs v id := fun mem =>
        Option.some_ne_none id (((h.label v id).mpr (.inl mem)).symm.trans miss)
      simp [mark,bound,h.count,old,eq_comm]
    · simp [mark,eq,Ne.symm eq,h.label]
  · intro i mem
    rcases List.mem_cons.mp mem with rfl | prior
    · exact hv
    · exact h.bounded _ prior
  · simp [mark,h.pushes,Nat.add_assoc]

private theorem Matches.row (h : Matches g gs q acc s) (xs : List Nat)
    (bounded : ∀ i ∈ xs, i < g.size) :
    Matches g gs (xs.foldl Kosaraju.push q) acc (xs.foldl enqueue s) := by
  induction xs generalizing q s with
  | nil => exact h
  | cons i xs ih =>
    apply ih _ (fun j m => bounded j (.tail _ m))
    by_cases hit : i ∈ q.seen
    · simpa only [Kosaraju.push,ite_eq_left hit,enqueue,ite_eq_right ((h.seen _).mp hit)] using h
    · have absent := Classical.byContradiction (mt (h.seen i).mpr hit)
      simpa only [Kosaraju.push,ite_eq_right hit,enqueue,ite_eq_left absent] using
        h.fresh (bounded i (.head _)) hit

private theorem Matches.pop {rest : List Nat}
    (h : Matches g gs ⟨seen, v :: rest⟩ acc s) (ok : Bounded g) :
    Matches g gs ((next g v).foldl Kosaraju.push ⟨seen,rest⟩) (v :: acc)
      (body.foldl (Visit.eval g v) {s with stack := rest, pops := s.pops + 1}) := by
  have same : (rest ++ v :: acc).Perm ((v :: rest) ++ acc) := List.perm_middle
  simp only [body,List.foldl_cons,List.foldl_nil,Visit.eval]
  apply Matches.row _ _ (fun _ edge => ok edge)
  refine ⟨h.size,h.members,rfl,congrArg (v :: ·) h.component,h.seen,?_,
    same.nodup_iff.mpr h.once,fun _ mem => h.bounded _ (same.mem_iff.mp mem),?_,?_,?_⟩
  · intro i id
    exact (h.label i id).trans (or_congr Iff.rfl (and_congr Iff.rfl same.mem_iff.symm))
  · simpa [Nat.add_comm 1,Nat.add_assoc] using h.pushes
  · simp [h.pops,Nat.add_assoc]
  · simp only [h.scans,List.flatMap_append,List.length_append,List.flatMap_cons]
    omega

/-- When fuel is exhausted, distinct bounded vertices in the component
already occupy all available positions, so no pop can have been lost. -/
private theorem Matches.drain (ok : Bounded g) (fuel : Nat) (h : Matches g gs q acc s)
    (enough : g.size ≤ fuel + acc.length) :
    let result := Kosaraju.collect g fuel q acc
    Matches g gs ⟨result.1,[]⟩ result.2 (RustCollect.drain g body fuel s) := by
  induction fuel generalizing q acc s with
  | zero =>
    have subset : q.stack ++ acc ⊆ List.range g.size :=
      fun {_} mem => List.mem_range.mpr (h.bounded _ mem)
    have len := h.once.length_le_of_subset subset
    rw [List.length_append,List.length_range] at len
    have empty : q.stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa only [Kosaraju.collect,RustCollect.drain,← empty] using h
  | succ fuel ih =>
    obtain ⟨seen,stack⟩ := q
    rw [RustCollect.drain,h.stack]
    cases stack with
    | nil => exact h
    | cons i xs =>
      exact ih (h.pop ok) (by rw [List.length_cons]; omega)

private theorem inGroup_append (gs : List Group) (a : Group) (i id : Nat) :
    InGroup (gs ++ [a]) i id ↔ InGroup gs i id ∨ id = gs.length ∧ i ∈ a.members := by
  by_cases lt : id < gs.length
  · simp [InGroup,List.getElem?_append_left lt,Nat.ne_of_lt lt]
  · have ge := Nat.le_of_not_lt lt
    rw [InGroup,InGroup,List.getElem?_append_right ge]
    simp [List.getElem?_eq_none ge,List.getElem?_singleton,Nat.sub_eq_zero_iff_le]
    simp [show id ≤ gs.length ↔ id = gs.length by omega,and_assoc]

private theorem Matches.emit (h : Matches g gs ⟨seen,[]⟩ acc s) (i : Nat) :
    Matches g (gs ++ [⟨i,acc.reverse⟩]) ⟨seen,[]⟩ [] (Step.eval g i s .emit) := by
  refine ⟨h.size,?_,h.stack,rfl,h.seen,?_,by simp,by simp,h.pushes,?_,?_⟩
  · simp [Step.eval,h.component,h.members]
  · intro j id
    simp [Step.eval,h.label,inGroup_append]
  · simp [Step.eval,h.pops]
  · simp only [Step.eval,h.scans,List.flatMap_append,List.flatMap_singleton,List.append_nil,
      List.length_append]
    rw [(List.Perm.flatMap_right (next g) acc.reverse_perm).length_eq]

private abbrev Ready (g : Graph) (gs : List Group) (seen : Seen) (s : State) :=
  Matches g gs ⟨seen,[]⟩ [] s

private theorem begin_ok (g : Graph) : Ready g [] ∅ (initial g.size) := by
  constructor <;> simp [initial,InGroup,Array.getElem?_replicate]
  all_goals intro i; split <;> simp

private theorem Matches.gather (ok : Bounded g) (h : Ready g gs seen s) (hv : v < g.size)
    (new : v ∉ seen) :
    let found := Kosaraju.gather g seen v
    Ready g (gs ++ [found.2]) found.1 (step g s v) := by
  have unseen := Classical.byContradiction (mt (h.seen v).mpr new)
  have active := h.fresh hv new
  have result := active.drain ok g.size (by simp)
  simp only [step,ite_eq_left unseen,program,List.foldl_cons,List.foldl_nil]
  exact result.emit v

private theorem simulate (ok : Bounded g) (xs : List Nat)
    (bounded : ∀ i ∈ xs, i < g.size) (h : Ready g gs seen s) :
    ∃ seen', Ready g (drive g xs seen gs.reverse) seen' (xs.foldl (step g) s) := by
  induction xs generalizing gs seen s with
  | nil => exact ⟨seen,by simpa only [drive,List.foldl_nil,List.reverse_reverse] using h⟩
  | cons i xs ih =>
    have rest : ∀ j ∈ xs, j < g.size := fun j m => bounded j (.tail _ m)
    rw [drive,List.foldl_cons]
    split
    · rename_i hit
      rw [step,ite_eq_right ((h.seen i).mp hit)]
      exact ih rest h
    · rename_i new
      have progress := h.gather ok (bounded i (.head _)) new
      simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using
        ih rest progress

private theorem order_bounded (ok : Bounded g) :
    ∀ i ∈ finish (reverse g), i < g.size := by
  simpa only [reverse_size] using (finish_ok (reverse_bounded ok)).bounded

private theorem complete (ok : Bounded g) : ∃ seen, Ready g (partition g) seen (collect g) := by
  simpa only [collect,run,List.reverse_reverse,partition,List.reverse_nil] using
    simulate ok _ (order_bounded ok) (begin_ok g)

theorem members (ok : Bounded g) :
    (collect g).members.toList = (partition g).map Group.members := by
  obtain ⟨_,h⟩ := complete ok
  exact h.members

theorem size (ok : Bounded g) : (collect g).index.size = g.size := by
  obtain ⟨_,h⟩ := complete ok
  exact h.size

theorem index (ok : Bounded g) {i : Nat} (_hi : i < g.size) (id : Nat) :
    (collect g).index[i]?.join = some id ↔
      ∃ group, (partition g)[id]? = some group ∧ i ∈ group.members := by
  obtain ⟨_,h⟩ := complete ok
  simpa [InGroup] using h.label i id

theorem group_iff (ok : Bounded g) {i : Nat} (hi : i < g.size) (id : Nat) :
    (collect g).index[i]? = some (some id) ↔
      ∃ row, (collect g).members[id]? = some row ∧ i ∈ row := by
  have labels := index ok hi id
  have lt : i < (collect g).index.size := by rwa [size ok]
  rw [Array.getElem?_eq_getElem lt] at labels ⊢
  rw [← Array.getElem?_toList,members ok,List.getElem?_map]
  cases get : (partition g)[id]? <;> simp [get] at labels ⊢ <;> exact labels

theorem assigned (ok : Bounded g) {i : Nat} (hi : i < g.size) :
    ∃ id, (collect g).index[i]? = some (some id) ∧ id < (collect g).members.size := by
  have inside := (Sweep.perm ok (schedule ok)).mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨a,mem,inside⟩ := List.mem_flatMap.mp inside
  obtain ⟨id,hit⟩ := List.mem_iff_getElem?.mp mem
  have small : id < (partition g).length := List.getElem?_eq_some_iff.mp hit |>.choose
  have equal := (index ok hi id).mpr ⟨a,hit,inside⟩
  rw [Array.getElem?_eq_getElem (by rwa [size ok])] at equal ⊢
  obtain ⟨_,h⟩ := complete ok
  exact ⟨id,congrArg some equal, h.count.symm ▸ small⟩

/-- Exact counts on the taken branches. Each push sets one index
and each pop appends one member. The outer loop has n iterations
(`order_length`), with at most n final failed pops (`groups`).
Amortized constant-time vector operations therefore suffice for
linear work, including initialization. -/
theorem linear (ok : Bounded g) :
    (collect g).pushes = g.size ∧ (collect g).pops = g.size ∧
      (collect g).scans = Local.arcCount g := by
  obtain ⟨_,h⟩ := complete ok
  have pops : (collect g).pops = g.size := by
    simp [h.pops,(Sweep.perm ok (schedule ok)).length_eq]
  exact ⟨by simp [h.pushes,pops], pops, by simp [h.scans,Sweep.scan_once ok (schedule ok)]⟩

theorem order_length (ok : Bounded g) : (finish (reverse g)).length = g.size := by
  have facts := finish_ok (reverse_bounded ok)
  have perm : (finish (reverse g)).Perm (List.range g.size) := by
    apply (List.perm_ext_iff_of_nodup facts.distinct List.nodup_range).mpr
    intro j
    rw [List.mem_range]
    exact ⟨order_bounded ok j,fun lt => facts.complete j (by rwa [reverse_size])⟩
  simpa using perm.length_eq

private theorem groups_le (g : Graph) (xs : List Nat) (seen : Seen) (gs : List Group) :
    (drive g xs seen gs).length ≤ xs.length + gs.length := by
  induction xs generalizing seen gs with
  | nil => simp [drive]
  | cons i xs ih =>
    rw [drive,List.length_cons]
    split
    · exact Nat.le_trans (ih seen gs) (by omega)
    · refine Nat.le_trans (ih _ _) ?_
      rw [List.length_cons]
      omega

/-- Every candidate is addressable. For a fresh candidate, the group id
is strictly below n, and the entire stack has drained before publication.
This covers n = usize::MAX too, since a valid id is strictly below n. -/
theorem candidate (ok : Bounded g) {pre post : List Nat}
    (split : finish (reverse g) = pre ++ v :: post) :
    let s := pre.foldl (step g) (initial g.size)
    v < s.index.size ∧ s.stack = [] ∧ s.component = [] ∧ s.members.size < g.size ∧
      (s.index[v]?.join = none → (drain g body g.size (mark s v)).stack = []) := by
  have bounded := order_bounded ok
  have len := order_length ok
  rw [split] at bounded len
  have hv := bounded v (List.mem_append_right pre (.head _))
  obtain ⟨prior,h⟩ := simulate ok pre
    (fun i mem => bounded i (List.mem_append_left _ mem)) (begin_ok g)
  refine ⟨by rwa [h.size],h.stack,h.component,?_,?_⟩
  · rw [h.count]
    have priorCount := groups_le g pre ∅ []
    simp only [List.length_append,List.length_cons,List.length_nil,List.reverse_nil] at len ⊢ priorCount
    omega
  · intro miss
    have new : v ∉ prior := fun mem => (h.seen _).mp mem miss
    exact ((h.fresh hv new).drain ok g.size (by simp)).stack

theorem groups (ok : Bounded g) : (collect g).members.size ≤ g.size := by
  obtain ⟨_,h⟩ := complete ok
  rw [h.count]
  simpa only [partition,order_length ok,List.length_nil,Nat.add_zero] using
    groups_le g (finish (reverse g)) ∅ []

/-- Valid machine words and a distinct sentinel at any addressable size.
Out-of-range reads are excluded before unwrapping the outer option. -/
theorem native (ok : Bounded g) {max : Nat} (fits : g.size ≤ max)
    {i : Nat} (hi : i < g.size) :
    ∃ id, (collect g).index[i]? = some (some id) ∧ id < max ∧
      ∃ row, (collect g).members[id]? = some row ∧ i ∈ row := by
  obtain ⟨id,get,lt⟩ := assigned ok hi
  exact ⟨id,get,Nat.lt_of_lt_of_le lt (Nat.le_trans (groups ok) fits),
    (group_iff ok hi id).mp get⟩

/-- Replacing unassigned cells by the machine sentinel preserves the
exact group relation for every valid vertex and arbitrary query id. -/
theorem encoded (ok : Bounded g) {max : Nat} (fits : g.size ≤ max)
    {i : Nat} (hi : i < g.size) (id : Nat) :
    ((collect g).index[i]?.join.getD max = id ↔
      ∃ a, (partition g)[id]? = some a ∧ i ∈ a.members) ∧
    (collect g).index[i]?.join.getD max ≠ max := by
  obtain ⟨k,get,lt,_⟩ := native ok fits hi
  rw [← index ok hi id,get]
  simp [Nat.ne_of_lt lt]

/-- Vertex 1 was pushed before 2, so even the second edge to 1 and
the back edge from 2 leave it below 2 on the stack. -/
example :
    let s := run #[[1,2,1,0],[2,0],[1],[2],[3,3]] [4,3,2,1,0]
    s.members.toList = [[0,2,1],[3],[4]] ∧
      s.index.toList = [some 0,some 0,some 0,some 1,some 2] ∧
      s.pushes = 5 ∧ s.pops = 5 ∧ s.scans = 10 := by decide +kernel

example : (run #[] []).members.size = 0 := by decide +kernel

private def Visit.rust : Visit → String
  | .append => "            component.push(w);\n"
  | .neighbors =>
    "            for &dst in edges[w].as_ref() {\n" ++
    "                if index[dst] == usize::MAX {\n" ++
    "                    index[dst] = id;\n" ++
    "                    stack.push(dst);\n" ++
    "                }\n" ++
    "            }\n"

private def Step.rust : Step → String
  | .start =>
    "        let id = members.len();\n" ++
    "        let mut component = Group::new();\n" ++
    "        index[v] = id;\n" ++
    "        stack.push(v);\n"
  | .flood ops =>
    "        while let Some(w) = stack.pop() {\n" ++
    String.join (ops.map Visit.rust) ++
    "        }\n"
  | .emit => "        members.push(component);\n"

def source :=
  "// Generated by lean/RunRustGraph.lean from Yulang.RustCollect.\n" ++
  "// Mark on push and enumerate on pop, in reverse finish order.\n\n" ++
  "use super::Group;\n\n" ++
  "pub(super) fn collect(edges: &[impl AsRef<[usize]>], order: &[usize]) -> (Vec<usize>, Vec<Group>) {\n" ++
  "    let n = edges.len();\n" ++
  "    let mut index = vec![usize::MAX; n];\n" ++
  "    let mut members = Vec::new();\n" ++
  "    let mut stack = Vec::new();\n" ++
  "    for &v in order.iter().rev() {\n" ++
  "        if index[v] != usize::MAX {\n" ++
  "            continue;\n" ++
  "        }\n" ++
  String.join (program.map Step.rust) ++
  "    }\n" ++
  "    (index, members)\n}\n"

end Yulang.UnifiedInference.SccProjection.Kosaraju.RustCollect
