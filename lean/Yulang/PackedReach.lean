import Yulang.SccBroadcast

/-!
# Simultaneous propagation of a fixed set of bits

The specification `Has` speaks only of paths in the input graph.
The implementation stores one word per vertex. Numeric dispatch uses
four bits. Lower bounds use the same traversal at another width. A stack entry carries
a vertex and a word. When the pop adds any new bit, publish the joined
word and send that word down each outgoing edge, once per adjacency.
A vertex with several new bits need not scan its edges for each one.

First we show safety and completeness for *any* finished run. The
termination proof and the exact bound on stack work are separate.
-/
namespace Yulang.UnifiedInference.SccProjection.Packed

abbrev Word := BitVec 4
abbrev Item := Nat × Word

structure Buffer (width : Nat) where
  table : Array (BitVec width)
  stack : List (Nat × BitVec width)

abbrev State := Buffer 4

variable {width : Nat}

def Has (g : Graph) (seed : Nat → BitVec width) (i k : Nat) :=
  ∃ j, j < g.size ∧ (seed j).getLsbD k ∧ Path g j i

def read (t : Array (BitVec width)) (i : Nat) := t[i]?.getD 0

def initial (g : Graph) (seed : Nat → BitVec width) : Buffer width :=
  ⟨Array.replicate g.size 0,
    ((List.range g.size).filterMap fun i =>
      if seed i = 0 then none else some (i,seed i)).reverse⟩

def emit (g : Graph) (i : Nat) (w : BitVec width) : List (Nat × BitVec width) :=
  ((next g i).map (·,w)).reverse

def pop (g : Graph) (t : Array (BitVec width)) (i : Nat) (w : BitVec width) (xs : List (Nat × BitVec width)) : Buffer width :=
  let old := read t i
  let new := old ||| w
  if new = old then ⟨t,xs⟩ else
    ⟨t.setIfInBounds i new, emit g i new ++ xs⟩

/-- `fuel` is only an accounting argument. The final bound proves that
the second match arm is unreachable when called by `solve`. -/
def execute (g : Graph) : Nat → Buffer width → Buffer width
  | _, ⟨t,[]⟩ => ⟨t,[]⟩
  | 0, s => s
  | n+1, ⟨t,(i,w)::xs⟩ => execute g n (pop g t i w xs)

def Learned (s : Buffer width) (i k : Nat) :=
  (read s.table i).getLsbD k = true ∨ ∃ w, (i,w) ∈ s.stack ∧ w.getLsbD k = true

/-- Queued facts are already justified, but need not have been
propagated. Only published facts impose an obligation on successors. -/
structure Correct (g : Graph) (seed : Nat → BitVec width) (s : Buffer width) : Prop where
  size : s.table.size = g.size
  bounded : ∀ x ∈ s.stack, x.1 < g.size
  sound : ∀ i k, Learned s i k → Has g seed i k
  start : ∀ i, i < g.size → ∀ k, (seed i).getLsbD k → Learned s i k
  edges : ∀ i k, (read s.table i).getLsbD k → ∀ j ∈ next g i, Learned s j k

variable {g : Graph} {seed : Nat → BitVec width} {s : Buffer width} {i j k : Nat}
    {t : Array (BitVec width)} {w : BitVec width} {xs : List (Nat × BitVec width)}

theorem read_zero (n i : Nat) : read (width := width) (Array.replicate n 0) i = 0 := by
  simp only [read, Array.getElem?_replicate]
  split <;> rfl

private theorem at_start {x : (Nat × BitVec width)} :
    x ∈ (initial g seed).stack ↔ x.1 < g.size ∧ seed x.1 ≠ 0 ∧ x.2 = seed x.1 := by
  rcases x with ⟨i,v⟩
  simp only [initial,List.mem_reverse,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨j,h,e⟩
    split at e
    · contradiction
    cases e
    exact ⟨h,by assumption,rfl⟩
  · rintro ⟨lt,yes,rfl⟩
    exact ⟨_,lt,by simp only [yes,↓reduceIte]⟩

theorem begin_run (g : Graph) (seed : Nat → BitVec width) : Correct g seed (initial g seed) := by
  refine ⟨Array.size_replicate,fun _ mem => (at_start.mp mem).1,?_,?_,?_⟩
  · rintro i k (h|⟨u,mem,a⟩)
    · dsimp only [initial] at h; rw [read_zero] at h; simp at h
    obtain ⟨lt,_,eq⟩ := at_start.mp mem
    exact ⟨i,lt,eq ▸ a,.start⟩
  · intro i lt k h
    have nz : seed i ≠ 0 := fun e => by simp [e] at h
    exact .inr ⟨_,at_start.mpr ⟨lt,nz,rfl⟩,h⟩
  · intro i k a; dsimp only [initial] at a; rw [read_zero] at a; simp at a

private theorem same (h : i < t.size) :
    read (t.setIfInBounds i w) i = w := by simp [read,h]

private theorem other (diff : i ≠ j) :
    read (t.setIfInBounds i w) j = read t j := by
  simp [read,diff]

private theorem pushed {u : BitVec width} : (j,u) ∈ emit g i w ↔ j ∈ next g i ∧ u = w := by
  simp only [emit,List.mem_reverse,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,h,e,r⟩; subst j; exact ⟨h,r.symm⟩
  · rintro ⟨h,e⟩; exact ⟨j,h,rfl,e.symm⟩

private theorem inherited (lt : i < t.size)
    (h : Learned ⟨t,(i,w)::xs⟩ j k) : Learned (pop g t i w xs) j k := by
  unfold pop
  dsimp only
  split
  · rename_i skip
    rcases h with cached|⟨u,mem,on⟩
    · exact .inl cached
    rcases List.mem_cons.mp mem with e|tail
    · cases e
      left
      change (read t _).getLsbD k = true
      rw [← skip, BitVec.getLsbD_or, on, Bool.or_true]
    exact .inr ⟨u,tail,on⟩
  · rcases h with cached|⟨u,mem,on⟩
    · left
      dsimp only at *
      by_cases id : i = j
      · subst j; rw [same lt,BitVec.getLsbD_or,cached,Bool.true_or]
      rw [other id]
      exact cached
    rcases List.mem_cons.mp mem with e|tail
    · cases e
      left
      dsimp only
      rw [same lt,BitVec.getLsbD_or,on,Bool.or_true]
    exact .inr ⟨u,List.mem_append_right _ tail,on⟩

private theorem Correct.advance (h : Correct g seed ⟨t,(i,w)::xs⟩)
    (ok : Bounded g) : Correct g seed (pop g t i w xs) := by
  have hi : i < g.size := h.bounded _ List.mem_cons_self
  have lt : i < t.size := h.size.symm ▸ hi
  have both (k : Nat) (on : (read t i ||| w).getLsbD k) : Has g seed i k := by
    rw [BitVec.getLsbD_or, Bool.or_eq_true] at on
    exact h.sound _ _ (on.imp_right fun a => ⟨w,List.mem_cons_self,a⟩)
  have keep := fun {j k} => @inherited width g i j k t w xs lt
  refine ⟨?_,?_,?_,fun j m k y => keep (h.start j m k y),?_⟩
  · unfold pop; dsimp only; split <;> simpa using h.size
  · unfold pop; dsimp only; split
    · exact fun _ m => h.bounded _ (List.mem_cons_of_mem _ m)
    · rintro ⟨j,v⟩ m
      rcases List.mem_append.mp m with a|b
      · exact ok (pushed.mp a).1
      exact h.bounded _ (List.mem_cons_of_mem _ b)
  · intro j k learned
    unfold pop at learned
    dsimp only at learned
    split at learned
    · rcases learned with on|⟨v,m,on⟩
      · exact h.sound _ _ (.inl on)
      exact h.sound _ _ (.inr ⟨v,List.mem_cons_of_mem _ m,on⟩)
    · rcases learned with on|⟨v,m,on⟩
      · dsimp only at on
        by_cases eq : i = j
        · subst j; rw [same lt] at on; exact both k on
        rw [other eq] at on
        exact h.sound _ _ (.inl on)
      rcases List.mem_append.mp m with a|b
      · obtain ⟨edge,rfl⟩ := pushed.mp a
        obtain ⟨src,inside,yes,route⟩ := both k on
        exact ⟨src,inside,yes,route.step edge⟩
      exact h.sound _ _ (.inr ⟨v,List.mem_cons_of_mem _ b,on⟩)
  · intro j k on u e
    by_cases eq : i = j
    · subst j
      unfold pop at on ⊢
      dsimp only at on ⊢
      split
      · rename_i skip
        have := keep (h.edges i k (by simpa [skip] using on) u e)
        simpa [pop,skip] using this
      · rename_i change
        simp only [change, ↓reduceIte,same lt] at on
        exact .inr ⟨_,List.mem_append_left _ (pushed.mpr ⟨e,rfl⟩),on⟩
    have old : (read t j).getLsbD k := by
      unfold pop at on; dsimp only at on; split at on
      · exact on
      · simpa only [other eq] using on
    exact keep (h.edges _ _ old _ e)

theorem Correct.execute (h : Correct g seed s) (ok : Bounded g) (n : Nat) :
    Correct g seed (Packed.execute g n s) := by
  induction n generalizing s with
  | zero => cases s with | mk t xs => cases xs <;> exact h
  | succ n ih =>
    rcases s with ⟨t, _ | ⟨⟨i,w⟩,xs⟩⟩
    · exact h
    exact ih (h.advance ok)

theorem Correct.complete (h : Correct g seed s) (done : s.stack = []) :
    (read s.table i).getLsbD k ↔ Has g seed i k := by
  have known (j : Nat) : Learned s j k ↔ (read s.table j).getLsbD k := by
    simp [Learned,done]
  refine ⟨fun y => h.sound _ _ (.inl y),?_⟩
  rintro ⟨j,lt,on,path⟩
  induction path with
  | start => exact (known j).mp (h.start _ lt _ on)
  | step _ e ih => exact (known _).mp (h.edges _ _ ih _ e)

private def zeros (x : BitVec width) : Nat → Nat
  | 0 => 0
  | n+1 => zeros x n + (if x.getLsbD n then 0 else 1)

/-- Counting unset bits gives a uniform bound without a case split over
the possible words. Equality forces every old bit to be unchanged. -/
private theorem change (x y : BitVec width) (n : Nat) :
    zeros (x ||| y) n ≤ zeros x n ∧
    (zeros (x ||| y) n = zeros x n →
      ∀ i < n, (x ||| y).getLsbD i = x.getLsbD i) := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    obtain ⟨le,eq⟩ := ih
    simp only [zeros,BitVec.getLsbD_or]
    cases hx : x.getLsbD n <;> cases hy : y.getLsbD n <;> simp only [Bool.false_or,
      Bool.true_or, Bool.false_eq_true, ite_true, ite_false] <;>
      refine ⟨by omega,fun same i lt => ?_⟩ <;> by_cases h : i = n
    all_goals first
      | subst i; simp [hx,hy] <;> omega
      | simpa only [BitVec.getLsbD_or] using eq (by omega) i (by omega)

def missing (w : BitVec width) := zeros w width

theorem gains (x y : BitVec width) (diff : x ||| y ≠ x) :
    missing (x ||| y) + 1 ≤ missing x := by
  apply Nat.lt_of_le_of_ne (change x y width).1
  exact fun h => diff (BitVec.eq_of_getLsbD_eq ((change x y width).2 h))

private theorem zero (n : Nat) : zeros (0 : BitVec width) n = n := by
  induction n <;> simp_all [zeros]

/-- Charge each not-yet-present bit for the length of its adjacency.
A changed vertex can pay for an entire new batch of stack entries.
The argument needs no bound on the length of a path. -/
def budget (g : Graph) (t : Array (BitVec width)) (nodes : List Nat) :=
  (nodes.map fun i => missing (read t i) * (next g i).length).sum

def credit (g : Graph) (s : Buffer width) :=
  s.stack.length + budget g s.table (List.range g.size)

private theorem saved (lt : i < t.size) (gain : missing w + 1 ≤ missing (read t i))
    (nodes : List Nat) :
    budget g (t.setIfInBounds i w) nodes + (if i ∈ nodes then (next g i).length else 0) ≤
      budget g t nodes := by
  induction nodes with
  | nil => simp [budget]
  | cons j nodes ih =>
    have expand (s : Array (BitVec width)) :
        budget g s (j::nodes) = missing (read s j) * (next g j).length + budget g s nodes := by
      simp [budget]
    rw [expand,expand]
    by_cases eq : i = j
    · subst j
      rw [same lt, ite_eq_left (List.mem_cons_self ..)]
      have pay := Nat.mul_le_mul_right (next g i).length gain
      rw [Nat.succ_mul] at pay
      omega
    · simp only [other eq, List.mem_cons, eq, false_or]
      omega

theorem decreasing (lt : i < t.size) (size : t.size = g.size) :
    credit g (pop g t i w xs) + 1 ≤ credit g ⟨t,(i,w)::xs⟩ := by
  unfold pop
  dsimp only
  split
  · simp [credit,Nat.add_right_comm]
  · rename_i change
    have reduced := saved (g := g) lt (gains _ _ change) (List.range g.size)
    rw [ite_eq_left (List.mem_range.mpr (size ▸ lt))] at reduced
    simp only [credit, List.length_cons, List.length_append, emit, List.length_reverse, List.length_map]
    omega

private theorem initial_budget (g : Graph) :
    budget g (Array.replicate g.size (0 : BitVec width)) (List.range g.size) = width * Local.arcCount g := by
  rw [← Local.edge_count, Components.edges, List.length_flatMap]
  generalize List.range g.size = nodes
  induction nodes with
  | nil => simp [budget]
  | cons i nodes ih =>
    have empty : missing (0 : BitVec width) = width := zero width
    simp only [budget, List.map_cons,List.sum_cons, read_zero, empty,List.length_map,
      Nat.mul_add] at *
    exact congrArg (_ + ·) ih

def limit (width : Nat) (g : Graph) := g.size + width * Local.arcCount g

theorem initial_credit (g : Graph) (seed : Nat → BitVec width) :
    credit g (initial g seed) ≤ limit width g := by
  simp only [credit,initial,List.length_reverse,initial_budget,limit]
  exact Nat.add_le_add_right (by simpa using List.length_filterMap_le _ (List.range g.size)) _

/-- Relational pop count for a stack machine that has no fuel check. -/
inductive Finishes (g : Graph) : Buffer width → Nat → Buffer width → Prop where
  | empty {t : Array (BitVec width)} : Finishes g ⟨t,[]⟩ 0 ⟨t,[]⟩
  | next {t : Array (BitVec width)} {i k : Nat} {w : BitVec width} {xs : List (Nat × BitVec width)} {s : Buffer width} : Finishes g (pop g t i w xs) k s → Finishes g ⟨t,(i,w)::xs⟩ (k+1) s

theorem Finishes.exact {m : Nat} {s' : Buffer width} (h : Finishes g s m s') :
    s'.stack = [] ∧ ∀ n, m ≤ n → execute g n s = s' := by
  induction h with
  | empty => exact ⟨rfl,fun n _ => by cases n <;> rfl⟩
  | next _ ih =>
    refine ⟨ih.1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact ih.2 _ (Nat.le_of_succ_le_succ hn)

private theorem terminates (ok : Bounded g) (n : Nat)
    (h : Correct g seed s) (enough : credit g s ≤ n) :
    ∃ m, m ≤ n ∧ Finishes g s m (execute g n s) := by
  induction n generalizing s with
  | zero =>
    rcases s with ⟨t, _ | ⟨x,xs⟩⟩
    · exact ⟨0,Nat.le_refl _,.empty⟩
    simp [credit] at enough
  | succ n ih =>
    rcases s with ⟨t, _ | ⟨⟨i,w⟩,xs⟩⟩
    · exact ⟨0,Nat.zero_le _,.empty⟩
    have lt : i < t.size := h.size.symm ▸ h.bounded _ List.mem_cons_self
    have down := decreasing (i:=i) (w:=w) (xs:=xs) lt h.size
    obtain ⟨m,b,run⟩ := ih (h.advance ok) (by omega)
    exact ⟨m+1,Nat.succ_le_succ b,.next run⟩

def solve (g : Graph) (seed : Nat → BitVec width) := execute g (limit width g) (initial g seed)

theorem linear (ok : Bounded g) (seed : Nat → BitVec width) :
    ∃ m, m ≤ g.size + width * Local.arcCount g ∧
      Finishes g (initial g seed) m (solve g seed) :=
  terminates ok (limit width g) (begin_run g seed) (initial_credit g seed)

theorem solve_iff (ok : Bounded g) (seed : Nat → BitVec width) (i k : Nat) :
    (read (solve g seed).table i).getLsbD k ↔ Has g seed i k := by
  obtain ⟨_,_,run⟩ := linear ok seed
  exact ((begin_run g seed).execute ok (limit width g)).complete run.exact.1

end Yulang.UnifiedInference.SccProjection.Packed
