import Yulang.FinishCursor

/-!
# One step of the first pass

A bitmap replaces the reference set. It is marked when a frame is
pushed. Completing a frame appends its vertex to the output vector
whose contents are modeled newest first.
-/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor

open CSR (Buffer get)

structure State where
  seen : Array Bool
  todo : Todo
  out : List Nat

def init (n : Nat) : State := ⟨Array.replicate n false,start n,[]⟩

def marked (flags : Array Bool) (i : Nat) := flags[i]?.getD false

def visit (b : Buffer) (s : State) (todo : Todo) : Task → State
  | .leave i => ⟨s.seen,todo,i :: s.out⟩
  | .enter i =>
    if marked s.seen i then ⟨s.seen,todo,s.out⟩ else
      ⟨s.seen.setIfInBounds i true,descend b todo i,s.out⟩

def step (b : Buffer) (s : State) :=
  (fetch b s.todo).map fun (a,t) => visit b s t a

variable {g : Graph} {b : Buffer} {s : State} {seen : Seen} {t : Todo} {act : Task}
    {k : Nat}

structure Encoding (g : Graph) (a : Array Bool) (seen : Seen) : Prop where
  size : a.size = g.size
  correct : ∀ i, i < g.size → (marked a i ↔ i ∈ seen)

theorem Encoding.insert {a : Array Bool} (h : Encoding g a seen)
    {i : Nat} (hi : i < g.size) :
    Encoding g (a.setIfInBounds i true) (seen.insert i) := by
  have lt := h.size.symm ▸ hi
  refine ⟨by simp [h.size],?_⟩
  intro j hj
  rw [Std.HashSet.mem_insert,beq_iff_eq,← h.correct j hj]
  by_cases eq : i = j
  · subst j; simp [marked,lt]
  · simp [marked,eq]

def cost (g : Graph) (b : Buffer) (seen : Seen) (s : State) :=
  (read b s.todo).length + credit g seen (List.range g.size)

def result (g : Graph) (b : Buffer) (seen : Seen) (s : State) (k : Nat) :=
  walk g k seen (read b s.todo) s.out

structure Sim (g : Graph) (b : Buffer) (seen : Seen) (s : State) (k : Nat) : Prop where
  valid : Within g b s.todo
  flags : Encoding g s.seen seen
  enough : cost g b seen s ≤ k

theorem begin_sim (g : Graph) (b : Buffer) : Sim g b ∅ (init g.size) (budget g) := by
  refine ⟨initial _ _,⟨by simp [init],?_⟩,?_⟩
  · intro i hi; simp [init,marked,hi]
  · simp [cost,budget,init,read,start]

theorem simulation (ok : Bounded g) (tab : Table g b) (h : Sim g b seen s (k+1))
    (f : fetch b s.todo = some (act,t)) :
    let u := visit b s t act
    ∃ seen', Sim g b seen' u k ∧ result g b seen s (k+1) = result g b seen' u k := by
  obtain ⟨inside,wf⟩ := fetch_ok h.valid f
  have tasks : read b s.todo = act :: read b t := by rw [fetch_eq,f]
  have paid := h.enough
  rw [cost,tasks,List.length_cons] at paid
  dsimp only [result]
  rw [tasks]
  cases act with
  | leave i =>
    exact ⟨seen,⟨wf,h.flags,by simp only [cost,visit]; omega⟩,by rw [walk];rfl⟩
  | enter i =>
    change i < g.size at inside
    rw [walk,visit]
    by_cases hit : i ∈ seen
    · rw [ite_eq_left hit,ite_eq_left ((h.flags.correct i inside).mpr hit)]
      exact ⟨seen,⟨wf,h.flags,by simp only [cost]; omega⟩,rfl⟩
    · rw [ite_eq_right hit,ite_eq_right (mt (h.flags.correct i inside).mp hit)]
      refine ⟨seen.insert i,⟨wf.opened ok tab inside,h.flags.insert inside,?_⟩,?_⟩
      · have decrease := charge g (List.range g.size) hit
        rw [ite_eq_left (List.mem_range.mpr inside)] at decrease
        simp only [cost,descend_eq tab t inside,List.length_append,List.length_map,
          List.length_cons]
        omega
      · simp only [descend_eq tab t inside]

end Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor
