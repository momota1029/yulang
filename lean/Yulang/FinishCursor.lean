import Yulang.RustTranspose

/-!
# A suspended DFS row is a pointer

The specification of the first pass uses one task per edge. The
implementation keeps just a pair of machine indices per active vertex.
`read` relates the two stacks. `fetch_ok` justifies all array reads
and proves that advancing the pointer consumes exactly one task.
-/
namespace Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor

open CSR (Buffer get)

structure Table (g : Graph) (b : Buffer) : Prop where
  size : b.starts.size = g.size+1
  limits : ∀ i, i < g.size → get b.starts i ≤ get b.starts (i+1) ∧
    get b.starts (i+1) ≤ b.sources.size
  rows : ∀ i, i < g.size → b.read i = next g i

variable {g : Graph} {b : Buffer}

theorem table_ok (ok : Bounded g) : Table (reverse g) (CSR.Rust.run g) := by
  rw [CSR.Rust.implements]
  refine ⟨by simpa using (CSR.sizes ok).1,by simpa using (CSR.sizes ok).2.2.2.2,?_⟩
  intro i h
  rw [reverse_size] at h
  exact (CSR.read_eq (CSR.bounded _ ok) h).trans (CSR.stable h).symm

structure Frame where
  v : Nat
  pos : Nat

structure Todo where
  dfs : List Frame
  roots : List Nat

def ready (b : Buffer) (i : Nat) : Frame := ⟨i,get b.starts i⟩

def Frame.read (b : Buffer) (f : Frame) :=
  let stop := get b.starts (f.v+1)
  (List.range' f.pos (stop-f.pos)).map fun k => Task.enter (get b.sources k)

/-- `roots` is the unconsumed suffix of Rust's range iterator. -/
def read (b : Buffer) (t : Todo) :=
  t.dfs.flatMap (fun f => f.read b ++ [.leave f.v]) ++ t.roots.map .enter

def start (n : Nat) : Todo := ⟨[],List.range n⟩

def descend (b : Buffer) (t : Todo) (i : Nat) : Todo :=
  ⟨ready b i :: t.dfs,t.roots⟩

def fetch (b : Buffer) : Todo → Option (Task × Todo)
  | ⟨[],[]⟩ => none
  | ⟨[],i::xs⟩ => some (.enter i,⟨[],xs⟩)
  | ⟨f::rest,xs⟩ =>
    if f.pos < get b.starts (f.v+1) then
      some (.enter (get b.sources f.pos),⟨⟨f.v,f.pos+1⟩::rest,xs⟩)
    else some (.leave f.v,⟨rest,xs⟩)

theorem descend_eq (tab : Table g b) (t : Todo) {i : Nat} (hi : i < g.size) :
    read b (descend b t i) = (next g i).map .enter ++ .leave i :: read b t := by
  rw [← tab.rows _ hi]
  simp [read,descend,ready,Frame.read,List.range'_eq_map_range,
    Buffer.read,Function.comp_def]

theorem fetch_eq (b : Buffer) (t : Todo) :
    read b t = match fetch b t with
    | none => []
    | some (a,t') => a :: read b t' := by
  rcases t with ⟨_|⟨f,rest⟩,xs⟩
  · cases xs <;> simp [read,fetch]
  rw [fetch]
  by_cases h : f.pos < get b.starts (f.v+1)
  · rw [ite_eq_left h]
    have len : get b.starts (f.v+1) - f.pos = (get b.starts (f.v+1) - (f.pos+1)) + 1 := by omega
    simp only [read,Frame.read,len,List.range'_succ,List.map_cons,List.flatMap_cons,
      List.cons_append]
  · rw [ite_eq_right h]
    have len : get b.starts (f.v+1) - f.pos = 0 := by omega
    simp [read,Frame.read,len]

def vertex : Task → Nat
  | .enter i | .leave i => i

structure Within (g : Graph) (b : Buffer) (t : Todo) : Prop where
  vertices : ∀ act ∈ read b t, vertex act < g.size
  pointers : ∀ f ∈ t.dfs, f.v < g.size ∧ f.pos ≤ get b.starts (f.v+1)

variable {t u : Todo} {act : Task}

theorem initial (g : Graph) (b : Buffer) : Within g b (start g.size) := by
  constructor <;> simp [start, read, vertex]

theorem Within.opened (h : Within g b t) (valid : Bounded g) (tab : Table g b)
    {i : Nat} (hi : i < g.size) : Within g b (descend b t i) := by
  constructor
  · rw [descend_eq tab t hi]
    intro a ha
    rcases List.mem_append.mp ha with lhs | rhs
    · obtain ⟨j,edge,rfl⟩ := List.mem_map.mp lhs
      exact valid edge
    · rcases List.mem_cons.mp rhs with rfl | old
      · exact hi
      · exact h.vertices _ old
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | old
    · exact ⟨hi,(tab.limits _ hi).1⟩
    · exact h.pointers _ old

theorem fetch_ok (h : Within g b t) (step : fetch b t = some (act,u)) :
    vertex act < g.size ∧ Within g b u := by
  have all := h.vertices
  rw [fetch_eq,step] at all
  refine ⟨all _ (.head _),fun x hx => all _ (.tail _ hx),?_⟩
  intro z hz
  rcases t with ⟨frames,roots⟩
  cases frames with
  | nil => cases roots with
    | nil => cases step
    | cons i xs => cases step; cases hz
  | cons f rest =>
    obtain ⟨lt,_⟩ := h.pointers f (.head _)
    rw [fetch] at step
    split at step
    · rename_i cond
      cases step
      rcases List.mem_cons.mp hz with rfl | old
      · exact ⟨lt,cond⟩
      · exact h.pointers _ (.tail _ old)
    · cases step; exact h.pointers _ (.tail _ hz)

/-- All three indexes touched by the cursor loop are in range. -/
theorem indexes (h : Within g b t) (tab : Table g b) {f : Frame} (top : f ∈ t.dfs) :
    f.v < g.size ∧ f.v+1 < b.starts.size ∧
    (f.pos < get b.starts (f.v+1) → f.pos < b.sources.size) := by
  have hi := (h.pointers _ top).1
  rw [tab.size]
  exact ⟨hi,Nat.succ_lt_succ hi,fun lt => Nat.lt_of_lt_of_le lt (tab.limits _ hi).2⟩

end Yulang.UnifiedInference.SccProjection.Kosaraju.Cursor
