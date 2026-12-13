import Fresh.UnionHead

namespace Fresh.Interval.UnionFlow.Returns.Heads
open Fresh.Mono (Index)

def Pending (g : Components.Graph) (t : Marks) (jobs : List Job) :=
  ∀ i k, t.read i = some k → ∀ j, (i,j) ∈ g → t.read j = some k ∨ (j,k) ∈ jobs

def State (g : Components.Graph) (t : Marks) (jobs : List Job) (s : Env) :=
  Below t.read s ∧ Contains s jobs ∧ Closed g s

def Exact (P : Env → Prop) : Option Marks → Prop
  | none => ∀ s, ¬ P s
  | some t => Least P t.read

theorem keep {t : Marks} {i k} (hit : t.read i = some k) (g xs) :
    State g t ((i,k)::xs) = State g t xs := by
  funext s
  apply propext
  simp only [State,Contains,List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1,h.2.1.2,h.2.2⟩, fun h => ⟨h.1,⟨h.1 _ _ hit,h.2.1⟩,h.2.2⟩⟩

theorem fresh {t : Marks} {i} (miss : t.read i = none) (k g xs) :
    State g t ((i,k)::xs) =
      State g (t.write i k) (push (UnionFlow.next g i) k ++ xs) := by
  funext s
  apply propext
  simp only [State,Contains,List.forall_mem_append,List.forall_mem_cons,push,
    List.forall_mem_map,mem_next]
  constructor
  · rintro ⟨old,⟨here,rest⟩,closed⟩
    refine ⟨?_,⟨fun j e => closed i j e _ here,rest⟩,closed⟩
    intro j l h
    rw [Index.read_write] at h
    split at h
    next eq => subst j; exact here.trans h
    exact old j l h
  · rintro ⟨old,⟨_,rest⟩,closed⟩
    refine ⟨?_,⟨old i k (by simp),rest⟩,closed⟩
    intro j l h
    apply old
    by_cases eq : j = i
    · subst j; rw [miss] at h; contradiction
    simp [eq,h]

theorem drop {g t i k xs} (p : Pending g t ((i,k)::xs)) (hit : t.read i = some k) :
    Pending g t xs := by
  intro a b h j e
  rcases p a b h j e with yes|todo
  · exact .inl yes
  rcases List.mem_cons.mp todo with eq|later
  · cases eq; exact .inl hit
  exact .inr later

theorem queue {g t i k xs} (p : Pending g t ((i,k)::xs)) (miss : t.read i = none) :
    Pending g (t.write i k) (push (UnionFlow.next g i) k ++ xs) := by
  intro a b h j e
  simp only [Index.read_write] at h ⊢
  split at h
  next eq =>
    subst a
    cases h
    exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨j,(mem_next ..).mpr e,rfl⟩))
  rcases p a b h j e with yes|todo
  · have ne : j ≠ i := fun eq => by subst j; rw [miss] at yes; contradiction
    exact .inl (by rw [ite_eq_right ne,yes])
  rcases List.mem_cons.mp todo with eq|later
  · cases eq; exact .inl (by simp)
  exact .inr (List.mem_append_right _ later)

theorem scan_exact (g links indexed t xs) (p : Pending g t xs) :
    Exact (State g t xs) (scan g links indexed t xs).marks := by
  fun_induction scan with
  | case1 =>
    refine ⟨⟨fun _ _ => id,by simp [Contains],?_⟩,fun _ h => h.1⟩
    exact fun i j e k h => (p i k h j e).resolve_right (by simp)
  | case2 =>
    rename_i t i xs seen k hit ih
    have h : t.read i = some k := by simpa only [seen,Index.readMetered_fst] using hit
    rw [keep h]
    exact ih (drop p h)
  | case3 =>
    rename_i t i k xs seen l hit ne
    have h : t.read i = some l := by simpa only [seen,Index.readMetered_fst] using hit
    intro s valid
    have here := valid.2.1 _ (.head _)
    exact ne (Option.some.inj (here.symm.trans (valid.1 _ _ h)))
  | case4 =>
    rename_i t i k xs seen miss r rest w ih
    have h : t.read i = none := by simpa only [seen,Index.readMetered_fst] using miss
    have eq : r.1.getD [] = UnionFlow.next g i :=
      (congrArg (fun v => v.getD []) (Index.readMetered_fst links i)).trans (indexed i)
    simp only [Report.charge,w,Index.writeMetered_fst,rest,eq] at ih ⊢
    rw [fresh h]
    exact ih (queue p h)

theorem Problem.exact (p : Problem) : Exact p.Model p.solve.marks := by
  have h := scan_exact p.edges (build p.edges) (row_eq _) .empty p.seeds
    (by simp [Pending])
  have eq : State p.edges .empty p.seeds = p.Model := by
    funext s; simp [State,Model,Below]
  rw [eq] at h
  exact h

end Fresh.Interval.UnionFlow.Returns.Heads
