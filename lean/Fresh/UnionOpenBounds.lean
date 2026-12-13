import Fresh.UnionOpenApply

/-! The least assignment witnesses existence. Preserve each center and
    its remaining constraints for subsequent checks and substitutions. -/
namespace Fresh.Interval.UnionFlow.OpenFlow
variable {α : Type}

structure Interval (α : Type) where
  center : Nat
  lo : List α
  hi : List (α → Bool)

def interval (p : Problem α) (t : Seeds α) (i : Nat) : Interval α :=
  ⟨i,lower t i,gates p (origin p i)⟩

def Interval.Holds (b : Interval α) (s : Env α) :=
  (∀ a ∈ b.lo, s b.center a) ∧ (∀ a, s b.center a → allowed b.hi a = true)

def Within (p : Problem α) (t : Seeds α) (s : Env α) :=
  (∀ e ∈ p.edges, Sub (s e.1) (s e.2)) ∧ ∀ i, (interval p t i).Holds s

theorem within (p : Problem α) (s) :
    Within p (gather p) s ↔ Models p s := by
  constructor
  · rintro ⟨flow,atSlot⟩
    refine ⟨fun x e => (atSlot x.1).1 x.2 ((lower_eq ..).mpr ⟨x,e,.refl,rfl⟩),flow,?_⟩
    intro g e a v
    exact (allowed_eq ..).mp ((atSlot g.1).2 a v) g e .refl
  · intro h
    exact ⟨h.edge,fun i => ⟨least h i,fun a v =>
      (allowed_eq ..).mpr fun g e path => h.guard g e a (h.push path a v)⟩⟩

def extend (p q : Problem α) : Problem α :=
  ⟨p.seeds ++ q.seeds,p.edges ++ q.edges,p.guards ++ q.guards⟩

theorem extend_eq (p q : Problem α) (s) :
    Models (extend p q) s ↔ Within p (gather p) s ∧ Models q s := by
  rw [within]
  constructor
  · intro h
    exact ⟨⟨fun x m => h.seed x (List.mem_append_left _ m),
      fun e m => h.edge e (List.mem_append_left _ m),
      fun g m => h.guard g (List.mem_append_left _ m)⟩,
      ⟨fun x m => h.seed x (List.mem_append_right _ m),
      fun e m => h.edge e (List.mem_append_right _ m),
      fun g m => h.guard g (List.mem_append_right _ m)⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨List.forall_mem_append.mpr ⟨a.seed,b.seed⟩,
      List.forall_mem_append.mpr ⟨a.edge,b.edge⟩,List.forall_mem_append.mpr ⟨a.guard,b.guard⟩⟩

theorem later (p q : Problem α) :
    check (extend p q) (gather (extend p q)) = true ↔
      ∃ s, Within p (gather p) s ∧ Models q s := by
  simp only [accepted,extend_eq]

/-- Count successful and duplicate queue removals. Lookup of adjacency
    and testing a user-supplied predicate have separate costs. -/
def pops (p : Problem α) (us : List Use) :=
  ((gather p).map fun t => t.2.pops).sum + (us.map fun u => (origin p u.input).pops).sum

theorem work (p : Problem α) (us : List Use) :
    pops p us ≤ (p.seeds.length + us.length) * (1 + p.edges.length) := by
  have h {β : Type} (start : β → Nat) (xs : List β) :
      (xs.map fun x => (origin p (start x)).pops).sum ≤ xs.length * (1 + p.edges.length) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (linear _ [_])
  simp only [pops,gather,List.map_map,Function.comp_def,Nat.add_mul]
  exact Nat.add_le_add (h Prod.fst p.seeds) (h Use.input us)

theorem projections {p : Problem α} {us cs} (ok : prepare p us = some cs) :
    cs.length = (us.map fun u => u.outputs.length).sum := by
  unfold prepare at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  simp [List.length_flatMap,emit]

end Fresh.Interval.UnionFlow.OpenFlow
