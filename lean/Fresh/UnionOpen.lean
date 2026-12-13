import Fresh.UnionProjectionScan

/-! Inclusion constraints over an open alphabet. Check an upper bound
    when a value reaches it. Enumerating its complement would be wrong
    for a constructor introduced after generalization. -/
namespace Fresh.Interval.UnionFlow.OpenFlow
open Components (Path)

structure Problem (α : Type) where
  seeds : List (Nat × α) := []
  edges : Components.Graph := []
  guards : List (Nat × (α → Bool)) := []

variable {α : Type}

def origin (p : Problem α) (i : Nat) := walk p.edges [] [i]

theorem reaches (p : Problem α) (i j) :
    j ∈ (origin p i).seen ↔ Path p.edges i j := by
  change j ∈ reach p.edges [i] ↔ _
  simp [path]

structure Models (p : Problem α) (s : Env α) : Prop where
  seed : ∀ x ∈ p.seeds, s x.1 x.2
  edge : ∀ e ∈ p.edges, Sub (s e.1) (s e.2)
  guard : ∀ g ∈ p.guards, ∀ a, s g.1 a → g.2 a = true

theorem Models.push {p : Problem α} {s i j} (h : Models p s)
    (r : Path p.edges i j) : Sub (s i) (s j) := by
  intro a v
  induction r with
  | refl => exact v
  | next _ e ih => exact h.edge _ e a ih

abbrev Seeds (α : Type) := List (α × Scan)
def gather (p : Problem α) : Seeds α := p.seeds.map fun x => (x.2,origin p x.1)

def gates (p : Problem α) (r : Scan) :=
  (p.guards.filter fun g => decide (g.1 ∈ r.seen)).map Prod.snd

def allowed (gs : List (α → Bool)) (a : α) := gs.all fun f => f a
def check (p : Problem α) (table : Seeds α) :=
  table.all fun t => allowed (gates p t.2) t.1

theorem allowed_eq (p : Problem α) (i a) :
    allowed (gates p (origin p i)) a = true ↔
    ∀ g ∈ p.guards, Path p.edges i g.1 → g.2 a = true := by
  simp only [allowed,gates,List.all_eq_true,List.forall_mem_map,List.mem_filter,
    decide_eq_true_eq,reaches,and_imp]

def lower (table : Seeds α) (j : Nat) :=
  (table.filter fun t => decide (j ∈ t.2.seen)).map Prod.fst

theorem lower_eq (p : Problem α) (j a) :
    a ∈ lower (gather p) j ↔ ∃ x ∈ p.seeds, Path p.edges x.1 j ∧ x.2 = a := by
  constructor
  · intro h
    obtain ⟨t,u,e⟩ := List.mem_map.mp h
    obtain ⟨m,seen⟩ := List.mem_filter.mp u
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact ⟨x,a,(reaches ..).mp (of_decide_eq_true seen),e⟩
  · rintro ⟨x,m,r,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x,m,rfl⟩,
      decide_eq_true ((reaches ..).mpr r)⟩,rfl⟩

def minimum (p : Problem α) : Env α := fun j a => a ∈ lower (gather p) j

theorem least {p : Problem α} {s} (h : Models p s) (i) : Sub (minimum p i) (s i) := by
  intro a m
  obtain ⟨x,e,r,rfl⟩ := (lower_eq ..).mp m
  exact h.push r _ (h.seed _ e)

theorem model {p : Problem α} (ok : check p (gather p) = true) :
    Models p (minimum p) := by
  constructor
  · intro x e
    exact (lower_eq ..).mpr ⟨_,e,.refl,rfl⟩
  · intro e m a v
    obtain ⟨x,t,r,rfl⟩ := (lower_eq ..).mp v
    exact (lower_eq ..).mpr ⟨x,t,r.next m,rfl⟩
  · intro g m a v
    obtain ⟨x,t,r,rfl⟩ := (lower_eq ..).mp v
    exact (allowed_eq ..).mp (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨x,t,rfl⟩)) g m r

theorem accepted (p : Problem α) :
    check p (gather p) = true ↔ ∃ s, Models p s := by
  refine ⟨fun h => ⟨_,model h⟩,?_⟩
  rintro ⟨s,h⟩
  apply List.all_eq_true.mpr
  intro t m
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
  exact (allowed_eq ..).mpr fun g u r => h.guard _ u _ (h.push r _ (h.seed _ e))

/-- The old finite bans embed without changing the set of solutions. -/
def ofSystem [DecidableEq α] (p : System α) : Problem α :=
  ⟨p.seeds,p.edges,p.bans.map fun x => (x.1,fun a => decide (a ≠ x.2))⟩

theorem embed [DecidableEq α] (p : System α) (s) :
    Models (ofSystem p) s ↔ UnionFlow.Models p s := by
  constructor
  · intro h
    exact ⟨h.seed,h.edge,fun x m v =>
      (of_decide_eq_true (h.guard _ (List.mem_map.mpr ⟨x,m,rfl⟩) x.2 v) : x.2 ≠ x.2) rfl⟩
  · intro h
    refine ⟨h.seed,h.step,?_⟩
    intro g m a v
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true fun eq => h.cap _ e (eq ▸ v)

end Fresh.Interval.UnionFlow.OpenFlow
