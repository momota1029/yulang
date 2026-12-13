import Fresh.UnionReach

/-! Intervals over unions of disjoint atoms. The empty union is never.
    The alphabet is a parameter. Generalizing a unary definition keeps
    a dependency between its endpoints, not just two independent sets. -/
namespace Fresh.Interval.UnionFlow
open Components

abbrev Ty (α : Type) := α → Prop
abbrev Env (α : Type) := Nat → Ty α
def Sub {α} (a b : Ty α) := ∀ k, a k → b k
def never {α} : Ty α := fun _ => False
def join {α} (a b : Ty α) : Ty α := fun k => a k ∨ b k

theorem join_never {α} (a : Ty α) : join a never = a := by funext k; simp [join,never]

structure System (α : Type) where
  seeds : List (Nat × α) := []
  edges : Graph := []
  bans : List (Nat × α) := []

structure Scheme (α : Type) where
  lower : α → Bool
  upper : α → Bool
  copy : Bool

variable {α : Type} {s : Env α} {p : System α} {i j : Nat} {a : α}

structure Models (p : System α) (s : Env α) : Prop where
  seed : ∀ x ∈ p.seeds, s x.1 x.2
  step : ∀ e ∈ p.edges, Sub (s e.1) (s e.2)
  cap : ∀ x ∈ p.bans, ¬s x.1 x.2

theorem Models.push (h : Models p s) (r : Path p.edges i j) : Sub (s i) (s j) := by
  intro a v
  induction r with
  | refl => exact v
  | next _ e ih => exact h.step _ e a ih

def reverse (g : Graph) := g.map Prod.swap

theorem reversed (g i j) : Path (reverse g) i j ↔ Path g j i := by
  have rev (g i j) (h : Path g i j) : Path (reverse g) j i := by
    induction h with
    | refl => exact .refl
    | next _ e ih => exact (Path.next .refl (List.mem_map.mpr ⟨_,e,rfl⟩)).trans ih
  exact ⟨fun h => by simpa [reverse,List.map_map,Function.comp_def] using rev _ _ _ h,rev _ _ _⟩

variable [DecidableEq α]

def sources (xs : List (Nat × α)) (a : α) := (xs.filter (fun x => decide (x.2 = a))).map Prod.fst

def low (p : System α) (i : Nat) (a : α) := decide (i ∈ reach p.edges (sources p.seeds a))

def high (p : System α) (i : Nat) (a : α) :=
  decide (i ∉ reach (reverse p.edges) (sources p.bans a))

theorem low_eq (p : System α) (i a) : low p i a = true ↔
    ∃ j, (j,a) ∈ p.seeds ∧ Path p.edges j i := by
  rw [low,decide_eq_true_eq,path]
  simp [sources]

theorem high_eq (p : System α) (i a) : high p i a = true ↔
    ∀ j, (j,a) ∈ p.bans → ¬Path p.edges i j := by
  rw [high,decide_eq_true_eq,not_congr (path ..)]
  simp [sources,reversed]

def valid (p : System α) := p.bans.all fun (i,a) => !low p i a
def minimum (p : System α) : Env α := fun i a => low p i a = true

theorem least_value (h : Models p s) (i) : Sub (minimum p i) (s i) := by
  intro a m
  obtain ⟨j,e,r⟩ := (low_eq ..).mp m
  exact h.push r _ (h.seed _ e)

theorem model (h : valid p = true) : Models p (minimum p) := by
  constructor
  · intro x e
    exact (low_eq ..).mpr ⟨_,e,.refl⟩
  · intro e m a v
    obtain ⟨i,t,r⟩ := (low_eq ..).mp v
    exact (low_eq ..).mpr ⟨i,t,r.next m⟩
  · simpa [minimum,valid,List.all_eq_true] using h

theorem accepted (p : System α) : valid p = true ↔ ∃ s, Models p s := by
  refine ⟨fun h => ⟨_,model h⟩,?_⟩
  rintro ⟨s,h⟩
  apply List.all_eq_true.mpr
  rintro ⟨i,a⟩ m
  have no : ¬ low p i a = true := fun v => h.cap _ m (least_value h _ _ v)
  simp [no]

def project (p : System α) (i j : Nat) : Scheme α :=
  ⟨low p j,high p i,decide (j ∈ reach p.edges [i])⟩

def Scheme.Offers (q : Scheme α) (arg out : Ty α) :=
  (∀ a, arg a → q.upper a = true) ∧
  (∀ a, q.lower a = true → out a) ∧
  (q.copy = true → Sub arg out)

def Instance (p : System α) (i j : Nat) (arg out : Ty α) :=
  ∃ s, Models p s ∧ Sub arg (s i) ∧ Sub (s j) out

theorem copy_eq (p : System α) (i j) :
    (project p i j).copy = true ↔ Path p.edges i j := by simp [project,path]

theorem principal (ok : valid p = true) (i j) (arg out : Ty α) :
    (project p i j).Offers arg out ↔ Instance p i j arg out := by
  constructor
  · rintro ⟨hi,lo,flow⟩
    let s : Env α := fun x a => minimum p x a ∨ (arg a ∧ Path p.edges i x)
    have base := model ok
    refine ⟨s,⟨fun _ h => .inl (base.seed _ h),?_,?_⟩,fun _ h => .inr ⟨h,.refl⟩,?_⟩
    · rintro e m a (v|⟨v,r⟩)
      · exact .inl (base.step _ m a v)
      · exact .inr ⟨v,r.next m⟩
    · rintro ⟨k,a⟩ m (v|⟨v,r⟩)
      · exact base.cap _ m v
      · exact (high_eq ..).mp (hi a v) k m r
    · rintro a (v|⟨v,r⟩)
      · exact lo a v
      · exact flow ((copy_eq ..).mpr r) a v
  · rintro ⟨s,h,incl,res⟩
    refine ⟨fun a v => (high_eq ..).mpr fun k m r => h.cap _ m (h.push r a (incl a v)),
      fun a v => res a (least_value h _ _ v),fun r a v =>
        res a (h.push ((copy_eq ..).mp r) a (incl a v))⟩

end Fresh.Interval.UnionFlow
