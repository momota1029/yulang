import Fresh.UnionMono

/-! Numeric precision is resolved before ordinary interval checking.
    A label is a lower bound on precision, so no operand is forced to
    acquire the representation of a wider sibling. -/
namespace Fresh.Interval.UnionFlow.Precision

abbrev Rank := Fin 3
abbrev Assignment := Nat → Rank

def rank : Base → Rank
  | .rat => 1
  | .float => 2
  | _ => 0

/-- The base graph already contains the result seed of each operator,
    including rat for integer division. Bans are checked after selection. -/
def Fits (g : Graph) (s : Assignment) : Prop :=
  (∀ x ∈ g.seeds, rank x.2 ≤ s x.1) ∧
  (∀ e ∈ g.edges, s e.1 ≤ s e.2)

def Least (g : Graph) (s : Assignment) :=
  Fits g s ∧ ∀ t, Fits g t → ∀ i, s i ≤ t i

def scan (g : Graph) := gather [.rat,.float] g.edges g.seeds

def get (t : Rows Base) : Assignment := fun i =>
  if t.read .float i then 2 else if t.read .rat i then 1 else 0

def solve (g : Graph) := get (scan g)

theorem read (g : Graph) (a i) (h : a ∈ [Base.rat,.float]) :
    (scan g).read a i ↔ ∃ j, (j,a) ∈ g.seeds ∧ Components.Path g.edges j i := by
  rw [scan,read_gather h]
  exact low_eq g i a

theorem lower (g : Graph) (i j a) (m : (j,a) ∈ g.seeds) (p : Components.Path g.edges j i) :
    rank a ≤ solve g i := by
  unfold solve get
  cases a with
  | float => simp only [(read g .float i (by decide)).mpr ⟨j,m,p⟩, ↓reduceIte]; decide
  | rat =>
    simp only [(read g .rat i (by decide)).mpr ⟨j,m,p⟩, ↓reduceIte]
    split <;> decide
  | _ => exact Fin.zero_le _

theorem upper (g : Graph) (i : Nat) (k : Rank)
    (h : ∀ j a, (j,a) ∈ g.seeds → Components.Path g.edges j i → rank a ≤ k) :
    solve g i ≤ k := by
  unfold solve get
  split
  · rename_i hit
    obtain ⟨j,m,p⟩ := (read g .float i (by decide)).mp hit
    exact h j .float m p
  · split
    · rename_i hit
      obtain ⟨j,m,p⟩ := (read g .rat i (by decide)).mp hit
      exact h j .rat m p
    · exact Fin.zero_le _

theorem least (g : Graph) : Least g (solve g) := by
  refine ⟨⟨fun x m => lower g _ _ _ m .refl,?_⟩,?_⟩
  · exact fun e m => upper g _ _ fun j a h p => lower g _ j a h (p.next m)
  · intro t ht i
    apply upper
    intro j a m p
    induction p with
    | refl => exact ht.1 _ m
    | next _ e ih => exact Fin.le_trans ih (ht.2 _ e)

theorem unique {g : Graph} {s t} (hs : Least g s) (ht : Least g t) : s = t :=
  funext fun i => Fin.le_antisymm (hs.2 t ht.1 i) (ht.2 s hs.1 i)

theorem order_independent {g h : Graph} (seeds : ∀ x, x ∈ g.seeds ↔ x ∈ h.seeds)
    (edges : ∀ e, e ∈ g.edges ↔ e ∈ h.edges) : solve g = solve h := by
  have same : Fits g = Fits h := by funext s; simp only [Fits,seeds,edges]
  exact unique (least g) (by rw [Least,same]; exact least h)

theorem bound (g : Graph) : pops (scan g).sets ≤ 2 * (g.seeds.length + g.edges.length) :=
  rows_bound [Base.rat,.float] g.edges g.seeds

def higher (a b : Rank) := if a ≤ b then b else a

theorem higher_le : ∀ a b c : Rank, higher a b ≤ c ↔ a ≤ c ∧ b ≤ c := by decide

def promote (r : Rank) (k : Number.Arithmetic) (original : Op) : Op :=
  if r = 2 then .real k else if r = 1 then .rational k else original

def choose (r : Rank) : Op → Op
  | .add => promote r .add .add
  | .sub => promote r .sub .sub
  | .mul => promote r .mul .mul
  | .div => promote r .div .div
  | .eq => promote r .eq .eq
  | .less => promote r .less .less
  | .greater => promote r .greater .greater
  | op => op

theorem choice (op : Op) (h : op.input = .int) (a b : Rank) :
    let picked := choose (higher a b) op
    rank picked.input = higher a b ∧
    rank picked.output = (if op.output = .bool then 0 else higher (rank op.output) (higher a b)) := by
  have all : ∀ r : Rank, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  have r := all (higher a b)
  dsimp only
  rcases r with r|r|r <;> rw [r] <;> cases op <;> first | contradiction | decide

def rewrite (s : Assignment) : Expr → Expr
  | .bind i a b => .bind i (rewrite s a) (rewrite s b)
  | .binary x op a b => .binary x (choose (higher (s a.slot) (s b.slot)) op) (rewrite s a) (rewrite s b)
  | .branch x c a b => .branch x (rewrite s c) (rewrite s a) (rewrite s b)
  | .call i f a => .call i f (rewrite s a)
  | .index i r a => .index i r (rewrite s a)
  | .ascribe i ks a => .ascribe i ks (rewrite s a)
  | .display i a => .display i (rewrite s a)
  | .abort i a => .abort i (rewrite s a)
  | .cover i us a => .cover i us (rewrite s a)
  | e => e

@[simp] theorem slot (s e) : (rewrite s e).slot = e.slot := by induction e <;> simp_all [rewrite,Expr.slot]
@[simp] theorem targets (s e) : (rewrite s e).targets = e.targets := by
  induction e <;> simp_all [rewrite,Expr.targets]
@[simp] theorem size (s e) : (rewrite s e).nodes = e.nodes := by
  induction e <;> simp_all [rewrite,Expr.nodes]

/-- Additional forward edges transmit precision only. Comparing two
    numbers has no influence on the precision of a Boolean result. -/
def links : Expr → Components.Graph → Components.Graph
  | .bind _ a b, g => links a (links b g)
  | .binary x op a b, g => links a (links b
      (if op.input = .int ∧ op.output ≠ .bool then (a.slot,x)::(b.slot,x)::g else g))
  | .branch _ c a b, g => links c (links a (links b g))
  | .call _ _ a, g | .index _ _ a, g | .ascribe _ _ a, g | .display _ a, g
  | .abort _ a, g | .cover _ _ a, g => links a g
  | _, g => g

theorem links_bound (e g) : (links e g).length ≤ g.length + 2 * e.nodes := by
  induction e generalizing g with
  | bind _ a b ia ib =>
    rw [links,Expr.nodes]
    have := ia (links b g)
    have := ib g
    omega
  | binary x op a b ia ib =>
    rw [links,Expr.nodes]
    split
    · have := ia (links b ((a.slot,x)::(b.slot,x)::g))
      have h := ib ((a.slot,x)::(b.slot,x)::g)
      simp only [List.length_cons] at h
      omega
    · have := ia (links b g)
      have := ib g
      omega
  | branch _ c a b ic ia ib =>
    rw [links,Expr.nodes]
    have := ic (links a (links b g))
    have := ia (links b g)
    have := ib g
    omega
  | _ => simp only [links,Expr.nodes]; first | omega | (apply Nat.le_trans (by solve | apply_assumption); omega)

def extra (d : Defs) : List Nat → Components.Graph → Components.Graph
  | [], g => g
  | i::is, g => links (d i).body (extra d is g)

def graph (d : Defs) (ids : List Nat) (prev : Bank) : Graph :=
  let g := system d ids prev
  { g with edges := extra d ids g.edges }

theorem work (d ids prev) : pops (scan (graph d ids prev)).sets ≤ 28 * volume d ids := by
  have extra_bound (is g) : (extra d is g).length ≤ g.length + 2 * volume d is := by
    induction is with
    | nil => simp [extra,volume]
    | cons i is ih =>
      rw [extra,show volume d (i::is) = (d i).body.nodes + volume d is from List.sum_cons]
      have := links_bound (d i).body (extra d is g)
      omega
  apply Nat.le_trans (bound _)
  have original : weight (system d ids prev) ≤ 12 * volume d ids := weight_group ..
  have := extra_bound ids (system d ids prev).edges
  unfold weight at original
  dsimp only [graph]
  omega

end Fresh.Interval.UnionFlow.Precision
