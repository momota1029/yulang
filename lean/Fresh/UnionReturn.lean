import Fresh.UnionTailProgram

/-! One scalar input, multiple output intervals. Parameter numbers belong
    to the declaration. Slot zero is the scalar, or the private dummy bit
    passed to nullary arms. All other slots stand for type parameters. -/
namespace Fresh.Interval.UnionFlow.Returns
open Components (Path)

abbrev Row := Nat → Ty Base

/-- Recover one assignment for all projections, even for a call with
    no normal return. A witness is the least closure of the argument
    together with all original seeds. -/
theorem simultaneous {p : Graph} (ok : valid p = true) (i : Nat)
    (outs : Nat → Nat) {ports : List Nat} (head : 0 ∈ ports) (a : Ty Base) (r : Row) :
    (∀ j ∈ ports, (project p i (outs j)).Offers a (r j)) ↔
    ∃ s, Models p s ∧ Sub a (s i) ∧ ∀ j ∈ ports, Sub (s (outs j)) (r j) := by
  constructor
  · intro h
    let s : Env Base := fun x k => minimum p x k ∨ (a k ∧ Path p.edges i x)
    have base := model ok
    refine ⟨s,⟨fun _ m => .inl (base.seed _ m),?_,?_⟩,fun _ v => .inr ⟨v,.refl⟩,?_⟩
    · rintro e m k (v|⟨v,path⟩)
      · exact .inl (base.step _ m k v)
      · exact .inr ⟨v,path.next m⟩
    · rintro ⟨x,k⟩ m (v|⟨v,path⟩)
      · exact base.cap _ m v
      · exact (high_eq ..).mp ((h 0 head).1 k v) x m path
    · rintro j m k (v|⟨v,path⟩)
      · exact (h j m).2.1 k v
      · exact (h j m).2.2 ((copy_eq ..).mpr path) k v
  · rintro ⟨s,sol,arg,out⟩ j m
    exact (principal ok ..).mpr ⟨s,sol,arg,out j m⟩

inductive Kind where
  | scalar
  | named (owner : Nat)
  deriving DecidableEq, Repr

/-- Resolved arity and tag-to-parameter layout. A zero denotes no
    payload. Positive numbers index parameters starting at one. -/
structure Layout where
  arity : Nat
  fields : Array Nat
  deriving Repr

abbrev Catalog := Nat → Layout

def ports (ds : Catalog) : Kind → List Nat
  | .scalar => [0]
  | .named o => List.range ((ds o).arity+1)

theorem zero_mem (ds k) : 0 ∈ ports ds k := by cases k <;> simp [ports]

def Layout.field (d : Layout) (tag : Nat) : Option Nat :=
  d.fields[tag]?.filter fun j => decide (j ≤ d.arity)

theorem field_mem {ds : Catalog} {o tag j} (h : (ds o).field tag = some j) :
    j ∈ ports ds (.named o) := by
  simp only [Layout.field,Option.filter_eq_some_iff,decide_eq_true_eq] at h
  exact List.mem_range.mpr (Nat.lt_succ_of_le h.2)

structure Place where
  kind : Kind
  first : Nat
  deriving DecidableEq, Repr

def Place.atPort (x : Place) (j : Nat) := x.first + j
def Place.row (x : Place) (s : Env Base) : Row := fun j => s (x.atPort j)
def Place.scalar (i : Nat) : Place := ⟨.scalar,i⟩

abbrev Uses := Kind → Nat → Accept
abbrev Tables := Kind → Nat → Table

def call (ds : Catalog) (u : Uses) (i : Nat) (k : Kind) (a : Ty Base) (r : Row) :=
  ∀ j ∈ ports ds k, u k j i a (r j)

def hooks (t : Tables) (s : Env Base) : Uses := fun k j => accepts (t k j) s

def requestAll (ds : Catalog) (t : Tables) (i a : Nat) (r : Place) (g : Graph) :=
  (ports ds r.kind).foldr (fun j => request (t r.kind j i) a (r.atPort j)) g

theorem requestAll_eq (ds t i a r g s) :
    Models (requestAll ds t i a r g) s ↔
    call ds (hooks t s) i r.kind (s a) (r.row s) ∧ Models g s := by
  unfold requestAll call
  generalize ports ds r.kind = js
  induction js with
  | nil => simp
  | cons => simp only [List.foldr_cons,request_eq,List.forall_mem_cons, *,hooks,Place.row,and_assoc]

def connect (ds : Catalog) (x y : Place) (g : Graph) :=
  if x.kind = y.kind then
    (ports ds y.kind).foldr (fun j => edge (x.atPort j) (y.atPort j)) g
  else invalid g

def Fits (ds : Catalog) (s : Env Base) (x y : Place) :=
  x.kind = y.kind ∧ ∀ j ∈ ports ds y.kind, Sub (x.row s j) (y.row s j)

theorem connect_eq (ds x y g s) :
    Models (connect ds x y g) s ↔ Fits ds s x y ∧ Models g s := by
  unfold connect Fits
  split
  next eq =>
    simp only [eq,true_and]
    generalize ports ds y.kind = js
    induction js with
    | nil => simp
    | cons => simp only [List.foldr_cons,edge_eq,List.forall_mem_cons, *,Place.row,and_assoc]
  next ne => simp [ne,impossible]

end Fresh.Interval.UnionFlow.Returns
