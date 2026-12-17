import Yulang.BoundaryShape
import Yulang.PackedReach

/-!
# One reachability problem for the two polarities and predecessor searches

A product lower bound is visible at a positive leaf through an arbitrary
path of predecessor edges. That path is *not* an interface path by itself.
In particular, seeing a producer during the search never opens its arrow.
The reference relation below quantifies over each such path independently.
The optimizer turns these paths into shared visits in a third mode.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure

abbrev Position := BoundaryShape.Position
open BoundaryShape (InterfaceEdge)

inductive Shape where
  | atom
  | arrow (input output row : Nat)
  | child (index : Nat)
  | product (all exposed : List Nat)
  deriving Repr, DecidableEq

structure Port where
  shape : Shape
  before : List Nat := []
  bounds : List Nat := []
  representative : Option Nat := none
  deriving Repr

abbrev Layout := Array Port

def read (g : Layout) (i : Nat) := g[i]?.getD ⟨.atom,[],[],none⟩

def sources (g : Layout) : Graph := g.map Port.before

def root (g : Layout) (i : Nat) := (read g i).representative.getD i

def direct (a : Shape) (pos : Bool) : List Position :=
  match a with
  | .atom => []
  | .arrow i o _ => [(i, !pos), (o, pos)]
  | .child i => [(i, pos)]
  | .product fields exposed => (if pos then fields else exposed).map (·, pos)

def start (g : Layout) (x : Position) :=
  x.2 = true ∧ (read g x.1).shape = .atom

/-- The original rule, with an independent search for every positive leaf. -/
def Edge (g : Layout) (x y : Position) : Prop :=
  x.1 < g.size ∧
  (y ∈ direct (read g x.1).shape x.2 ∨
    start g x ∧ y.2 = true ∧ ∃ i, Path (sources g) (root g x.1) i ∧ y.1 ∈ (read g i).bounds)

abbrev Visible (g : Layout) := BoundaryShape.Path (Edge g)

inductive Site where
  | inspect (p : Position)
  | follow (i : Nat)
  deriving Repr, DecidableEq

def key : Site → Nat
  | .inspect (i, true) => 3*i
  | .inspect (i, false) => 3*i + 1
  | .follow i => 3*i + 2

def unpack (k : Nat) : Site :=
  if k%3 = 2 then .follow (k/3) else .inspect (k/3,k%3 == 0)

@[simp] theorem unpack_key (s : Site) : unpack (key s) = s := by
  rcases s with ⟨⟨i,_|_⟩⟩|i <;> simp [key,unpack] <;> omega

@[simp] theorem key_unpack (k : Nat) : key (unpack k) = k := by
  unfold unpack
  split
  · simp [key]; omega
  · by_cases h : k % 3 = 0
    · simp [h,key]; omega
    · have q : (k % 3 == 0) = false := by simp [h]
      rw [q]; simp [key]; omega

def index : Site → Nat
  | .inspect x => x.1
  | .follow i => i

@[simp] theorem key_lt (s : Site) (n : Nat) : key s < 3*n ↔ index s < n := by
  rcases s with ⟨⟨i,_|_⟩⟩|i <;> simp [key,index] <;> omega

def work (g : Layout) : Site → List Site
  | .inspect x =>
    (direct (read g x.1).shape x.2).map .inspect ++
    if x.2 && (read g x.1).shape == .atom then [.follow (root g x.1)] else []
  | .follow i => (read g i).before.map .follow ++ (read g i).bounds.map fun j => .inspect (j, true)

def expanded (g : Layout) : Graph := Array.ofFn fun k : Fin (3*g.size) =>
    (work g (unpack k)).map key

@[simp] theorem size (g : Layout) : (expanded g).size = 3*g.size := by simp [expanded]

theorem succ (g : Layout) (s : Site) (k : Nat) :
    k ∈ next (expanded g) (key s) ↔ index s < g.size ∧ unpack k ∈ work g s := by
  by_cases h : index s < g.size
  · have l := (key_lt s g.size).mpr h
    simp [next,expanded,h,l]
    exact ⟨fun ⟨a,h,r⟩ => by subst k; simp [h], fun w => ⟨_,w, key_unpack _⟩⟩
  · have l := Nat.le_of_not_gt (mt (key_lt s g.size).mp h)
    simp [h,next]

def Valid (g : Layout) :=
  ∀ ⦃s t : Site⦄, index s < g.size → t ∈ work g s → index t < g.size

variable {g : Layout} {u : Position} {i j : Nat}

theorem expanded_bounded (ok : Valid g) : Bounded (expanded g) := by
  intro a b h
  have visit := (succ g (unpack a) b).mp (by simpa using h)
  rw [size,← key_unpack b,key_lt]
  exact ok visit.1 visit.2

theorem next_before (g : Layout) (i : Nat) :
    next (sources g) i = (read g i).before := by
  simp only [next,sources,Array.getElem?_map,read]
  cases g[i]? <;> rfl

theorem before_bound (ok : Valid g) : Bounded (sources g) := by
  intro i j h
  have hi := source_lt h
  simp [sources] at hi ⊢
  apply ok (s := .follow i) (t := .follow j) hi
  simpa [next_before,work] using h

theorem source_start (ok : Valid g) {x : Position}
    (lt : x.1 < g.size) (h : start g x) : root g x.1 < (sources g).size := by
  simp [sources]
  apply ok (s := .inspect x) (t := .follow (root g x.1)) lt
  simp [work,h.1,h.2]

theorem reach {s t : Site} (h : index s < g.size) (e : t ∈ work g s)
    (path : Path (expanded g) (key (.inspect u)) (key s)) :
    Path (expanded g) (key (.inspect u)) (key t) :=
  .step path ((succ _ _ _).mpr ⟨h,by simpa using e⟩)

theorem follow {x : Position} (ok : Valid g) (lt : x.1 < g.size)
    (h : start g x) (p : Path (expanded g) (key (.inspect u)) (key (.inspect x)))
    (path : Path (sources g) (root g x.1) i) :
    Path (expanded g) (key (.inspect u)) (key (.follow i)) := by
  induction path with
  | start =>
    apply reach (s := .inspect x) lt _ p
    simp [work,h.1,h.2]
  | step before edge ih =>
    apply reach _ _ ih
    · simpa [index,sources] using before.lt (before_bound ok) (source_start ok lt h)
    · simpa [work,next_before] using edge

theorem complete (ok : Valid g) {x : Position} (v : Visible g u x) :
    Path (expanded g) (key (.inspect u)) (key (.inspect x)) := by
  induction v with
  | start => exact .start
  | @step x y _ e ih =>
    rcases e with ⟨lt,d|⟨h,b,j,p,r⟩⟩
    · apply reach (s := .inspect x) lt _ ih
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y,d,rfl⟩)
    · apply reach _ _ (follow ok lt h ih p)
      · simpa [sources,index] using p.lt (before_bound ok) (source_start ok lt h)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨y.1,r,by simp [← b]⟩)

/-- The witness for a shared predecessor visit remembers *some* leaf
where it was started. Interleaving searches cannot mix two origins. -/
def Meaning (g : Layout) (u : Position) : Site → Prop
  | .inspect x => Visible g u x
  | .follow i => ∃ x, Visible g u x ∧ x.1 < g.size ∧ start g x ∧
      Path (sources g) (root g x.1) i

theorem preserve {s t : Site} (h : Meaning g u s)
    (lt : index s < g.size) (edge : t ∈ work g s) : Meaning g u t := by
  rcases s with x|i
  · simp only [work,List.mem_append] at edge
    rcases edge with d | init
    · obtain ⟨y,w,rfl⟩ := List.mem_map.mp d
      exact BoundaryShape.Path.step h ⟨lt,.inl w⟩
    · split at init
      next test =>
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        cases List.mem_singleton.mp init
        exact ⟨x,h,lt,test,.start⟩
      next => cases init
  · obtain ⟨x,h,b,a,p⟩ := h
    rcases List.mem_append.mp edge with before|done
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp before
      exact ⟨x,h,b,a,p.step (by rwa [next_before])⟩
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp done
      exact BoundaryShape.Path.step h ⟨b,.inr ⟨a,rfl,i,p,mem⟩⟩

theorem sound (p : Path (expanded g) (key (.inspect u)) i) :
    Meaning g u (unpack i) := by
  induction p with
  | start => rw [unpack_key]; exact BoundaryShape.Path.start
  | @step j k _ e ih =>
    obtain ⟨lt,mem⟩ := (succ g (unpack j) k).mp (by simpa using e)
    exact preserve ih lt mem

theorem visible_iff (ok : Valid g) (x : Position) :
    Path (expanded g) (key (.inspect u)) (key (.inspect x)) ↔ Visible g u x :=
  ⟨fun p => by simpa only [unpack_key,Meaning] using sound p, complete ok⟩

/-- The older independent interface check expects every positive leaf
to name the bounds of *all* its sources. Produce that data from the
raw table for the comparison only. No transitive list is needed at runtime. -/
def inherited (g : Layout) (i : Nat) :=
  (reachable (sources g) (root g i)).toList.flatMap fun j => (read g j).bounds

theorem inherited_iff (g : Layout) (i j : Nat) :
    j ∈ inherited g i ↔ ∃ k, Path (sources g) (root g i) k ∧ j ∈ (read g k).bounds := by
  simp [inherited,mem_reachable]

def resolved (g : Layout) (i : Nat) : BoundaryShape.Port :=
  match (read g i).shape with
  | .atom => (none,none,[],[],inherited g i)
  | .arrow i o r => (some (i,o,r),none,[],[],[])
  | .child j => (none,none,[],[j],[])
  | .product fields exposed => (none,some fields,exposed,[],[])

def reference (g : Layout) := List.ofFn fun i : Fin g.size => resolved g i

theorem edge_iff (g : Layout) (x y : Position) :
    InterfaceEdge (reference g) x y ↔ Edge g x y := by
  have at_i : (reference g)[x.1]? =
      if x.1 < g.size then some (resolved g x.1) else none := by
    simp [reference,List.getElem?_ofFn]
  unfold InterfaceEdge
  rw [at_i]
  unfold Edge start
  by_cases lt : x.1 < g.size
  · cases e : (read g x.1).shape <;>
      simp [resolved,e,direct,lt,inherited_iff,Prod.ext_iff] <;> grind
  · simp [lt]

theorem interface_iff (ok : Valid g) (x y : Position) :
    Path (expanded g) (key (.inspect x)) (key (.inspect y)) ↔
         BoundaryShape.Path (InterfaceEdge (reference g)) x y := by
  rw [visible_iff ok]
  have same : InterfaceEdge (reference g) = Edge g := by
    funext a b
    exact propext (edge_iff _ _ _)
  rw [same]

end Yulang.UnifiedInference.SccProjection.Exposure
