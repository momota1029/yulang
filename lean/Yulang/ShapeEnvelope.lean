import Std

/-!
# Excluding structural cuts with one model of the whole constraint graph

A colour is a private witness for a potential structure. It need not be a
type, and no value edge can be inferred from equality of colours. A read
has a slot equation only when its producer carries the required head.
-/
namespace Yulang.UnifiedInference.ShapeEnvelope

variable {P K H C : Type}

structure System (P K H : Type) where
  edge : P → P → Prop
  seed : P → H → Prop
  slot : P → K → P → Prop
  read : P → H → K → P → Prop

variable (s : System P K H)

/-- The model checks every possible edge once, including conditional
edges that could forward a witness. Missing slots impose no equation. -/
structure Model (C : Type) where
  colour : P → C
  head : C → H
  child : C → K → C
  edge : ∀ {a b}, s.edge a b → colour a = colour b
  seed : ∀ {a h}, s.seed a h → head (colour a) = h
  slot : ∀ {a k b}, s.slot a k b → child (colour a) k = colour b
  read : ∀ {a h k b}, s.read a h k b → head (colour a) = h → child (colour a) k = colour b

/-- An individual probe can drop any of the original edges. Slots need
not be present on both sides of a product. A read can wake another read. -/
inductive Same (keep : P → P → Prop) : P → P → Prop
  | refl (x) : Same keep x x
  | symm {x y} : Same keep x y → Same keep y x
  | trans {x y z} : Same keep x y → Same keep y z → Same keep x z
  | edge {x y} : s.edge x y → keep x y → Same keep x y
  | child {x y k u v} : Same keep x y → s.slot x k u → s.slot y k v → Same keep u v
  | read {x y z h k u v} : Same keep x y → Same keep x z →
      s.seed y h → s.slot z k u → s.read x h k v → Same keep u v

variable {s} (m : Model s C) {keep : P → P → Prop}

theorem same {a b} (eq : Same s keep a b) : m.colour a = m.colour b := by
  induction eq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | edge e _ => exact m.edge e
  | child _ u v ih => rw [← m.slot u, ← m.slot v, ih]
  | read _ _ seed slot read i j =>
    have found := m.read read (i ▸ m.seed seed)
    rw [← m.slot slot, ← found, j]

/-- Positive evidence can cross an omitted edge only in the direction
of supply. Observe it from several probes, without identifying their
private class representatives. -/
inductive Supply (s : System P K H) : P → H → Prop
  | seed {a h} : s.seed a h → Supply s a h
  | alias {a b h} {k : P → P → Prop} : Supply s a h → Same s k a b → Supply s b h
  | forward {a b h} : Supply s a h → s.edge a b → Supply s b h

theorem head {a h} (ev : Supply s a h) : m.head (m.colour a) = h := by
  induction ev with
  | seed fact => exact m.seed fact
  | alias _ eq ih => rwa [← same m eq]
  | forward _ edge ih => rwa [← m.edge edge]

include m in
theorem unique {a h j} (x : Supply s a h) (y : Supply s a j) : h = j :=
  (head m x).symm.trans (head m y)

theorem exclude {a} (bad : H → Prop) (clear : ¬bad (m.head (m.colour a))) :
    ¬∃ h, Supply s a h ∧ bad h := by
  rintro ⟨h, ev, hit⟩
  exact clear ((head m ev).symm ▸ hit)

/-- Compare the same path below two sources. Common labels have one
colour even when the two products have different widths. -/
inductive Path (s : System P K H) : P → List K → P → Prop
  | nil (x) : Path s x [] x
  | step {x k y ks z} : s.slot x k y → Path s y ks z → Path s x (k :: ks) z
  | alias {x y ks z} {keep : P → P → Prop} :
      Same s keep x y → Path s y ks z → Path s x ks z

theorem descend {x ks z} (p : Path s x ks z) :
    ks.foldl m.child (m.colour x) = m.colour z := by
  induction p with
  | nil => rfl
  | step e _ ih => rwa [List.foldl_cons, m.slot e]
  | alias eq _ ih => rwa [same m eq]

include m in
theorem below_join {x y t ks a b ha hb}
    (l : s.edge x t) (r : s.edge y t)
    (left : Path s x ks a) (right : Path s y ks b)
    (u : Supply s a ha) (v : Supply s b hb) : ha = hb := by
  rw [← head m u, ← head m v, ← descend m left, ← descend m right, m.edge l, m.edge r]

theorem path_length (rank : C → Nat)
    (lt : ∀ {x k y}, s.slot x k y → rank (m.colour y) < rank (m.colour x))
    {a ks b} (p : Path s a ks b) :
    rank (m.colour b) + ks.length ≤ rank (m.colour a) := by
  induction p with
  | nil => simp
  | step edge _ ih =>
    have h := lt edge
    rw [List.length_cons]
    omega
  | alias alias _ ih => rwa [same m alias]

/-- Finite models also exclude a recursive lower bound containing the
join itself. Rank decreases along each actual constructor child. -/
theorem acyclic (rank : C → Nat)
    (lt : ∀ {x k y}, s.slot x k y → rank (m.colour y) < rank (m.colour x))
    {x y z ks} (e : s.edge x z) (eq : Same s keep y z) (path : Path s x ks y) :
    ks = [] := by
  have h := path_length m rank lt path
  rw [m.edge e, same m eq] at h
  exact List.length_eq_zero_iff.mp (by omega)

/-- Trace a potential influence through a partial probe. A pending
read aliases its element by Same.read. An omitted ordinary equation
still permits forward flow. A deferred alternative need not have the
same colour as its receiver, but must end at an atom in the model. -/
inductive Route {s : System P K H} (openInput : P → Prop) (later : P → P → Prop) : P → Prop
  | input {x} : openInput x → Route (s := s) openInput later x
  | alias {x y} {k : P → P → Prop} :
      Route (s := s) openInput later x → Same s k x y → Route (s := s) openInput later y
  | flow {x y} : Route (s := s) openInput later x → s.edge x y → Route (s := s) openInput later y
  | deferred {x y} : Route (s := s) openInput later x → later x y → Route (s := s) openInput later y

variable {openInput : P → Prop} {later : P → P → Prop}

theorem origin (atomic : H → Prop)
    (endpoints : ∀ {x y}, later x y → atomic (m.head (m.colour y)))
    {t} (r : Route (s := s) openInput later t) (prod : ¬atomic (m.head (m.colour t))) :
    ∃ x, openInput x ∧ m.colour x = m.colour t := by
  induction r with
  | input h => exact ⟨_, h, rfl⟩
  | alias _ eq ih => rw [← same m eq] at prod ⊢; exact ih prod
  | flow _ e ih => rw [← m.edge e] at prod ⊢; exact ih prod
  | deferred _ e _ => exact False.elim (prod (endpoints e))

theorem disjoint_join (atomic : H → Prop)
    (endpoints : ∀ {x y}, later x y → atomic (m.head (m.colour y)))
    {u t h} (supplied : Supply s u h) (link : s.edge u t) (prod : ¬atomic h)
    (apart : ∀ x, openInput x → m.colour x ≠ m.colour t) :
    ¬Route (s := s) openInput later t := by
  intro r
  rw [← head m supplied, m.edge link] at prod
  obtain ⟨x, input, eq⟩ := origin m atomic endpoints r prod
  exact apart x input eq

/-- With no separated bounds, the equality probe can reject a scalar
through a deferred alternative only if that alternative actually has a
structured producer. This statement permits arbitrary demand paths. -/
theorem no_mixed (producer : P → Prop) (none : ∀ {a b}, later a b → ¬producer a)
    (demand : P → Prop) (lower : P → Prop) (path : P → P → Prop) :
    ¬∃ x y z, later x y ∧ producer x ∧ demand y ∧ path z y ∧ lower z := by
  rintro ⟨_, _, _, edge, supplied, _⟩
  exact none edge supplied

end Yulang.UnifiedInference.ShapeEnvelope
