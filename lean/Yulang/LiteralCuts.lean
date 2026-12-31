import Yulang.ShapeEnvelope

/-!
# Simultaneous comparisons of literal alternatives

Facts from different cuts of the same system may meet at a common
element. A family can be sent through an atomic delayed edge. An
alternative that is still visible *inside* a product or an option must
be treated separately, even when its family agrees with every other one.
-/
namespace Yulang.UnifiedInference.LiteralCuts

open ShapeEnvelope

variable {P K H C F : Type} {s : System P K H}

/-- Forwarding propagates positive evidence, including along omitted
edges and to the corresponding field of another occurrence. It never
infers the presence of the field itself. -/
inductive Forward (s : System P K H) (family : H → F) (late : P → P → Prop) : P → F → Prop
  | seed {x h} : Supply s x h → Forward s family late x (family h)
  | edge {x y f} : Forward s family late x f → s.edge x y → Forward s family late y f
  | lateEdge {x y f} : Forward s family late x f → late x y → Forward s family late y f
  | relay {x y a b ks f} {keep : P → P → Prop} :
      Same s keep x y → Path s x ks a → Path s y ks b →
      Forward s family late a f → Forward s family late b f

variable (m : Model s C) {family : H → F} {late : P → P → Prop}

theorem family_at
    (atoms : ∀ {x y}, late x y → family (m.head (m.colour x)) = family (m.head (m.colour y)))
    {a f} (ev : Forward s family late a f) : family (m.head (m.colour a)) = f := by
  induction ev with
  | seed u => rw [head m u]
  | edge _ e ih => rwa [← m.edge e]
  | lateEdge _ e ih => rwa [← atoms e]
  | relay eq p q _ ih => rwa [← descend m q, ← same m eq, descend m p]

/-- A certificate for a necessary separation. A path comparison can
itself request a separation many levels down. 'mark' is a distinct
case, since a correlated field can have otherwise compatible bounds. -/
inductive Split (s : System P K H) (family : H → F) (late : P → P → Prop)
    (branch child : P → Prop) : P → P → Prop
  | incompatible {a b i j} :
      Forward s family late a i → Forward s family late b j → i ≠ j →
      Split s family late branch child a b
  | headConflict {a b i j} :
      Supply s a i → Supply s b j → i ≠ j → Split s family late branch child a b
  | occurs {a b ks} :
      Path s a ks b → ks ≠ [] → Split s family late branch child a b
  | mark {a b} : branch a → child b → Split s family late branch child a b
  | compare {a b u v ks} :
      Path s a ks u → Path s b ks v → Split s family late branch child u v →
      Split s family late branch child a b

/-- A cut may return to an unstructured target without descending at
all. In that case the original source is unstructured in the cut too.
This extra alternative is independent of the family comparison. -/
theorem empty_path {a b ks} (path : Path s a ks b) (eq : m.colour a = m.colour b)
    (rank : C → Nat)
    (lt : ∀ {x k y}, s.slot x k y → rank (m.colour y) < rank (m.colour x)) :
    ks = [] := by
  have bound := path_length m rank lt path
  rw [eq] at bound
  exact List.length_eq_zero_iff.mp (by omega)

variable {branch child : P → Prop}

theorem no_split
    (atoms : ∀ {x y}, late x y → family (m.head (m.colour x)) = family (m.head (m.colour y)))
    (rank : C → Nat)
    (lt : ∀ {x k y}, s.slot x k y → rank (m.colour y) < rank (m.colour x))
    (disjoint : ∀ {x y}, branch x → child y → m.colour x ≠ m.colour y)
    {a b} (reason : Split s family late branch child a b) :
    m.colour a ≠ m.colour b := by
  induction reason with
  | incompatible u v ne =>
    intro eq
    apply ne
    rw [← family_at m atoms u, ← family_at m atoms v, eq]
  | headConflict u v ne =>
    intro eq
    apply ne
    rw [← head m u, ← head m v, eq]
  | occurs p ne => exact fun eq => ne (empty_path m p eq rank lt)
  | mark x y => exact disjoint x y
  | compare p q _ ih =>
    intro eq
    apply ih
    rw [← descend m p, ← descend m q, eq]

/-- All pairs at a shared element use one test of disjointness. -/
theorem group
    (atoms : ∀ {x y}, late x y → family (m.head (m.colour x)) = family (m.head (m.colour y)))
    (rank : C → Nat)
    (lt : ∀ {x k y}, s.slot x k y → rank (m.colour y) < rank (m.colour x))
    (disjoint : ∀ {x y}, branch x → child y → m.colour x ≠ m.colour y)
    {xs : List P} {t : P} (inflow : ∀ x ∈ xs, m.colour x = m.colour t) :
    ∀ x ∈ xs, ∀ y ∈ xs, ¬Split s family late branch child x y := by
  intro x hx y hy reason
  exact no_split m atoms rank lt disjoint reason ((inflow x hx).trans (inflow y hy).symm)

end Yulang.UnifiedInference.LiteralCuts
