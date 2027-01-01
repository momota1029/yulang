import Std

/-!
# Sharing the upstream walk of unresolved unary operators

Edges point from a user to its suppliers. Liveness is fixed throughout
grouping. A role is part of a visit key, but equality is on carriers
alone. Distinct roles may use the very same carrier. No assumption on
cycles, finiteness or traversal order is needed for the closure results.
-/
namespace Yulang.UnifiedInference.OperatorSharing

variable {V R : Type}

abbrev Edges (V : Type) := V → V → Prop
abbrev Roots (R V : Type) := R → V → Prop
abbrev Owners (R V : Type) := R → V → Option V

def plus (e d : Edges V) : Edges V := fun u v => e u v ∨ d u v

inductive Path (live : V → Prop) (e : Edges V) : V → V → Prop
  | start {x} : live x → Path live e x x
  | step {x u v} : Path live e x u → e u v → live v → Path live e x v

inductive Eqv (pairs : Edges V) : V → V → Prop
  | link {x y} : pairs x y → Eqv pairs x y
  | refl (x) : Eqv pairs x x
  | symm {x y} : Eqv pairs x y → Eqv pairs y x
  | trans {x y z} : Eqv pairs x y → Eqv pairs y z → Eqv pairs x z

variable {live : V → Prop} {e d p q : Edges V} {roots : Roots R V}
  {table : Owners R V} {x y z : V}

theorem Path.last (h : Path live e x y) : live y := by
  cases h with
  | start hx => exact hx
  | step _ _ hy => exact hy

theorem Path.first (h : Path live e x y) : live x := by
  induction h with
  | start hx => exact hx
  | step _ _ _ ih => exact ih

theorem Path.trans (h : Path live e x y) (g : Path live e y z) : Path live e x z := by
  induction g with
  | start => exact h
  | step _ edge hv ih => exact .step ih edge hv

theorem Eqv.lift (h : Eqv p x y) (send : ∀ a b, p a b → Eqv q a b) : Eqv q x y := by
  induction h with
  | link edge => exact send _ _ edge
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def Reaches (live : V → Prop) (roots : Roots R V) (e : Edges V) (r : R) (v : V) :=
  ∃ x, roots r x ∧ Path live e x v

/-- Quadratic specification at a shared vertex. -/
def Overlap (live : V → Prop) (roots : Roots R V) (e : Edges V) : Edges V :=
  fun x y => ∃ r v, roots r x ∧ Path live e x v ∧ roots r y ∧ Path live e y v

structure Valid (live : V → Prop) (roots : Roots R V) (e : Edges V)
    (table : Owners R V) : Prop where
  sound : ∀ {r v a}, table r v = some a → roots r a ∧ Path live e a v
  covers : ∀ {r v}, Reaches live roots e r v → ∃ a, table r v = some a

/-- A seed arriving at its own port or the first owner propagating
one edge meets the owner recorded at the destination. A later arrival
need only link to that owner. It does not propagate its own identity. -/
inductive Hit (roots : Roots R V) (e : Edges V) (table : Owners R V) : V → V → Prop
  | seed {r x a} : roots r x → table r x = some a → Hit roots e table x a
  | edge {r u v a b} : table r u = some a → e u v → table r v = some b →
      Hit roots e table a b

theorem Valid.hit (h : Valid live roots e table) (edge : Hit roots e table x y) :
    Overlap live roots e x y := by
  cases edge with
  | seed start atX =>
    obtain ⟨root, path⟩ := h.sound atX
    exact ⟨_, _, start, .start path.last, root, path⟩
  | edge fromU edge atV =>
    obtain ⟨left, prefixPath⟩ := h.sound fromU
    obtain ⟨right, path⟩ := h.sound atV
    exact ⟨_, _, left, prefixPath.step edge path.last, right, path⟩

/-- Induction on a witness path suffices, even inside a cycle. -/
theorem Valid.stop (h : Valid live roots e table) {r : R} (start : roots r x)
    (path : Path live e x y) (atY : table r y = some z) :
    Eqv (Hit roots e table) x z := by
  induction path generalizing z with
  | start => exact .link (.seed start atY)
  | step prior edge _ ih =>
    obtain ⟨owner, found⟩ := h.covers ⟨_, start, prior⟩
    exact (ih found).trans (.link (.edge found edge atY))

theorem Valid.shared (h : Valid live roots e table) (x y : V) :
    Eqv (Hit roots e table) x y ↔ Eqv (Overlap live roots e) x y := by
  refine ⟨fun path => path.lift fun _ _ edge => .link (h.hit edge), fun path => ?_⟩
  apply path.lift
  rintro a b ⟨r, v, left, pa, right, pb⟩
  obtain ⟨owner, found⟩ := h.covers ⟨_, left, pa⟩
  exact (h.stop left pa found).trans (h.stop right pb found).symm

/-- At a saved vertex only a new edge can require expansion. At a
previously unseen vertex we also expand all its old edges once. -/
def Expand (old : Owners R V) (e d : Edges V) (r : R) (u v : V) :=
  d u v ∨ old r u = none ∧ e u v

structure Extension (live : V → Prop) (roots : Roots R V) (e d : Edges V)
    (old next : Owners R V) : Prop where
  saved : ∀ {r u a}, old r u = some a → next r u = some a
  sound : ∀ {r u a}, next r u = some a → roots r a ∧ Path live (plus e d) a u
  closed : ∀ {r u v a}, next r u = some a → Expand old e d r u v → live v →
    ∃ b, next r v = some b

variable {old next : Owners R V}

theorem Extension.valid (s : Extension live roots e d old next)
    (h : Valid live roots e old) : Valid live roots (plus e d) next := by
  refine ⟨s.sound, ?_⟩
  rintro r v ⟨x, start, path⟩
  induction path with
  | start hx =>
    obtain ⟨a, found⟩ := h.covers ⟨_, start, .start hx⟩
    exact ⟨a, s.saved found⟩
  | @step u v _ edge hv ih =>
    obtain ⟨a, found⟩ := ih
    rcases edge with edge | added
    · cases seen : old r u with
      | none => exact s.closed found (.inr ⟨seen, edge⟩) hv
      | some b =>
        obtain ⟨root, path⟩ := h.sound seen
        obtain ⟨c, hit⟩ := h.covers ⟨_, root, path.step edge hv⟩
        exact ⟨c, s.saved hit⟩
    · exact s.closed found (.inl added) hv

def Added (old next : Owners R V) (e d : Edges V) : Edges V :=
  fun x y => ∃ r u v, next r u = some x ∧ Expand old e d r u v ∧ next r v = some y

/-- Decompose the full scan. In particular, there is no need to
replay old outgoing edges even when a different root now arrives. -/
theorem Extension.split (s : Extension live roots e d old next)
    (h : Valid live roots e old) (x y : V) :
    Hit roots (plus e d) next x y ↔ Hit roots e old x y ∨ Added old next e d x y := by
  have back {r v a} (prior : Reaches live roots e r v) (now : next r v = some a) :
      old r v = some a := by
    obtain ⟨b, seen⟩ := h.covers prior
    exact seen.trans ((s.saved seen).symm.trans now)
  constructor
  · intro hit
    cases hit with
    | seed start atX =>
      have hx := (s.sound atX).2.last
      exact .inl (.seed start (back ⟨_, start, .start hx⟩ atX))
    | @edge r u v _ _ fromU edge atV =>
      rcases edge with edge | added
      · cases seen : old r u with
        | none => exact .inr ⟨_, _, _, fromU, .inr ⟨seen, edge⟩, atV⟩
        | some a =>
          obtain ⟨root, path⟩ := h.sound seen
          have hv := (s.sound atV).2.last
          exact .inl (.edge (back ⟨_, root, path⟩ fromU) edge
            (back ⟨_, root, path.step edge hv⟩ atV))
      · exact .inr ⟨_, _, _, fromU, .inl added, atV⟩
  · rintro (hit | ⟨r,u,v,fromU,edge,atV⟩)
    · cases hit with
      | seed start atX => exact .seed start (s.saved atX)
      | edge fromU edge atV => exact .edge (s.saved fromU) (.inl edge) (s.saved atV)
    · exact .edge fromU (edge.elim Or.inr fun h => .inl h.2) atV

/-- The previous partition may contain other equalities. New links
suffice as long as every earlier hit has been accounted for. -/
theorem Extension.delta (s : Extension live roots e d old next)
    (h : Valid live roots e old) (done : ∀ a b, Hit roots e old a b → Eqv p a b)
    (x y : V) :
    Eqv (plus p (Added old next e d)) x y ↔
      Eqv (plus p (Overlap live roots (plus e d))) x y := by
  have ok := s.valid h
  constructor
  · intro path
    apply path.lift
    rintro a b (known | added)
    · exact .link (.inl known)
    · exact .link (.inr (ok.hit ((s.split h a b).mpr (.inr added))))
  · intro path
    apply path.lift
    rintro a b (known | overlap)
    · exact .link (.inl known)
    · apply ((ok.shared a b).mpr (.link overlap)).lift
      intro u v hit
      rcases (s.split h u v).mp hit with prior | added
      · exact (done u v prior).lift fun _ _ edge => .link (.inl edge)
      · exact .link (.inr added)

/-- Two live carriers linked both ways see the same suppliers. -/
theorem linked (hx : live x) (hy : live y) (xy : e x y) (yx : e y x) (z : V) :
    Path live e x z ↔ Path live e y z := by
  exact ⟨fun path => (Path.step (.start hy) yx hx).trans path,
    fun path => (Path.step (.start hx) xy hy).trans path⟩

/-- Every removed root has a surviving root of the same role. A path
from survivor to removed suffices since survivors are already roots. -/
structure Retain (live : V → Prop) (e p : Edges V) (roots kept : Roots R V) : Prop where
  subset : ∀ {r x}, kept r x → roots r x
  redirect : ∀ {r x}, roots r x → live x →
    ∃ y, kept r y ∧ Path live e y x ∧ Eqv p x y

variable {kept : Roots R V}

theorem Retain.reaches (m : Retain live e p roots kept) (r : R) (v : V) :
    Reaches live roots e r v ↔ Reaches live kept e r v := by
  constructor
  · rintro ⟨a, start, path⟩
    obtain ⟨b, retained, earlier, _⟩ := m.redirect start path.first
    exact ⟨b, retained, earlier.trans path⟩
  · rintro ⟨a, retained, path⟩
    exact ⟨a, m.subset retained, path⟩

theorem Retain.partition (m : Retain live e p roots kept) (x y : V) :
    Eqv (plus p (Overlap live roots e)) x y ↔ Eqv (plus p (Overlap live kept e)) x y := by
  constructor
  · intro path
    apply path.lift
    rintro a b (known | ⟨r, v, left, pa, right, pb⟩)
    · exact .link (.inl known)
    · obtain ⟨a', sa, qa, ea⟩ := m.redirect left pa.first
      obtain ⟨b', sb, qb, eb⟩ := m.redirect right pb.first
      have lift {u w : V} (rel : Eqv p u w) : Eqv (plus p (Overlap live kept e)) u w :=
        rel.lift fun _ _ edge => .link (.inl edge)
      have middle : Overlap live kept e a' b' := ⟨r, v, sa, qa.trans pa, sb, qb.trans pb⟩
      exact (lift ea).trans ((Eqv.link (.inr middle)).trans (lift eb).symm)
  · intro path
    apply path.lift
    rintro a b (known | ⟨r, v, left, pa, right, pb⟩)
    · exact .link (.inl known)
    · exact .link (.inr ⟨r, v, m.subset left, pa, m.subset right, pb⟩)

/-- The table may keep original owners even after some of their
requests have been removed. Only the comparison scan drops them. -/
theorem resume (h : Valid live roots e old) (s : Extension live roots e d old next)
    (done : ∀ a b, Hit roots e old a b → Eqv p a b)
    (m : Retain live (plus e d) p roots kept) (x y : V) :
    Eqv (plus p (Added old next e d)) x y ↔
      Eqv (plus p (Overlap live kept (plus e d))) x y :=
  (s.delta h done x y).trans (m.partition x y)

/-! The next result also compares a *single round*, without injecting
old equalities between different roles into a fresh partition. Relabel
saved owners by their surviving carrier for this role. -/

structure Redirect (live : V → Prop) (roots kept : Roots R V) (e d : Edges V)
    (rep : R → V → V) : Prop where
  subset : ∀ {r x}, kept r x → roots r x
  fix : ∀ {r x}, kept r x → rep r x = x
  move : ∀ {r x}, roots r x → live x →
    kept r (rep r x) ∧ Path live (plus e d) (rep r x) x
  merged : ∀ {r x y v}, roots r x → Path live e x v → roots r y → Path live e y v →
    rep r x = rep r y

variable {rep : R → V → V}

def relabel (rep : R → V → V) (table : Owners R V) : Owners R V :=
  fun r v => (table r v).map (rep r)

theorem Redirect.valid (m : Redirect live roots kept e d rep)
    (h : Valid live roots (plus e d) next) :
    Valid live kept (plus e d) (relabel rep next) := by
  constructor
  · intro r v a seen
    obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨start, path⟩ := h.sound found
    obtain ⟨keptRoot, before⟩ := m.move start path.first
    exact ⟨keptRoot, before.trans path⟩
  · rintro r v ⟨x, start, path⟩
    obtain ⟨a, found⟩ := h.covers ⟨_, m.subset start, path⟩
    exact ⟨rep r a, by simp [relabel, found]⟩

/-- No replay of prior links, even if two roles at one physical
carrier have chosen different surviving origins. -/
theorem round (h : Valid live roots e old) (s : Extension live roots e d old next)
    (m : Redirect live roots kept e d rep) (x y : V) :
    Eqv (Added old (relabel rep next) e d) x y ↔
      Eqv (Overlap live kept (plus e d)) x y := by
  have ok := m.valid (s.valid h)
  have prior {r u a b} (found : old r u = some a)
      (now : relabel rep next r u = some b) : rep r a = b := by
    simpa [relabel, s.saved found] using now
  rw [← ok.shared x y]
  constructor
  · intro path
    apply path.lift
    rintro a b ⟨r, u, v, fromU, edge, atV⟩
    exact .link (.edge fromU (edge.elim Or.inr fun h => .inl h.2) atV)
  · intro path
    apply path.lift
    intro i j hit
    cases hit with
    | seed start atI =>
      have liveI := (ok.sound atI).2.last
      obtain ⟨u, found⟩ := h.covers ⟨_, m.subset start, .start liveI⟩
      obtain ⟨root, path⟩ := h.sound found
      have same : i = j := (m.fix start).symm.trans
        ((m.merged (m.subset start) (.start liveI) root path).trans (prior found atI))
      exact same ▸ Eqv.refl i
    | @edge r u v _ _ fromU edge atV =>
      rcases edge with edge | added
      · cases seen : old r u with
        | none => exact .link ⟨_, _, _, fromU, .inr ⟨seen, edge⟩, atV⟩
        | some a =>
          obtain ⟨start, path⟩ := h.sound seen
          have step := path.step edge (ok.sound atV).2.last
          obtain ⟨b, found⟩ := h.covers ⟨_, start, step⟩
          obtain ⟨other, atB⟩ := h.sound found
          have same : i = j := (prior seen fromU).symm.trans
            ((m.merged start step other atB).trans (prior found atV))
          exact same ▸ Eqv.refl i
      · exact .link ⟨_, _, _, fromU, .inl added, atV⟩

/-- For a single partition carried across rounds, every prior equality
must collapse to one survivor, independently of role. This can fail
when two roles shared a carrier but chose different survivors.
In that case use round with role-indexed owners, or recompute. -/
theorem forget_prior (survivor : V → V)
    (collapse : ∀ a b, p a b → survivor a = survivor b)
    (fixed : ∀ {r a}, kept r a → survivor a = a)
    {r t : R} (left : kept r x) (right : kept t y) :
    Eqv (plus p (Overlap live kept e)) x y ↔ Eqv (Overlap live kept e) x y := by
  refine ⟨fun path => ?_, fun path => path.lift fun _ _ h => .link (.inr h)⟩
  suffices project : ∀ {a b}, Eqv (plus p (Overlap live kept e)) a b →
      Eqv (Overlap live kept e) (survivor a) (survivor b) by
    simpa only [fixed left, fixed right] using project path
  intro a b proof
  induction proof with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g
  | @link a b pair =>
    rcases pair with rel | ⟨role, v, fa, pa, fb, pb⟩
    · rw [collapse a b rel]
      exact .refl _
    · rw [fixed fa, fixed fb]
      exact .link ⟨role, v, fa, pa, fb, pb⟩

theorem resume_kept (h : Valid live roots e old) (s : Extension live roots e d old next)
    (done : ∀ a b, Hit roots e old a b → Eqv p a b)
    (m : Retain live (plus e d) p roots kept)
    (survivor : V → V) (collapse : ∀ a b, p a b → survivor a = survivor b)
    (fixed : ∀ {r a}, kept r a → survivor a = a)
    {r t : R} (left : kept r x) (right : kept t y) :
    Eqv (plus p (Added old next e d)) x y ↔ Eqv (Overlap live kept (plus e d)) x y :=
  (resume h s done m x y).trans (forget_prior survivor collapse fixed left right)

namespace Replay

/-- Selection removes requests without changing the role of a survivor. -/
theorem unique (before after : List R) (kept : after.Sublist before)
    (distinct : before.Nodup) : after.Nodup :=
  distinct.sublist kept

variable [DecidableEq V]

/-- The second pass sets a component live if a supplier is live. The
supplier lists here are the final ones, including selected divisions. -/
def step (root : V → V) (suppliers : V → List V) (live : V → Bool) (i : V) : V → Bool :=
  if live (root i) || !(suppliers i).any (fun j => live (root j)) then live
  else fun j => if j = root i then true else live j

/-- A saved schedule may omit already live components and final leaves.
The initial marks can grow between collecting the schedule and replaying
it. In particular, a pending division cannot be treated as a final leaf. -/
theorem prune (root : V → V) (suppliers : V → List V) (order : List V)
    (keep : V → Bool) (initial : V → Bool)
    (skip : ∀ i, keep i = false → initial (root i) = true ∨ suppliers i = [])
    (live : V → Bool) (grown : ∀ i, initial i = true → live i = true) :
    (order.filter keep).foldl (step root suppliers) live =
      order.foldl (step root suppliers) live := by
  induction order generalizing live with
  | nil => rfl
  | cons i rest ih =>
    cases h : keep i with
    | false =>
      have same : step root suppliers live i = live := by
        rcases skip i h with marked | empty
        · simp [step, grown _ marked]
        · simp [step, empty]
      simpa only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.foldl_cons, same]
        using ih live grown
    | true =>
      simp only [List.filter_cons, h, ite_true, List.foldl_cons]
      apply ih
      intro j marked
      have now := grown j marked
      unfold step
      split
      · exact now
      · simp [now]

end Replay

end Yulang.UnifiedInference.OperatorSharing
