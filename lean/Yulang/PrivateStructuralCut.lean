import Yulang.JoinOrder
import Yulang.PathBounds
import Yulang.StructuralForced

/-!
# Eliminating private forwarding regions before structural expansion

The comparison relation can be any preorder. Fix *all* public values
at once, including any shared inputs or externally constrained outputs.
Internal ports may then be replaced by a single input, provided every
use of them accepts this narrowing. No equality of port identities or
of arbitrary solutions is implied.
-/
namespace Yulang.PrivateStructuralCut

open PathBounds

universe u v w z
variable {A : Type u} {I : Type v} {O : Type w} {C : Type z}

structure Laws (r : A → A → Prop) : Prop where
  refl : ∀ a, r a a
  trans : ∀ {x y z}, r x y → r y z → r x z

/-- One incoming edge at the root. Internal edges may form cycles. -/
structure Region (I : Type v) where
  root : I
  edge : I → I → Prop
  reached : ∀ i, Path edge root i

def Flow (g : Region I) (r : A → A → Prop) (a : A) (v : I → A) :=
  r a (v g.root) ∧ ∀ i j, g.edge i j → r (v i) (v j)

variable {r : A → A → Prop} {g : Region I} {a : A} {v : I → A}

theorem Flow.least (h : Flow g r a v) (law : Laws r) (i : I) : r a (v i) := by
  have p := g.reached i
  induction p with
  | nil => exact h.1
  | snoc _ e ih => exact law.trans ih (h.2 _ _ e)

theorem constant (law : Laws r) (g : Region I) (a : A) :
    Flow g r a (fun _ => a) :=
  ⟨law.refl _, fun _ _ _ => law.refl _⟩

/-- A use can relate multiple private results. For example it can check
a pair made from two of them against one public target. -/
theorem cut (law : Laws r) (g : Region I) (a : A) (use : (I → A) → Prop)
    (stable : ∀ v w, (∀ i, r (v i) (w i)) → use w → use v) :
    (∃ v, Flow g r a v ∧ use v) ↔ use (fun _ => a) :=
  ⟨fun ⟨_, h, ok⟩ => stable _ _ (h.least law) ok, fun ok => ⟨_, constant law g a, ok⟩⟩

/-- All exit edges are retained. The proposition outside can mention
any public values, including a and any occurrences of b. -/
theorem fanout (law : Laws r) (g : Region I) (a : A) (exit : I → O → Prop)
    (b : O → A) (outside : Prop) :
    (∃ v, Flow g r a v ∧ outside ∧ ∀ i o, exit i o → r (v i) (b o)) ↔
      outside ∧ ∀ i o, exit i o → r a (b o) :=
  cut law g a (fun v => outside ∧ ∀ i o, exit i o → r (v i) (b o))
    fun _ _ le ok => ⟨ok.1, fun i o e => law.trans (le i) (ok.2 i o e)⟩

/-- Dual orientation. The root is the only public sink and the
reachability certificate follows the internal graph backwards. -/
theorem fanin (law : Laws r) (g : Region I) (b : A) (enter : I → O → Prop)
    (a : O → A) (outside : Prop) :
    (∃ v : I → A, (r (v g.root) b ∧ ∀ i j, g.edge i j → r (v j) (v i)) ∧
      outside ∧ ∀ i o, enter i o → r (a o) (v i)) ↔
      outside ∧ ∀ i o, enter i o → r (a o) b :=
  fanout (r := fun x y => r y x) ⟨law.refl, fun p q => law.trans q p⟩ g b enter a outside

/-- Tightness for independently variable targets. Duplicate constraints
on the same target can be merged. Omitting a distinct target, or adding
a spurious one, changes the projection for some target assignment. -/
theorem exits_iff [DecidableEq O] (law : Laws r) (g : Region I) (a bad : A)
    (miss : ¬ r a bad) (exit : I → O → Prop) (keep : O → Prop) :
    (∀ b : O → A, (∃ v, Flow g r a v ∧ ∀ i o, exit i o → r (v i) (b o)) ↔
      ∀ o, keep o → r a (b o)) ↔ ∀ o, keep o ↔ ∃ i, exit i o := by
  have direct (b : O → A) := fanout law g a exit b True
  simp only [true_and] at direct
  simp only [direct]
  constructor
  · intro eq o
    let b := fun x => if x = o then bad else a
    have no : ¬ r a (b o) := by simpa [b] using miss
    have yes (x : O) (ne : x ≠ o) : r a (b x) := by simpa [b, ne] using law.refl a
    constructor
    · intro k
      apply Classical.byContradiction
      intro absent
      exact no ((eq b).mp (fun i x e => yes x (fun h => absent ⟨i, h ▸ e⟩)) o k)
    · rintro ⟨i, e⟩
      apply Classical.byContradiction
      intro absent
      exact no ((eq b).mpr (fun x k => yes x (fun h => absent (h ▸ k))) i o e)
  · intro exactSet b
    constructor
    · intro ok o k
      obtain ⟨i, e⟩ := (exactSet o).mp k
      exact ok i o e
    · exact fun ok i o e => ok o ((exactSet o).mpr ⟨i, e⟩)

/-- Each application has its own private ports. Its result is one of
these ports, possibly one with other outgoing edges. The surrounding
test may couple the results of different applications. -/
theorem calls (law : Laws r) (g : C → Region I) (a : C → A) (result : C → I)
    (exit : C → I → O → Prop) (b : C → O → A) (use : (C → A) → Prop)
    (stable : ∀ v w, (∀ c, r (v c) (w c)) → use w → use v) :
    (∃ v : C → I → A, (∀ c, Flow (g c) r (a c) (v c)) ∧
      use (fun c => v c (result c)) ∧ ∀ c i o, exit c i o → r (v c i) (b c o)) ↔
      use a ∧ ∀ c i o, exit c i o → r (a c) (b c o) := by
  constructor
  · rintro ⟨v, flow, out, edges⟩
    exact ⟨stable _ _ (fun c => (flow c).least law _) out,
      fun c i o e => law.trans ((flow c).least law _) (edges c i o e)⟩
  · rintro ⟨out, edges⟩
    exact ⟨fun c _ => a c, fun c => constant law _ _, out, edges⟩

/-- Exact criterion for replacing a result by its input in all unary
uses. Observing a specific syntax tree or adding an independent lower
bound generally violates this criterion. -/
theorem stable_iff (law : Laws r) (g : Region I) (result : I) (use : A → Prop) :
    (∀ a, (∃ v, Flow g r a v ∧ use (v result)) ↔ use a) ↔
      ∀ a b, r a b → use b → use a := by
  constructor
  · intro eq a b le ok
    exact (eq a).mp ⟨fun _ => b, ⟨le, fun _ _ _ => law.refl _⟩, ok⟩
  · intro stable a
    exact cut law g a (fun v => use (v result)) fun _ _ le => stable _ _ (le _)

section Structural
open SignedStructural StructuralDecisions
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K
local notation "R" => Directed.Row d K

theorem structural : Laws (@Subtype d K) :=
  ⟨.refl, fun p q => .trans p q⟩

/-- No private type needs a known shape. Matching constructors are
required only at the boundary. Both input comparisons are reversed. -/
theorem arrow_pair (g : Region I) (exit : I → O → Prop)
    (a x y : T) (r s : R) (b u v : O → T) (p q : O → R) :
    (∃ w, Flow g Subtype (.arrow a r (.pair x y) s) w ∧
      ∀ i o, exit i o → Subtype (w i) (.arrow (b o) (p o) (.pair (u o) (v o)) (q o))) ↔
      ∀ i o, exit i o → RowLe (p o) r ∧ RowLe s (q o) ∧ Subtype (b o) a ∧
        Subtype x (u o) ∧ Subtype y (v o) := by
  have h := fanout structural g (.arrow a r (.pair x y) s) exit
    (fun o => .arrow (b o) (p o) (.pair (u o) (v o)) (q o)) True
  simpa only [true_and, arrow_forced, pair_forced] using h

theorem records (g : Region I) (exit : I → O → Prop) (a : T) (b : O → T)
    (src : StructuralBase.IsRecord a) (dst : ∀ o, StructuralBase.IsRecord (b o)) :
    (∃ w, Flow g Subtype a w ∧ ∀ i o, exit i o → Subtype (w i) (b o)) ↔
      ∀ i o, exit i o → ∀ l ∈ (labels (b o)).eraseDups, ∃ x y,
        a.lookup l = some x ∧ (b o).lookup l = some y ∧ Subtype x y := by
  have h := fanout structural g a exit b True
  simp only [true_and] at h
  rw [h]
  exact ⟨fun ok i o e => (fields_forced src (dst o)).mp (ok i o e),
    fun ok i o e => (fields_forced src (dst o)).mpr (ok i o e)⟩

/-- A second lower bound on the result can be accommodated by widening.
Identifying its value with the input would lose this solution. -/
theorem extra_lower (g : Region I) (i : I) :
    (∃ v, Flow g Subtype (.base .str : Ty 0 Nat) v ∧ Subtype (.base .int) (v i)) ∧
    ¬ Subtype (.base .int : Ty 0 Nat) (.base .str) :=
  ⟨⟨fun _ => .top, ⟨.top _, fun _ _ _ => .refl _⟩, .top _⟩, SignedStructural.int_not_str⟩

/-- The same declaration may receive incompatible inputs at two sites.
Sharing its private *valuation* would reject valid applications. -/
theorem independent (g : Region I) (i : I) :
    (∀ a : Ty 0 Nat, ∃ v, Flow g Subtype a v ∧ Subtype (v i) a) ∧
    ¬ ∃ v, Flow g Subtype (.base .int : Ty 0 Nat) v ∧ Subtype (v i) (.base .str) :=
  ⟨fun a => ⟨_, constant structural g a, .refl _⟩,
    fun ⟨_, h, le⟩ => SignedStructural.int_not_str (.trans (h.least structural i) le)⟩

end Structural

section Columns
variable {K : Type v}

/-- A chain of assigned private values, followed by all exit edges. -/
def links (a : A) (xs ys : List A) : List (A × A) :=
  match xs with
  | [] => ys.map fun y => (a, y)
  | x :: rest => (a, x) :: links x rest ys

theorem chain (law : Laws r) (a : A) (ys : List A) (n : Nat) :
    (∃ xs, xs.length = n ∧ ∀ p ∈ links a xs ys, r p.1 p.2) ↔
      ∀ y ∈ ys, r a y := by
  induction n generalizing a with
  | zero =>
    constructor
    · rintro ⟨xs, len, ok⟩
      rw [List.length_eq_zero_iff.mp len] at ok
      exact fun y mem => ok (a, y) (List.mem_map.mpr ⟨y, mem, rfl⟩)
    · exact fun ok => ⟨[], rfl, List.forall_mem_map.mpr ok⟩
  | succ n ih =>
    constructor
    · rintro ⟨_ | ⟨x, xs⟩, len, edges⟩
      · contradiction
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp edges
      exact fun y mem => law.trans head ((ih x).mp ⟨xs, Nat.succ.inj len, tail⟩ y mem)
    · intro ok
      obtain ⟨xs, len, edges⟩ := (ih a).mpr ok
      exact ⟨a :: xs, by simp [len], List.forall_mem_cons.mpr ⟨law.refl _, edges⟩⟩

/-- Emit one scalar comparison per listed component on each edge. -/
def expand (keys : List K) (es : List ((K → A) × (K → A))) : List (A × A) :=
  es.flatMap fun p => keys.map fun k => (p.1 k, p.2 k)

theorem expanded_chain (law : Laws r) (keys : List K) (a : K → A)
    (ys : List (K → A)) (n : Nat) :
    (∃ xs, xs.length = n ∧ ∀ p ∈ expand keys (links a xs ys), r p.1 p.2) ↔
      ∀ p ∈ expand keys (links a [] ys), r p.1 p.2 := by
  have pointwise : Laws (fun f g : K → A => ∀ k ∈ keys, r (f k) (g k)) :=
    ⟨fun _ _ _ => law.refl _, fun h q k mem => law.trans (h k mem) (q k mem)⟩
  have h := chain pointwise a ys n
  simpa only [expand, List.forall_mem_flatMap, List.forall_mem_map, links] using h

/-- Counts generated component comparisons for this uniform-width
representation. Discovery, checking and diagnostic work are separate. -/
theorem chain_cost (keys : List K) (a : K → A) (xs ys : List (K → A)) :
    (expand keys (links a xs ys)).length = (xs.length + ys.length) * keys.length ∧
    (expand keys (links a [] ys)).length = ys.length * keys.length := by
  have count (es : List ((K → A) × (K → A))) :
      (expand keys es).length = es.length * keys.length := by
    induction es with
    | nil => simp [expand]
    | cons _ _ ih =>
      simp only [expand, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul] at ih ⊢
      rw [ih, Nat.add_comm]
  have len (bs : List (K → A)) (x : K → A) :
      (links x bs ys).length = bs.length + ys.length := by
    induction bs generalizing x with
    | nil => simp [links]
    | cons _ _ ih => simp only [links, List.length_cons, ih, Nat.succ_add]
  simp only [count, len, List.length_nil, Nat.zero_add, and_self]

end Columns

section OneRelay

variable {A : Type u} {K : Type v} {r : A → A → Prop} {n i : Nat}

/-- The set of values possible at one private relay. The public input
and all public targets are fixed separately, including aliases. -/
def AtRelay (r : A → A → Prop) (a : A) (ys : List A) (n i : Nat) (x : A) :=
  ∃ xs : List A, xs.length = n ∧ xs[i]? = some x ∧ ∀ p ∈ links a xs ys, r p.1 p.2

/-- A single value between the endpoints extends to every private
position simultaneously. In particular the extrema have such witnesses. -/
theorem uniform_relays (law : Laws r) {a x : A} {ys : List A}
    (le : r a x) (cap : ∀ y ∈ ys, r x y) (n : Nat) :
    ∀ p ∈ links a (List.replicate n x) ys, r p.1 p.2 := by
  induction n generalizing a with
  | zero => exact List.forall_mem_map.mpr (fun y hy => law.trans le (cap y hy))
  | succ n ih =>
    rw [List.replicate_succ]
    exact List.forall_mem_cons.mpr ⟨le, ih (law.refl _)⟩

theorem atRelay_iff (law : Laws r) (a : A) (ys : List A) (pos : i < n) (x : A) :
    AtRelay r a ys n i x ↔ r a x ∧ ∀ y ∈ ys, r x y := by
  constructor
  · rintro ⟨xs, len, get, ok⟩
    have mem := List.mem_of_getElem? get
    clear len get
    induction xs generalizing a with
    | nil => contradiction
    | cons b xs ih =>
      obtain ⟨entry, rest⟩ := List.forall_mem_cons.mp ok
      rcases List.mem_cons.mp mem with eq | tail
      · subst b
        exact ⟨entry, (chain law x ys xs.length).mp ⟨xs, rfl, rest⟩⟩
      · obtain ⟨le, cap⟩ := ih b rest tail
        exact ⟨law.trans entry le, cap⟩
  · rintro ⟨le, cap⟩
    exact ⟨List.replicate n x, List.length_replicate, by simp [pos], uniform_relays law le cap n⟩

/-- Each position has the same set of possible values as one fresh
relay. Values at different positions can still differ in a solution. -/
theorem one_relay (law : Laws r) (a : A) (ys : List A) (pos : i < n) (x : A) :
    AtRelay r a ys n i x ↔ AtRelay r a ys 1 0 x :=
  (atRelay_iff law a ys pos x).trans (atRelay_iff law a ys Nat.zero_lt_one x).symm

/-- Propagate lower and upper information separately, even when their
combination is inconsistent. For upper propagation the input is free.
A greatest upper solution exists precisely when the targets have a
greatest lower bound. The preorder need not have all finite meets. -/
theorem relay_bounds (law : Laws r) (a : A) (ys : List A) (pos : i < n) :
    (AtRelay r a [] n i a ∧ ∀ x, AtRelay r a [] n i x → r a x) ∧
    ∀ u, ((∃ b, AtRelay r b ys n i u) ∧ ∀ x, (∃ b, AtRelay r b ys n i x) → r x u) ↔
      (∀ y ∈ ys, r u y) ∧ ∀ x, (∀ y ∈ ys, r x y) → r x u := by
  have free (x : A) : (∃ b, AtRelay r b ys n i x) ↔ ∀ y ∈ ys, r x y :=
    ⟨fun ⟨b, h⟩ => ((atRelay_iff law b ys pos x).mp h).2,
     fun h => ⟨x, (atRelay_iff law x ys pos x).mpr ⟨law.refl _, h⟩⟩⟩
  refine ⟨⟨(atRelay_iff law a [] pos a).mpr ⟨law.refl _, by simp⟩,
    fun x h => ((atRelay_iff law a [] pos x).mp h).1⟩, ?_⟩
  simp only [free, implies_true]

theorem expanded_one_relay (law : Laws r) (keys : List K) (a : K → A)
    (ys : List (K → A)) (n : Nat) :
    (∃ xs, xs.length = n + 1 ∧ ∀ p ∈ expand keys (links a xs ys), r p.1 p.2) ↔
      ∃ xs, xs.length = 1 ∧ ∀ p ∈ expand keys (links a xs ys), r p.1 p.2 :=
  (expanded_chain law keys a ys (n + 1)).trans (expanded_chain law keys a ys 1).symm

theorem one_relay_cost (keys : List K) (a x : K → A) (xs ys : List (K → A))
    (pos : 0 < xs.length) :
    (expand keys (links a xs ys)).length = (xs.length + ys.length) * keys.length ∧
    (expand keys (links a [x] ys)).length = (1 + ys.length) * keys.length ∧
    (expand keys (links a xs ys)).length =
      (expand keys (links a [x] ys)).length + (xs.length - 1) * keys.length := by
  refine ⟨(chain_cost keys a xs ys).1, (chain_cost keys a [x] ys).1, ?_⟩
  rw [(chain_cost keys a xs ys).1, (chain_cost keys a [x] ys).1, ← Nat.add_mul]
  congr 1
  simp only [List.length_cons, List.length_nil]
  omega

/-- A merge may precede the chain and a fork may follow it. No join
or meet is assumed. The two index sets may be empty. In particular
we retain one common witness, even if pairwise comparisons between
suppliers and users would have no common interpolant. -/
theorem merge_fork {I : Type w} (law : Laws r) (s : I → A) (ys : List A)
    (pos : i < n + 1) (x : A) :
    (∃ (first : A) (rest : List A), rest.length = n ∧
      (first :: rest)[i]? = some x ∧ (∀ j, r (s j) first) ∧
      ∀ p ∈ links first rest ys, r p.1 p.2) ↔
    (∀ j, r (s j) x) ∧ ∀ y ∈ ys, r x y := by
  constructor
  · rintro ⟨first, rest, len, atX, supply, ok⟩
    have h : AtRelay r first ys (n + 1) i x :=
      ⟨first :: rest, by simp [len], atX, List.forall_mem_cons.mpr ⟨law.refl _, ok⟩⟩
    obtain ⟨le, cap⟩ := (atRelay_iff law first ys pos x).mp h
    exact ⟨fun j => law.trans (supply j) le, cap⟩
  · rintro ⟨supply, cap⟩
    refine ⟨x, List.replicate n x, List.length_replicate, ?_, supply,
      uniform_relays law (law.refl _) cap n⟩
    rw [← List.replicate_succ]
    simp [pos]

end OneRelay

namespace Demand

/-!
The remaining assignment e determines all incoming values and the
constraints on the existing field b. The new private relay x has no
other outgoing edge. All other constraints can be included in use.
-/
variable {A : Type u} {I : Type v} {E : Type w} {r : A → A → Prop}
  {a : E → I → A} {use : E → A → Prop} {e : E} {x b : A}

def Split (r : A → A → Prop) (a : E → I → A) (use : E → A → Prop) (e : E) (x b : A) :=
  (∀ i, r (a e i) x) ∧ r x b ∧ use e b

def Fused (r : A → A → Prop) (a : E → I → A) (use : E → A → Prop) (e : E) (b : A) :=
  (∀ i, r (a e i) b) ∧ use e b

theorem project (law : Laws r) (h : Split r a use e x b) : Fused r a use e b :=
  ⟨fun i => law.trans (h.1 i) h.2.1, h.2.2⟩

theorem lift (law : Laws r) (h : Fused r a use e b) : Split r a use e b b :=
  ⟨h.1, law.refl _, h.2⟩

/-- With b pinned, even an extra lower bound on b preserves projection. -/
theorem fuse_iff (law : Laws r) (a : E → I → A) (use : E → A → Prop) (e : E) (b : A) :
    (∃ x, Split r a use e x b) ↔ Fused r a use e b :=
  ⟨fun ⟨_, h⟩ => project law h, fun h => ⟨b, lift law h⟩⟩

/-- Lowering the existing field to the relay requires downward closure
of its uses. This holds for any number of caps, including none. -/
def Down (r : A → A → Prop) (use : E → A → Prop) :=
  ∀ e x b, r x b → use e b → use e x

theorem caps {J : Type z} (law : Laws r) (outside : E → Prop) (upper : E → J → A) :
    Down r (fun e b => outside e ∧ ∀ j, r b (upper e j)) :=
  fun _ _ _ le ok => ⟨ok.1, fun j => law.trans le (ok.2 j)⟩

theorem lower (down : Down r use) (h : Split r a use e x b) : Fused r a use e x :=
  ⟨h.1, down e x b h.2.1 h.2.2⟩

/-- Down is necessary for the local step b := x to work uniformly,
even with a single input. -/
theorem down_iff (law : Laws r) (use : E → A → Prop) :
    (∀ (a : E → Unit → A) e x b, Split r a use e x b → Fused r a use e x) ↔
      Down r use :=
  ⟨fun all e x b xb ok =>
    (all (fun _ _ => x) e x b ⟨fun _ => law.refl _, xb, ok⟩).2,
   fun down _ _ _ _ => lower down⟩

/-- Dually, arbitrary constraints on x admit replacement x := b for
every fixed b precisely when they are closed under raising x. -/
theorem raise_iff (law : Laws r) (supply : E → A → Prop) :
    (∀ e b, (∃ x, supply e x ∧ r x b) ↔ supply e b) ↔
      ∀ e x b, r x b → supply e x → supply e b :=
  ⟨fun all e x b xb ok => (all e b).mp ⟨x, ok, xb⟩,
   fun up e b => ⟨fun ⟨x, ok, xb⟩ => up e x b xb ok, fun ok => ⟨b, ok, law.refl _⟩⟩⟩

/-- Compare entire solutions, allowing the external assignment to vary.
The componentwise least solution exists on one side exactly when it
exists on the other, by choosing x = b in the reverse direction. -/
theorem least_iff (law : Laws r) (down : Down r use) (ext : E → E → Prop)
    (a : E → I → A) (e : E) (x b : A) :
    (Split r a use e x b ∧
      ∀ f y c, Split r a use f y c → ext e f ∧ r x y ∧ r b c) ↔
    (r x b ∧ r b x) ∧ Fused r a use e b ∧
      ∀ f c, Fused r a use f c → ext e f ∧ r b c := by
  constructor
  · rintro ⟨h, least⟩
    have back := (least e x x (lift law (lower down h))).2.2
    refine ⟨⟨h.2.1, back⟩, project law h, fun f c ok => ?_⟩
    have le := least f c c (lift law ok)
    exact ⟨le.1, le.2.2⟩
  · rintro ⟨⟨xb, bx⟩, h, least⟩
    refine ⟨⟨fun i => law.trans (h.1 i) bx, xb, h.2⟩, fun f y c ok => ?_⟩
    have le := least f y (lower down ok)
    exact ⟨le.1, law.trans xb le.2, law.trans le.2 ok.2.1⟩

/-- The greatest solution uses only the upward replacement x := b. -/
theorem greatest_iff (law : Laws r) (ext : E → E → Prop) (a : E → I → A)
    (use : E → A → Prop) (e : E) (x b : A) :
    (Split r a use e x b ∧
      ∀ f y c, Split r a use f y c → ext f e ∧ r y x ∧ r c b) ↔
    (r x b ∧ r b x) ∧ Fused r a use e b ∧
      ∀ f c, Fused r a use f c → ext f e ∧ r c b := by
  constructor
  · rintro ⟨h, greatest⟩
    have back := (greatest e b b (lift law (project law h))).2.1
    refine ⟨⟨h.2.1, back⟩, project law h, fun f c ok => ?_⟩
    have le := greatest f c c (lift law ok)
    exact ⟨le.1, le.2.2⟩
  · rintro ⟨⟨xb, bx⟩, h, greatest⟩
    refine ⟨⟨fun i => law.trans (h.1 i) bx, xb, h.2⟩, fun f y c ok => ?_⟩
    have le := greatest f c (project law ok)
    exact ⟨le.1, law.trans ok.2.1 (law.trans le.2 bx), le.2⟩

/-- A second producer at b separates the least values of x and b. -/
theorem extra_producer :
    let ok := Split Nat.le (fun (_ : Unit) (_ : Unit) => 0) (fun _ b => 1 ≤ b) ()
    ok 0 1 ∧ (∀ x b, ok x b → 0 ≤ x ∧ 1 ≤ b) ∧ ¬ (1 : Nat) ≤ 0 :=
  ⟨⟨fun _ => Nat.le_refl _, Nat.zero_le _, Nat.le_refl _⟩,
    fun x _ h => ⟨Nat.zero_le x, h.2.2⟩, by decide⟩

/-- An extra cap at x separates the greatest values and rules out
replacement by b at a feasible fixed assignment b = 1. -/
theorem extra_consumer :
    let ok := fun x b => Split Nat.le (fun (_ : Unit) (_ : Unit) => 0)
      (fun _ b => b ≤ 1) () x b ∧ x ≤ 0
    ok 0 1 ∧ (∀ x b, ok x b → x ≤ 0 ∧ b ≤ 1) ∧ ¬ ok 1 1 :=
  ⟨⟨⟨fun _ => Nat.le_refl _, Nat.zero_le _, Nat.le_refl _⟩, Nat.le_refl _⟩,
    fun _ _ h => ⟨h.2, h.1.2.2⟩, fun h => Nat.not_succ_le_zero _ h.2⟩

end Demand

end Yulang.PrivateStructuralCut

namespace Yulang.PrivateStructuralCut.Offsets

/-!
The cumulative table is written newest first here. Its interpretation
is the last physical offset at or below the query, or zero before the
first entry. Equal consecutive offsets overwrite the cumulative count.
-/

abbrev Table := List (Nat × Nat)

def read (p : Nat) : Table → Nat
  | [] => 0
  | (k,n) :: xs => if k ≤ p then n else read p xs

def add (k width : Nat) : Table → Table
  | [] => [(k,width)]
  | (j,n) :: xs =>
    (k,n + width) :: if j = k then xs else (j,n) :: xs

def ordered (k : Nat) : Table → Prop
  | [] => True
  | (j,_) :: _ => j ≤ k

/-- A skip has exactly the same effect as adding its width to every
query at this physical address and beyond. -/
theorem read_add (k width p : Nat) (t : Table) (h : ordered k t) :
    read p (add k width t) = read p t + if k ≤ p then width else 0 := by
  cases t with
  | nil => simp [add, read]
  | cons head xs =>
    obtain ⟨j,n⟩ := head
    change j ≤ k at h
    by_cases after : k ≤ p
    · simp [add, read, after, Nat.le_trans h after]
    · by_cases same : j = k
      · subst j
        simp [add, read, after]
      · simp [add, read, after, same]

/-- The projection block and column gaps can enter the same table,
including when both start at one physical address. -/
theorem accumulate (k v w : Nat) (t : Table) :
    add k w (add k v t) = add k (v + w) t := by
  cases t with
  | nil => simp [add]
  | cons head xs =>
    obtain ⟨j,n⟩ := head
    simp [add, Nat.add_assoc]

/-- At the current end, the logical size increases even though no
physical child has been appended. -/
theorem budget (k width count stages : Nat) (t : Table)
    (h : ordered k t) (endPos : k ≤ count) :
    count + stages + read count (add k width t) =
      count + stages + read count t + width := by
  rw [read_add _ _ _ _ h, ite_eq_left endPos, ← Nat.add_assoc]

inductive Valid : Table → Prop where
  | empty : Valid []
  | step {k w t} : Valid t → ordered k t → Valid (add k w t)

theorem monotone {t : Table} (h : Valid t) (i j : Nat) (le : i ≤ j) :
    read i t ≤ read j t := by
  induction h with
  | empty => exact Nat.le_refl 0
  | @step k w xs _ ord ih =>
    rw [read_add _ _ _ _ ord, read_add _ _ _ _ ord]
    exact Nat.add_le_add ih (by split <;> split <;> omega)

theorem injective {t : Table} (h : Valid t) (stages : Nat → Nat)
    (mono : ∀ i j, i ≤ j → stages i ≤ stages j) :
    Function.Injective (fun p => p + stages p + read p t) := by
  simp only [Nat.add_assoc]
  exact Yulang.JoinOrder.logical_injective _ fun i j le =>
    Nat.add_le_add (mono i j le) (monotone h i j le)

end Yulang.PrivateStructuralCut.Offsets
