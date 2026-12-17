import Yulang.SignedProjection
import Yulang.WeakDisplays
import Yulang.AssociatedBounds

/-!
# Closing a scalar role on a weak binding (§4.7, §6.3)

A weak input can acquire its first concrete lower bound in another
component. Work on the graph after collecting those components. A
negative slot in the receiver cone must itself feed a supplied weak
formal in that cone. A literal next to an unconstrained formal has no
such path. A pending dictionary or division is a separate obstacle.

The choice here is the least supplied domain of each covered weak
formal. We prove stability under arbitrary additional contributions
which respect those caps, and equivalence of the decision and the
path judgment. Construction of the original use graph, the collected
formal slots and completeness of the blocker list are separate premises.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakKeys

open Region (Lower)
open WeakDisplays (Mask Emits lower supply)
open AssociatedBounds (atom normal_atom)
open Fresh (Base)

structure Input where
  g : Graph
  seed : Array Lower
  formal : List Nat
  shared : List Nat
  blocked : List Nat
  src : Nat

def Input.low (s : Input) (i : Nat) := s.seed[i]?.getD Lower.empty

def Pin (s : Input) (j : Nat) :=
  Path s.g s.src j ∧ j ∈ s.shared ∧ j ∈ s.formal ∧ ∃ t, Emits s.g s.low j t

def Ready (s : Input) :=
  (∀ i ∈ s.blocked, ¬Path s.g s.src i) ∧
  (∀ i ∈ s.formal, Path s.g s.src i → ∃ j, Pin s j ∧ Path s.g j i)

abbrev Extra := Nat → Lower.Tag → Prop

/-- Every additional producer is at a formal slot. All its tags
must satisfy every pin it flows into. -/
def Allowed (s : Input) (extra : Extra) :=
  ∀ i t, extra i t → i ∈ s.formal ∧
    ∀ j, Pin s j → Path s.g j i → Emits s.g s.low j t

def Value (s : Input) (extra : Extra) (t : Lower.Tag) :=
  Emits s.g s.low s.src t ∨ ∃ i, Path s.g s.src i ∧ extra i t

def Select (s : Input) (b : Base) :=
  Ready s ∧ ∀ extra, Allowed s extra → ∀ t, Value s extra t ↔ (atom b).Has t

variable {s : Input}

theorem stable (r : Ready s) (extra : Extra) (ok : Allowed s extra) (t : Lower.Tag) :
    Value s extra t ↔ Emits s.g s.low s.src t := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨i,p,v⟩)
  · exact h
  obtain ⟨j,pin,link⟩ := r.2 i (ok i t v).1 p
  obtain ⟨k,bound,path,known⟩ := (ok i t v).2 j pin link
  exact ⟨k,bound,pin.1.trans path,known⟩

/-- The caps are tight. Choosing a smaller one would exclude at
least one original producer of that formal. -/
theorem least {j : Nat} (pin : Pin s j) (limit : Lower.Tag → Prop)
    (incoming : ∀ k t, k < s.g.size → Path s.g j k → (s.low k).Has t → limit t) :
    (∃ t, Emits s.g s.low j t) ∧ ∀ t, Emits s.g s.low j t → limit t := by
  exact ⟨pin.2.2.2, fun t ⟨k,b,p,h⟩ => incoming k t b p h⟩

/-- A one-bit worklist with arbitrary starting points. -/
def seed (roots : List Nat) (i : Nat) : BitVec 1 := if i ∈ roots then 1 else 0
def reach (g : Graph) (roots : List Nat) :=
  let table := (Packed.solve g (seed roots)).table
  fun i => (Packed.read table i).getLsbD 0

theorem visited {g : Graph} (ok : Bounded g) (roots : List Nat) (i : Nat) :
    reach g roots i ↔ ∃ j, j < g.size ∧ j ∈ roots ∧ Path g j i := by
  simp only [reach,Packed.solve_iff ok,Packed.Has]
  have eq (j : Nat) : (seed roots j).getLsbD 0 ↔ j ∈ roots := by
    unfold seed
    split <;> simp_all
  simp only [eq]

theorem cost {g : Graph} (ok : Bounded g) (roots : List Nat) :
    ∃ n, n ≤ g.size + Local.arcCount g ∧
      Packed.Finishes g (Packed.initial g (seed roots)) n (Packed.solve g (seed roots)) := by
  simpa using Packed.linear ok (seed roots)

def pins (s : Input) (ws : Array Mask) :=
  let hit := reach s.g [s.src]
  s.shared.filter fun j =>
    hit j && decide (j ∈ s.formal) && supply ws j != Lower.empty

def ready (s : Input) (ws : Array Mask) :=
  let hit := reach s.g [s.src]
  let held := reach s.g (pins s ws)
  s.blocked.all (fun i => !hit i) && s.formal.all (fun i => !hit i || held i)

def decideKey (s : Input) (b : Base) :=
  let ws := lower s.g s.low
  ready s ws && decide (supply ws s.src = atom b)

variable (ok : Bounded s.g) (inside : s.src < s.g.size)
include ok inside

theorem hit_iff (i : Nat) : reach s.g [s.src] i ↔ Path s.g s.src i := by
  simp only [visited ok,List.mem_singleton]
  exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h, fun h => ⟨_,inside,rfl,h⟩⟩

theorem pin_iff (j : Nat) :
    j ∈ pins s (lower s.g s.low) ↔ Pin s j := by
  have exact := WeakDisplays.empty_iff _ (WeakDisplays.normal (lower s.g s.low) j)
  simp [pins, hit_iff ok inside, exact, WeakDisplays.supply_iff ok, Pin, and_comm, and_assoc,
    and_left_comm]

theorem ready_iff : ready s (lower s.g s.low) ↔ Ready s := by
  have held (i : Nat) :
      reach s.g (pins s (lower s.g s.low)) i ↔ ∃ j, Pin s j ∧ Path s.g j i := by
    rw [visited ok]
    simp only [pin_iff ok inside]
    exact ⟨fun ⟨j,_,p,h⟩ => ⟨j,p,h⟩, fun ⟨j,p,h⟩ => ⟨j,p.1.lt ok inside,p,h⟩⟩
  have absent (i : Nat) : reach s.g [s.src] i = false ↔ ¬ Path s.g s.src i := by
    rw [← hit_iff ok inside i]
    cases reach s.g [s.src] i <;> simp
  have implication (a : Bool) (P : Prop) : (a = false ∨ P) ↔ (a = true → P) := by
    cases a <;> simp
  simp only [ready,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    held,implication,hit_iff ok inside,Ready]
  simp only [absent]

/-- The executable test also rejects a receiver for which the
occurrences have no common authorized scalar key. -/
theorem decision (b : Base) : decideKey s b ↔ Select s b := by
  simp only [decideKey,Bool.and_eq_true,ready_iff ok inside,decide_eq_true_eq,Select]
  constructor
  · rintro ⟨h,key⟩
    refine ⟨h, ?_⟩
    intro e a t
    rw [stable h e a,← WeakDisplays.supply_iff ok, key]
  · rintro ⟨h,key⟩
    have empty : Allowed s (fun _ _ => False) := fun _ _ d => d.elim
    refine ⟨h, Lower.equal (WeakDisplays.normal _ _) (normal_atom b) fun t => ?_⟩
    rw [WeakDisplays.supply_iff ok,← stable h _ empty,key _ empty]


omit ok inside

abbrev Caps := List (Nat × Lower)

def plan (s : Input) (b : Base) : Option Caps :=
  let ws := lower s.g s.low
  if ready s ws && decide (supply ws s.src = atom b) then
    some ((pins s ws).map fun i => (i, supply ws i))
  else none

def check (s : Input) (b : Base) (caps : Option Caps) :=
  decide (s.src < s.g.size) && decide (s.seed.size = s.g.size) &&
    s.g.toList.all (fun line => line.all fun i => decide (i < s.g.size)) &&
    decide (plan s b = caps)

variable {b : Base} {caps : Option Caps}

private theorem valid (h : check s b caps) :
    Bounded s.g ∧ s.src < s.g.size ∧ plan s b = caps := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Array.all_toList,
    Array.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨start,_⟩,edges⟩,answer⟩ := h
  refine ⟨?_,start,answer⟩
  intro i j p
  have inBounds := source_lt p
  apply edges i inBounds j
  simpa [next,inBounds] using p

theorem accepted (h : check s b caps) : caps.isSome ↔ Select s b := by
  obtain ⟨bound,start,rfl⟩ := valid h
  rw [← decision bound start]
  simp [plan,decideKey]

theorem applied {out : Caps} (h : check s b (some out)) (j : Nat) (x : Lower) :
    (j,x) ∈ out ↔ Pin s j ∧ x.Normal ∧ ∀ t, x.Has t ↔ Emits s.g s.low j t := by
  obtain ⟨bound,start,values⟩ := valid h
  have chose : decideKey s b :=
    (decision bound start _).mpr ((accepted h).mp rfl)
  simp only [decideKey] at chose
  simp only [plan, chose, ite_true] at values
  obtain rfl := Option.some.inj values
  simp only [List.mem_map,Prod.mk.injEq,pin_iff bound start]
  constructor
  · rintro ⟨k,p,rfl,rfl⟩
    exact ⟨p,WeakDisplays.normal _ _,WeakDisplays.supply_iff bound _ _⟩
  · rintro ⟨p,nf,eq⟩
    refine ⟨_,p,rfl,Lower.equal (WeakDisplays.normal _ _) nf ?_⟩
    intro t
    rw [WeakDisplays.supply_iff bound,eq]


/-- All occurrences of the same method result in the module must
use the same concrete key. Joining the lists of pins only adds
requirements on future inputs. -/
theorem shared_iff (uses : List Input) (base : Base)
    (bounded : ∀ q ∈ uses, Bounded q.g ∧ q.src < q.g.size) :
    uses.all (fun q => decideKey q base) ↔
      ∀ q ∈ uses, Select q base := by
  rw [List.all_eq_true]
  exact forall_congr' fun q => forall_congr' fun mem =>
    decision (bounded q mem).1 (bounded q mem).2 base

theorem unique {x y : Base} (left : Select s x) (right : Select s y) : x = y := by
  have empty : Allowed s (fun _ _ => False) := fun _ _ d => d.elim
  have same := Lower.equal (normal_atom x) (normal_atom y) fun t =>
    (left.2 _ empty t).symm.trans (right.2 _ empty t)
  cases x <;> cases y <;> first | rfl | contradiction


namespace Late

open SchemeRow (Key)
open ProjectedFlow (Pass View)

/-- Only the body before return transport is checked against the
annotation. The contribution from a stored component is observed
after its own catches and crossings. -/
def fits (allowed : List Nat) (ops : List Key) :=
  ops.all fun k => allowed.contains k.1

def check (allowed : List Nat) (ops : List Key) (accept : Bool) :=
  fits allowed ops == accept

theorem checked {allowed : List Nat} {ops : List Key} {accept : Bool}
    (h : check allowed ops accept) :
    accept ↔ ∀ k ∈ ops, k.1 ∈ allowed := by
  simp only [check,beq_iff_eq] at h
  rw [← h]
  simp [fits]

/-- Earlier T3 checks remain necessary. The second check suffices
for the union with the unresolved contributions, including duplicate
origins. Source projection into the signed graph is a separate step. -/
theorem both {n : Nat} (coord : Nat → Fin n)
    {p : Pass} {b : GraphReplay.Boundaries} {vs : List View} {v : View}
    (original : GraphReplay.check p b vs) (body : v ∈ vs)
    {allowed : List Nat} {known : List Key} (early : fits allowed known)
    {answer : Bool} (actual : check allowed v.ops answer) :
    answer ↔ ∀ k, k ∈ known ∨
      SignedProjection.Emits coord p true p.seeds (v.row,k) → k.1 ∈ allowed := by
  have pass := checked actual
  simp [fits] at early
  constructor
  · rintro ok k (e | l)
    · exact early _ _ e
    · exact pass.mp ok k ((SignedProjection.concrete coord original body k).mpr l)
  · intro h
    exact pass.mpr fun k mem =>
      h k (.inr ((SignedProjection.concrete coord original body k).mp mem))

end Late

end Yulang.UnifiedInference.SccProjection.WeakKeys
