import Yulang.InstantiatedDispatch

/-!
# Evidence passed between specialized calls

A value at a call need not be scalar. A projected record field or the
**result type** of a callback can widen a use in the body, including
when the callback is never called. Retain type evidence, without forcing
arguments or inspecting closure bodies.

A single assignment `ξ` indexes all producers on both sides of a call.
`Info` remembers the tags contributed by a source under every such
assignment. The algorithm needs two bits per widened base. Their
meaning (`Correct`) is independent of traversal and of the actual
runtime branch. Transfer along a list of ports and saturation along
the body's edges preserve this relation. The input ports supplied by
the frontend are explicit.
-/
namespace Yulang.UnifiedInference.DispatchTransport

open SccProjection (Graph Bounded Path)
open SccProjection.Components (transpose)
open SccProjection.Broadcast (fromTranspose marks marked pops pop_bound)
open SccProjection.Region (Lower)
open AssociatedBounds DispatchRepresentation
open Fresh (Base)

variable {ι : Type}

abbrev Info (ι : Type) := (ι → Base) → Tag → Prop

def EmptyInfo : Info ι := fun _ _ => False

def plus (x y : Info ι) : Info ι := fun ξ t => x ξ t ∨ y ξ t

def localInfo (s : Source ι) : Info ι := fun ξ t => (s.atChoice ξ).Has t

structure Bits where
  hit : Bool
  excluded : Bool
  deriving DecidableEq, Repr

def zero : Bits := ⟨false,false⟩
def add (x y : Bits) : Bits := ⟨x.hit || y.hit, x.excluded || y.excluded⟩
def select (a : Bits) := a.hit && !a.excluded

/-- A low endpoint witnesses the chosen atom in every assignment.
A high endpoint detects anything not covered by that atom. -/
structure Correct (cap : ι → Base) (b : Base) (x : Info ι) (a : Bits) : Prop where
  hit : a.hit ↔ x (floor ∘ cap) (.scalar (bit b))
  upper : a.excluded = false ↔ ∀ t, x cap t → (atom b).Has t
  witness : x (floor ∘ cap) (.scalar (bit b)) →
    ∀ ξ, Admissible cap ξ → ∀ t, (atom b).Has t → x ξ t
  bounded : ∀ ξ, Admissible cap ξ → ∀ t, x ξ t → x cap t

variable {cap : ι → Base} {b : Base} {x y : Info ι} {a c : Bits}

theorem empty : Correct cap b EmptyInfo zero := by
  constructor <;> simp [EmptyInfo,zero]

theorem Correct.plus (hx : Correct cap b x a) (hy : Correct cap b y c) :
    Correct cap b (plus x y) (add a c) := by
  constructor
  · simp only [add, Bool.or_eq_true, hx.hit, hy.hit, DispatchTransport.plus]
  · rw [add, Bool.or_eq_false_iff, hx.upper, hy.upper]
    exact ⟨fun h t m => m.elim (h.1 t) (h.2 t),
      fun h => ⟨fun t m => h t (.inl m), fun t m => h t (.inr m)⟩⟩
  · rintro (h|h) ξ ok t m
    exact .inl (hx.witness h ξ ok t m)
    exact .inr (hy.witness h ξ ok t m)
  · rintro ξ ok t (m|m)
    exact .inl (hx.bounded ξ ok t m)
    exact .inr (hy.bounded ξ ok t m)

def encode (cap : ι → Base) (s : Source ι) (b : Base) : Bits :=
  ⟨contains (s.atChoice (floor ∘ cap)) b, exceeds (s.atChoice cap) b⟩

theorem producer (cap : ι → Base) (s : Source ι) (b : Base) :
    Correct cap b (localInfo s) (encode cap s b) := by
  refine ⟨Iff.rfl, fits, ?_, ?_⟩
  · intro yes ξ ok t m
    have h := covers_atom (v := s.atChoice (floor ∘ cap)) (b := b) yes t m
    cases s with
    | fixed v => exact h
    | child j => exact atom_mono (floor_le (ok j)) t h
  · intro ξ ok t m
    cases s with
    | fixed v => exact m
    | child j => exact atom_mono (ok j) t m

def Exact (cap : ι → Base) (x : Info ι) (b : Base) :=
  ∀ ξ, Admissible cap ξ → ∀ t, x ξ t ↔ (atom b).Has t

theorem Correct.iff_exact (h : Correct cap b x a) :
    select a ↔ Exact cap x b := by
  rw [select, Bool.and_eq_true, Bool.not_eq_true', h.hit, h.upper]
  constructor
  · rintro ⟨hlo,hhi⟩ ξ ok t
    exact ⟨fun m => hhi t (h.bounded ξ ok t m), h.witness hlo ξ ok t⟩
  · intro all
    exact ⟨(all _ (floor_admissible _) _).mpr ((atom_contains _ _).mpr (Base.refl b)),
      fun t => (all _ (cap_admissible _) t).mp⟩

abbrev Meaning (ι : Type) := Nat → Info ι
abbrev Data := Nat → Base → Bits

/-- Only the two wider numeric keys are stored. -/
def Models (cap : ι → Base) (n : Nat) (M : Meaning ι) (D : Data) :=
  ∀ i, i < n → ∀ b, Wider b → Correct cap b (M i) (D i b)

def union (M N : Meaning ι) : Meaning ι := fun i => plus (M i) (N i)
def combine (D E : Data) : Data := fun i b => add (D i b) (E i b)

variable {g : Graph} {n m : Nat} {M N : Meaning ι} {D E : Data}

theorem Models.combine (h : Models cap n M D) (h' : Models cap n N E) :
    Models cap n (union M N) (combine D E) :=
  fun i j b w => (h i j b w).plus (h' i j b w)

def reach (g : Graph) (M : Meaning ι) : Meaning ι :=
  fun i ξ t => ∃ j, Path g i j ∧ M j ξ t

def spread (rev : Graph) (D : Data) (b : Base) : Marks :=
  ⟨fromTranspose rev (fun j => (D j b).hit), fromTranspose rev (fun j => (D j b).excluded)⟩

def pass (rev : Graph) (D : Data) : Table :=
  ⟨spread rev D .float, spread rev D .rat⟩

def atPort (t : Table) (i : Nat) (b : Base) : Bits :=
  let v := if b = .float then t.float else t.rat
  ⟨v.hit[i]?.getD false, v.excluded[i]?.getD false⟩

theorem Models.spread (ok : Bounded g) (h : Models cap g.size M D) :
    Models cap g.size (reach g M) (atPort (pass (transpose g) D)) := by
  intro i hi b w
  have unpack : atPort (pass (transpose g) D) i b =
      ⟨(marks g (fun j => (D j b).hit))[i]?.getD false,
       (marks g (fun j => (D j b).excluded))[i]?.getD false⟩ := by
    rcases w with rfl|rfl <;> rfl
  rw [unpack]
  have each {j} (path : Path g i j) := h j (path.lt ok hi) b w
  constructor
  · simp only [marked _ ok hi]
    exact ⟨fun ⟨j,p,v⟩ => ⟨j,p,(each p).hit.mp v⟩,
      fun ⟨j,p,v⟩ => ⟨j,p,(each p).hit.mpr v⟩⟩
  · simp only [← Bool.not_eq_true, marked _ ok hi]
    constructor
    · rintro no t ⟨j,p,m⟩
      exact (each p).upper.mp (Bool.eq_false_iff.mpr fun y => no ⟨j,p,y⟩) t m
    · rintro below ⟨j,p,bad⟩
      exact (Bool.eq_false_iff.mp ((each p).upper.mpr fun t m => below t ⟨j,p,m⟩)) bad
  · rintro ⟨j,p,v⟩ ξ ok' t m
    exact ⟨j,p,(each p).witness v ξ ok' t m⟩
  · rintro ξ ok' t ⟨j,p,v⟩
    exact ⟨j,p,(each p).bounded ξ ok' t v⟩

/-- A method may have several arguments using the very same quantified
name. Interface entries name the caller port first, the body port second. -/
abbrev Links := List (Nat × Nat)

def Valid (m n : Nat) (links : Links) :=
  ∀ l ∈ links, l.1 < m ∧ l.2 < n

def transport (links : Links) (M : Meaning ι) : Meaning ι :=
  fun i ξ t => ∃ j, (j,i) ∈ links ∧ M j ξ t

def fill (n : Nat) (links : Links) (D : Data) (b : Base) : Array Bits :=
  links.foldr (fun (j,i) xs => xs.modify i (add (D j b) ·)) (Array.replicate n zero)

private theorem filled (n : Nat) (links : Links) (D : Data) (b : Base) :
    (fill n links D b).size = n := by
  induction links with
  | nil => simp [fill]
  | cons a xs ih => simp [fill] at ih ⊢; exact ih

def send (n : Nat) (links : Links) (D : Data) : Data :=
  let f := fill n links D .float
  let r := fill n links D .rat
  fun i b => (if b = .float then f else r)[i]?.getD zero

theorem Models.send {links : Links} (h : Models cap m M D) (valid : Valid m n links) :
    Models cap n (transport links M) (send n links D) := by
  intro i hi b w
  have atB : DispatchTransport.send n links D i b = (fill n links D b)[i]?.getD zero := by
    rcases w with rfl|rfl <;> rfl
  rw [atB]
  clear atB
  induction links with
  | nil =>
    have none : transport [] M i = EmptyInfo := by funext ξ t; simp [transport, EmptyInfo]
    rw [none]
    simpa [fill,Array.getElem?_replicate,hi] using (empty (cap := cap) (b := b))
  | cons a rest ih =>
    obtain ⟨j,k⟩ := a
    have ready : j < m := (valid (j,k) (by simp)).1
    specialize ih (fun l mem => valid l (.tail _ mem))
    have step : fill n ((j,k)::rest) D b = (fill n rest D b).modify k (add (D j b) ·) := rfl
    rw [step,Array.getElem?_modify]
    by_cases e : k = i
    · subst k
      have same : transport ((j,i)::rest) M i = plus (M j) (transport rest M i) := by
        funext ξ t
        simp [transport,plus,or_and_right,exists_or]
      have lt : i < (fill n rest D b).size := by rwa [filled]
      rw [same, ite_eq_left rfl]
      simpa [lt] using (h j ready b w).plus ih
    · have same : transport ((j,k)::rest) M i = transport rest M i := by
        funext ξ t
        simp [transport,Ne.symm e]
      rw [same, ite_eq_right e]
      exact ih

/-- Declarative meaning of a call on an instantiated body. Reachability is
computed over the union of local producers and all inputs. -/
def body (q : Query ι) (M : Meaning ι) : Meaning ι :=
  reach q.graph (union (localInfo ∘ q.terms) M)

/-- Share the reverse graph and local pass across all applications. -/
def run (c : InstantiatedDispatch.Cache) (D : Data) : Data :=
  let inputs := pass c.rev D
  combine (atPort c.base) (atPort inputs)

theorem Models.run {q : Query ι} (h : Models q.cap q.graph.size M D)
    (ok : Bounded q.graph) :
    Models q.cap q.graph.size (body q M) (run (InstantiatedDispatch.prepare q) D) := by
  have localProof : Models q.cap q.graph.size (localInfo ∘ q.terms)
      (fun i b => encode q.cap (q.terms i) b) :=
    fun _ _ _ _ => producer ..
  have split : body q M = union (reach q.graph (localInfo ∘ q.terms)) (reach q.graph M) := by
    funext i ξ t
    simp [body, union, reach, plus, and_or_left, exists_or]
  rw [split]
  exact (localProof.spread ok).combine (h.spread ok)

/-- A new caller can itself be an instantiated callee. Bindings supplied
locally (e.g. exact runtime scalar tags) are combined with all incoming
ports before starting the second sweep. -/
theorem Models.call {q : Query ι} {links : Links} (parent : Models q.cap m M D)
    (values : Models q.cap q.graph.size N E)
    (mapping : Valid m q.graph.size links) (ok : Bounded q.graph) :
    Models q.cap q.graph.size
      (body q (union (transport links M) N))
      (DispatchTransport.run (InstantiatedDispatch.prepare q)
        (DispatchTransport.combine (DispatchTransport.send q.graph.size links D) E)) :=
  ((parent.send mapping).combine values).run ok

def key (D : Data) (i : Nat) :=
  if select (D i .float) then some Base.float
  else if select (D i .rat) then some Base.rat
  else none

private theorem unique {r s : Base} (u : Exact cap x r) (v : Exact cap x s) : r = s := by
  have eq := Lower.equal (normal_atom r) (normal_atom s)
    fun t => (u cap (cap_admissible _) t).symm.trans (v cap (cap_admissible _) t)
  cases r <;> cases s <;> first | rfl | contradiction

theorem Models.key_iff (h : Models cap n M D) {i : Nat} (lt : i < n) (b : Base) :
    key D i = some b ↔ Wider b ∧ Exact cap (M i) b := by
  have wide := (h i lt .float (.inl rfl)).iff_exact
  have rat := (h i lt .rat (.inr rfl)).iff_exact
  unfold key
  split
  · next f =>
    have w := wide.mp f
    exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .float ∧ Exact cap (M i) .float
      from ⟨.inl rfl, w⟩), fun x => congrArg some (unique w x.2)⟩
  · next f =>
    split
    · next r =>
      have w := rat.mp r
      exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .rat ∧ Exact cap (M i) .rat
        from ⟨.inr rfl, w⟩), fun x => congrArg some (unique w x.2)⟩
    · next r =>
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl | rfl, w⟩
      · exact f (wide.mpr w)
      · exact r (rat.mpr w)

/-- This covers the implementation's effect and the converted datum,
not only the associated nominal output. -/
theorem Models.faithful (h : Models cap n M D) {i : Nat} (lt : i < n) (found : key D i = some b)
    {ξ : ι → Base} (ok : Admissible cap ξ) {result : Base}
    (ty : ∀ t, M i ξ t ↔ (atom result).Has t)
    {α β γ} {v : Item α} (actual : M i ξ (.scalar (bit v.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b v) ∧ use convert dispatch (attach b v) = dispatch result (convert result v) := by
  have fixed := ((h.key_iff lt b).mp found).2 ξ ok
  have eq := Lower.equal (normal_atom b) (normal_atom result) fun t =>
    (fixed t).symm.trans (ty t)
  have same : result = b := by cases b <;> cases result <;> first | rfl | contradiction
  rw [same]
  exact ⟨(atom_contains _ _).mp ((fixed _).mp actual), rfl⟩

/-- The body sweep does not visit the caller's graph. It reads two bits
per key for each interface link. No paths are copied into the callee. -/
def visits (g : Graph) (D : Data) (b : Base) :=
  pops g (fun i => (D i b).hit) + pops g (fun i => (D i b).excluded)

theorem work (ok : Bounded g) (D : Data) :
    visits g D .float + visits g D .rat ≤ 4 * (g.size + SccProjection.Local.arcCount g + 1) := by
  unfold visits
  have u := pop_bound (fun i => (D i .float).hit) ok
  have v := pop_bound (fun i => (D i .float).excluded) ok
  have w := pop_bound (fun i => (D i .rat).hit) ok
  have x := pop_bound (fun i => (D i .rat).excluded) ok
  omega

/-- A stored alias opens the same variables under new names. The
intermediate scheme is a partial function from its published IDs to
caller ports. Following it once per retained link avoids expanding
the graph or copying any body. -/
def rebind (fresh : Nat → Option Nat) (links : Links) : Links :=
  links.filterMap fun (id, dst) => (fresh id).map (·,dst)

theorem rebind_iff {fresh : Nat → Option Nat} {links : Links} {src dest : Nat} :
    (src,dest) ∈ rebind fresh links ↔ ∃ j, (j,dest) ∈ links ∧ fresh j = some src := by
  simp [rebind, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨a,_,e,_,f,rfl,rfl⟩ => ⟨a,e,f⟩,
    fun ⟨j,e,f⟩ => ⟨j,_,e,_,f,rfl,rfl⟩⟩

def opened (fresh : Nat → Option Nat) (M : Meaning ι) : Meaning ι :=
  fun j ξ t => ∃ i, fresh j = some i ∧ M i ξ t

theorem through_alias (fresh : Nat → Option Nat) (links : Links) (M : Meaning ι) :
    transport (rebind fresh links) M = transport links (opened fresh M) := by
  funext i ξ t
  apply propext
  constructor
  · rintro ⟨p,link,mem⟩
    obtain ⟨j,edge,r⟩ := rebind_iff.mp link
    exact ⟨j,edge,p,r,mem⟩
  · rintro ⟨j,edge,p,r,mem⟩
    exact ⟨p,rebind_iff.mpr ⟨j,edge,r⟩,mem⟩

theorem Models.rebind {fresh : Nat → Option Nat} {links : Links}
    (parent : Models cap m M D) (valid : Valid m n (rebind fresh links)) :
    Models cap n (transport links (opened fresh M))
      (DispatchTransport.send n (DispatchTransport.rebind fresh links) D) := by
  rw [← through_alias]
  exact parent.send valid

/-- If there is no possible hit at a widened key, exclusion bits
alone cannot select it. This is a local shortcut. Exclusions must still
be sent to a later call if that body can contribute a new witness. -/
def Cold (n : Nat) (D : Data) :=
  ∀ i, i < n → ∀ b, Wider b → (D i b).hit = false

theorem Cold.combine (h : Cold n D) (h' : Cold n E) : Cold n (combine D E) := by
  intro i hi b w
  simp [DispatchTransport.combine, add, h i hi b w, h' i hi b w]

theorem Cold.spread (ok : Bounded g) (h : Cold g.size D) :
    Cold g.size (atPort (pass (transpose g) D)) := by
  intro i hi b w
  have unpack : (atPort (pass (transpose g) D) i b).hit =
      (marks g (fun j => (D j b).hit))[i]?.getD false := by
    rcases w with rfl|rfl <;> rfl
  rw [unpack, ← Bool.not_eq_true, marked _ ok hi]
  rintro ⟨j,p,y⟩
  exact Bool.eq_false_iff.mp (h j (p.lt ok hi) b w) y

theorem Cold.skip (h : Cold n D) {i : Nat} (hi : i < n) : key D i = none := by
  simp [key,select,h i hi .float (.inl rfl), h i hi .rat (.inr rfl)]

/-- Negative fields in the stored arrow acquire fresh interface IDs.
Re-expose each source using all names returned by the same scalar
projection as the public type. Repeated paths or IDs are harmless. -/
def projected (names : Nat → List Nat) (links : Links) : Links :=
  links.flatMap fun (j,i) => (names j).map (·,i)

def published (names : Nat → List Nat) (M : Meaning ι) : Meaning ι :=
  fun j ξ t => ∃ p ∈ names j, M p ξ t

theorem projected_iff {names : Nat → List Nat} {links : Links} {p i : Nat} :
    (p,i) ∈ projected names links ↔ ∃ j, (j,i) ∈ links ∧ p ∈ names j := by
  simp only [projected, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨j,k⟩, e, q, a, h⟩
    cases h
    exact ⟨j,e,a⟩
  · rintro ⟨j,e,a⟩
    exact ⟨(j,i),e,p,a,rfl⟩

theorem through_projection (names : Nat → List Nat) (links : Links) (M : Meaning ι) :
    transport (projected names links) M = transport links (published names M) := by
  funext i ξ t
  apply propext
  constructor
  · rintro ⟨p,link,mem⟩
    obtain ⟨j,edge,r⟩ := projected_iff.mp link
    exact ⟨j,edge,p,r,mem⟩
  · rintro ⟨j,edge,p,r,mem⟩
    exact ⟨p,projected_iff.mpr ⟨j,edge,r⟩,mem⟩

theorem Models.alias {names : Nat → List Nat} {fresh : Nat → Option Nat} {links : Links}
    (parent : Models cap m M D) (valid : Valid m n (DispatchTransport.rebind fresh (projected names links))) :
    Models cap n (transport links (published names (opened fresh M)))
      (DispatchTransport.send n (DispatchTransport.rebind fresh (projected names links)) D) := by
  rw [← through_projection]
  exact parent.rebind valid

end Yulang.UnifiedInference.DispatchTransport
