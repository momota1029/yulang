import Fresh.Recursive

namespace Fresh.Feedback
open Flow Chain Companion Qualified Deferred

/-- A fixed evidence context for one group. Candidates match the entire family
    C a uniformly. Their associated value may use the parameter a. -/
structure Context where
  catalog : Catalog
  visible : Nat → Owner → List Nat
  value : Nat → Owner → Nat → Term 0

inductive Ticket where
  | direct
  | associated (role impl : Nat)
  deriving DecidableEq, Repr

/-- Only the input head and name participate in selection. In particular there
    is no argument for a previously inferred destination. -/
def choose (c : Context) (o : Owner) (k : String) : Option (Ticket × Term 0) :=
  match c.catalog.lib.member o k with
  | some (.producer b) => some (.direct, b)
  | some (.structural _) => none
  | none => do
    let i ← unique (c.catalog.lib.scope.roles k)
    if c.catalog.returnsValue i k then
      let j ← unique (c.visible i o)
      return (.associated i j, c.value i o j)
    else none

/-- Adapter for internal edges only. The exported query keeps the original
    declaration table and the caller-side rules of Deferred.freeze. -/
private def edges (c : Context) : Library where
  scope := c.catalog.lib.scope
  member o k := (choose c o k).map fun (_, b) => .producer b

def step (c : Context) (k : String) : Result → Option (Ticket × Result)
  | .nominal o x => (choose c o k).map fun (id, b) => (id, plug x (result b))
  | .field j x => if j = k then some (.direct, x) else none
  | .leaf _ => none

/-- Reference rules evaluate the chosen body on the receiver payload. -/
inductive Step (c : Context) (k : String) : Result → Ticket → Result → Prop where
  | field : Step c k (.field k x) .direct x
  | member : c.catalog.lib.member o k = some (.producer b) →
      Step c k (.nominal o x) .direct (evaluate Fin.elim0 x b)
  | role : c.catalog.lib.member o k = none →
      Only (c.catalog.lib.scope.roles k) i → c.catalog.returnsValue i k = true →
      Only (c.visible i o) j →
      Step c k (.nominal o x) (.associated i j) (evaluate Fin.elim0 x (c.value i o j))

theorem step_exact (c k x id y) : step c k x = some (id, y) ↔ Step c k x id y := by
  constructor
  · cases x with
    | leaf => intro h; contradiction
    | field j v =>
      by_cases e : j = k
      · subst j; simp [step]; rintro rfl rfl; exact .field
      · simp [step, e]
    | nominal o v =>
      cases hm : c.catalog.lib.member o k with
      | some m =>
        cases m with
        | structural => simp [step, choose, hm]
        | producer b =>
          simp [step, choose, hm, result_exact]
          rintro rfl rfl; exact .member hm
      | none =>
        simp only [step, choose, hm, Option.map_eq_some_iff,
          Option.bind_eq_bind, Option.bind_eq_some_iff]
        rintro ⟨p, ⟨i, hi, hp⟩, he⟩
        split at hp
        · rename_i hv
          obtain ⟨j, hj, eq⟩ := Option.bind_eq_some_iff.mp hp
          cases eq
          simp [result_exact] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .role hm ((unique_exact _ _).mp hi) hv ((unique_exact _ _).mp hj)
        · contradiction
  · intro h
    cases h with
    | field => simp [step]
    | member h => simp [step, choose, h, result_exact]
    | role hm hi hv hj =>
      simp [step, choose, hm, (unique_exact _ _).mpr hi, hv, (unique_exact _ _).mpr hj,
        result_exact]

private theorem erase (c k x) : advance (edges c) k x = (step c k x).map Prod.snd := by
  cases x with
  | leaf => rfl
  | field j v => by_cases h : j = k <;> simp [advance, step, h]
  | nominal o v => cases h : choose c o k <;> simp [advance, step, edges, h]

private theorem advance_iff (c k x y) :
    advance (edges c) k x = some y ↔ ∃ id, Step c k x id y := by
  rw [erase]
  simp only [Option.map_eq_some_iff, ← step_exact]
  constructor
  · rintro ⟨⟨id,z⟩, h, rfl⟩; exact ⟨id, h⟩
  · rintro ⟨id, h⟩; exact ⟨(id, y), h, rfl⟩

/-- Finite support for a slot, independent of the scheduling algorithm. -/
inductive Grounded (c : Context) (g : Group) : Nat → Result → Prop where
  | seed : (⟨i, .seed e⟩ : Rule) ∈ constraints g → Grounded c g i (result e)
  | copy : (⟨i, .copy j⟩ : Rule) ∈ constraints g →
      Grounded c g j v → Grounded c g i v
  | dot : (⟨i, .dot j k⟩ : Rule) ∈ constraints g →
      Grounded c g j x → Step c k x ticket v → Grounded c g i v

def solve (c : Context) (g : Group) : Option State :=
  solveGroup (edges c) (constraints g)

private theorem in_closed {c g s i v}
    (closed : Closed (edges c) (constraints g) s) (h : Grounded c g i v) :
    s i = some v := by
  induction h with
  | seed mem => exact closed _ mem _ rfl
  | copy mem _ ih => exact closed _ mem _ ih
  | dot mem _ hs ih =>
    apply closed _ mem
    exact Option.bind_eq_some_iff.mpr ⟨_, ih, (advance_iff _ _ _ _).mpr ⟨_, hs⟩⟩

theorem grounded_exact {c g s} (ok : solve c g = some s) (i v) :
    s i = some v ↔ Grounded c g i v := by
  have closed := ((Deferred.solve_exact _ _ _).mp ok).1
  constructor
  · have eq : s = stable (edges c) (constraints g) := by
      simp only [solve, solveGroup] at ok
      split at ok
      · cases ok; rfl
      · contradiction
    rw [eq]
    apply stable_induction (edges c) (constraints g) (Grounded c g)
    rintro t ⟨dst, rhs⟩ mem prev y h
    cases rhs with
    | seed e =>
      change some (result e) = some y at h
      cases h; exact .seed mem
    | copy j => exact .copy mem (prev j y h)
    | dot j k =>
      simp only [Deferred.read, Option.bind_eq_some_iff, advance_iff] at h
      obtain ⟨x, hx, id, hs⟩ := h
      exact .dot mem (prev j x hx) hs
  · exact in_closed closed

theorem solve_iff (c g s) :
    solve c g = some s ↔ ∀ i v, s i = some v ↔ Grounded c g i v := by
  refine ⟨fun h => grounded_exact h, fun exactAt => ?_⟩
  apply (Deferred.solve_exact _ _ _).mpr
  constructor
  · rintro ⟨i, rhs⟩ mem y he
    apply (exactAt i y).mpr
    cases rhs with
    | seed e =>
      change some (result e) = some y at he
      cases he; exact .seed mem
    | copy j => exact .copy mem ((exactAt j y).mp he)
    | dot j k =>
      simp only [Deferred.read, Option.bind_eq_some_iff, advance_iff] at he
      obtain ⟨x, hx, id, hs⟩ := he
      exact .dot mem ((exactAt j x).mp hx) hs
  · intro t closed i v h
    exact in_closed closed ((exactAt i v).mp h)

/-- U may also include downstream consumers whose only inputs are in U. -/
def Unsupported (g : Group) (U : Nat → Prop) : Prop :=
  ∀ r ∈ constraints g, U r.dst → match r.rhs with
    | .seed _ => False
    | .copy j | .dot j _ => U j

theorem no_self_support {c g s U} (ok : solve c g = some s) (cycle : Unsupported g U)
    {i} (inside : U i) : s i = none := by
  cases h : s i with
  | none => rfl
  | some v =>
    exfalso
    have hg := (grounded_exact ok i v).mp h
    clear h
    induction hg with
    | seed mem => exact cycle _ mem inside
    | copy mem _ ih => exact ih (cycle _ mem inside)
    | dot mem _ _ ih => exact ih (cycle _ mem inside)

/-- A solved group exposes the evidence for every internal dot, keyed by
    the receiver slot and name. This does not select a new role at a call. -/
def witness (c : Context) (s : State) (j : Nat) (k : String) :=
  (s j).bind (step c k)

theorem witness_exact {c g s} (ok : solve c g = some s) (j k id y) :
    witness c s j k = some (id, y) ↔
      ∃ x, Grounded c g j x ∧ Step c k x id y := by
  simp only [witness, Option.bind_eq_some_iff, grounded_exact ok, step_exact]

def Complete (c : Context) (g : Group) : Prop :=
  ∀ i j k, (⟨i, .dot j k⟩ : Rule) ∈ constraints g →
    ∃ x id y, Grounded c g j x ∧ Step c k x id y

private theorem complete_iff {c g s} (ok : solve c g = some s) :
    (constraints g).all (discharged (edges c) s) = true ↔ Complete c g := by
  rw [List.all_eq_true]
  constructor
  · intro h i j k mem
    have hh := h _ mem
    simp only [discharged, Deferred.read, Option.isSome_iff_exists, Option.bind_eq_some_iff,
      advance_iff, grounded_exact ok] at hh
    obtain ⟨y, x, hg, id, he⟩ := hh
    exact ⟨x, id, y, hg, he⟩
  · rintro h ⟨i, rhs⟩ mem
    cases rhs with
    | seed | copy => rfl
    | dot j k =>
      obtain ⟨x, id, y, hg, he⟩ := h i j k mem
      simp only [discharged, Deferred.read, Option.isSome_iff_exists, Option.bind_eq_some_iff,
        advance_iff, grounded_exact ok]
      exact ⟨y, x, hg, id, he⟩

/-- Retain the state so internal dictionaries remain accessible via witness. -/
def resolve (c : Context) (q : Query) (g : Group) : Option (State × Plan) :=
  match solve c g with
  | none => none
  | some s =>
    if (constraints g).all (discharged (edges c) s) then
      (freeze c.catalog q.last ((s q.slot).getD (.leaf ())) q.keys).map (Prod.mk s)
    else none

def infer (c : Context) (q : Query) (g : Group) (cs : List CallSite) :=
  (resolve c q g).bind fun (_, p) => execute c.catalog cs p

theorem resolve_exact (c q g s p) :
    resolve c q g = some (s, p) ↔
      (∀ i v, s i = some v ↔ Grounded c g i v) ∧ Complete c g ∧
      Frozen c.catalog q.last ((s q.slot).getD (.leaf ())) q.keys p := by
  cases h : solve c g with
  | none => simp [resolve, ← solve_iff, h]
  | some t =>
    cases ok : (constraints g).all (discharged (edges c) t) with
    | false =>
      have no : ¬Complete c g := fun yes => by rw [(complete_iff h).mpr yes] at ok; contradiction
      simp only [resolve, h, ok]; simp [no]
    | true =>
      have done := (complete_iff h).mp ok
      simp only [resolve, ← solve_iff, h, ok, ↓reduceIte, done, true_and]
      simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨b, hb, rfl, rfl⟩
        exact ⟨rfl, (freeze_exact _ _ _ _ _).mp hb⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨_, (freeze_exact _ _ _ _ _).mpr hp, rfl, rfl⟩

theorem resolve_order (c q) {g h : Group} (same : ∀ f, f ∈ g ↔ f ∈ h) :
    resolve c q g = resolve c q h := by
  have mem (r) : r ∈ constraints g ↔ r ∈ constraints h := by
    simp only [constraints, List.mem_flatMap, same]
  have all (s) : (constraints g).all (discharged (edges c) s) =
      (constraints h).all (discharged (edges c) s) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem]
  simp only [resolve, solve, solve_order (edges c) mem, all]

end Fresh.Feedback
