import Fresh.Resolve

namespace Fresh.Deferred
open Flow Chain

/-- Return expressions of mutually recursive unary functions sharing one input.
    The branch condition has already been checked and is erased here. -/
inductive Body where
  | value (e : Term 0)
  | call (fn : Nat)
  | select (fn : Nat) (key : String)
  | branch (left right : Body)

abbrev Group := List (Nat × Body)

def generate (dst : Nat) : Body → List Rule
  | .value e => [⟨dst, .seed e⟩]
  | .call f => [⟨dst, .copy f⟩]
  | .select f k => [⟨dst, .dot f k⟩]
  | .branch a b => generate dst a ++ generate dst b

def constraints (g : Group) := g.flatMap fun (i, b) => generate i b

def inferRecursive (d : Catalog) (q : Query) (g : Group) (cs : List CallSite) :=
  inferGroup d q (constraints g) cs

def Produces (lib : Library) (s : State) (v : Result) : Body → Prop
  | .value e => result e = v
  | .call f => s f = some v
  | .select f k => ∃ t, s f = some t ∧ advance lib k t = some v
  | .branch a b => Produces lib s v a ∨ Produces lib s v b

def Model (lib : Library) (g : Group) (s : State) :=
  ∀ i b, (i, b) ∈ g → ∀ v, Produces lib s v b → s i = some v

private theorem generate_exact (lib s v dst b) :
    (∃ r ∈ generate dst b, read lib s r.rhs = some v ∧ r.dst = dst) ↔
      Produces lib s v b := by
  induction b with
  | branch a b ia ib =>
    simp only [generate, List.mem_append, Produces, ← ia, ← ib, or_and_right, exists_or]
  | _ => simp [generate, read, Produces, Option.bind_eq_some_iff]

private theorem destination {r dst b} (h : r ∈ generate dst b) : r.dst = dst := by
  induction b with
  | branch a b ia ib => exact (List.mem_append.mp h).elim ia ib
  | _ => simp [generate] at h; subst r; rfl

theorem model_exact (lib g s) : Closed lib (constraints g) s ↔ Model lib g s := by
  constructor
  · intro h i b mem v hv
    obtain ⟨r, hr, he, hd⟩ := (generate_exact lib s v i b).mpr hv
    exact hd ▸ h r (List.mem_flatMap.mpr ⟨(i,b), mem, hr⟩) v he
  · intro h r mem v hv
    obtain ⟨⟨i,b⟩, hi, hr⟩ := List.mem_flatMap.mp mem
    change r ∈ generate i b at hr
    rw [destination hr]
    exact h i b hi v ((generate_exact _ _ _ _ _).mp ⟨r, hr, hv, destination hr⟩)

theorem recursive_exact (d q g p) :
    resolve d q (constraints g) = some p ↔
      ∃ s, (Model d.lib g s ∧ ∀ t, Model d.lib g t → Extends s t) ∧
        (∀ r ∈ constraints g, discharged d.lib s r = true) ∧
        Frozen d q.last ((s q.slot).getD (.leaf ())) q.keys p := by
  simp only [resolve_exact, model_exact]

theorem recursive_order (d q cs) {g h : Group} (same : ∀ f, f ∈ g ↔ f ∈ h) :
    inferRecursive d q g cs = inferRecursive d q h cs := by
  apply group_order
  intro r
  simp only [constraints, List.mem_flatMap, same]

/-- A single frozen qualified schema describes all calls, including the
    empty list. Each call carries its own dictionary and output witnesses. -/
theorem recursive_qualified_exact (d q g b cs es) :
    (resolve d q (constraints g) = some (.qualified b) ∧
      inferRecursive d q g cs = some es) ↔
    ∃ s, (Model d.lib g s ∧ ∀ t, Model d.lib g t → Extends s t) ∧
      (∀ r ∈ constraints g, discharged d.lib s r = true) ∧
      Frozen d q.last ((s q.slot).getD (.leaf ())) q.keys (.qualified b) ∧
      Calls d q.last b cs es := by
  constructor
  · rintro ⟨hr, he⟩
    obtain ⟨s, leastModel, done, frozen⟩ := (recursive_exact _ _ _ _).mp hr
    exact ⟨s, leastModel, done, frozen, (qualified_exact hr _ _).mp he⟩
  · rintro ⟨s, leastModel, done, frozen, calls⟩
    have hr := (recursive_exact d q g (.qualified b)).mpr ⟨s, leastModel, done, frozen⟩
    exact ⟨hr, (qualified_exact hr _ _).mpr calls⟩

end Fresh.Deferred
