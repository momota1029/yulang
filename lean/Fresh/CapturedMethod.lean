import Fresh.Recursive

/-!
One dot path on a captured receiver. The recursive functions all take
the same outer parameter. A leaf denotes that parameter only when the
group actually derives it. The inner let cannot quantify this parameter.
-/
namespace Fresh.CapturedMethod
open Flow Chain Deferred Associated

/-- Freeze the interpretation before any substitution at the enclosing
    scope. A missing lower bound cannot establish a capture. -/
def select (d : Catalog) (g : Group) (q : Query) : Option Plan := do
  let rs := constraints g
  let s ← solveGroup d.lib rs
  if rs.all (discharged d.lib s) then
    let t ← s q.slot
    freeze d q.last t q.keys
  else none

/-- The enclosing instantiation supplies one visibility context. The
    receiver input is taken from the shared assignment, not a call site. -/
structure Context where
  visible : Option Companion.Owner → Nat → Input → List Nat
  value : Nat → Input → Nat → Input

def Context.atInput (w : Context) (x : Input) : CallSite := ⟨⟨x, w.visible⟩, w.value⟩

def discharge (d : Catalog) (p : Plan) (c : CallSite) : Option Evidence := do
  let [a] ← execute d [c] p | none
  return a

def resolveAt (d : Catalog) (g : Group) (q : Query) (c : CallSite) :=
  (select d g q).bind fun p => discharge d p c

def Grounded (d : Catalog) (g : Group) (i : Nat) (t : Result) :=
  ∃ s, (Model d.lib g s ∧ ∀ u, Model d.lib g u → Extends s u) ∧
    (∀ r ∈ constraints g, discharged d.lib s r = true) ∧ s i = some t

def Selected (d : Catalog) (g : Group) (q : Query) (p : Plan) :=
  ∃ t, Grounded d g q.slot t ∧ Frozen d q.last t q.keys p

theorem select_exact (d g q p) :
    select d g q = some p ↔ Selected d g q p := by
  simp only [select, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Deferred.solve_exact, model_exact, List.all_eq_true, Selected, Grounded]
  constructor
  · rintro ⟨s, hs, h⟩
    split at h
    · rename_i done
      obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨t, ⟨s, hs, done, ht⟩, (freeze_exact _ _ _ _ _).mp hp⟩
    · contradiction
  · rintro ⟨t, ⟨s, hs, done, ht⟩, hp⟩
    exact ⟨s, hs, by rw [ite_eq_left done, ht]; exact (freeze_exact _ _ _ _ _).mpr hp⟩

theorem select_order (d q) {g h : Group} (same : ∀ f, f ∈ g ↔ f ∈ h) :
    select d g q = select d h q := by
  have mem (r) : r ∈ constraints g ↔ r ∈ constraints h := by
    simp only [constraints, List.mem_flatMap, same]
  have all (s) : (constraints g).all (discharged d.lib s) =
      (constraints h).all (discharged d.lib s) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem]
  simp only [select, solve_order d.lib mem, all]

/-- A frozen role path is checked against its dictionary relation. A known
    receiver goes through the existing chain checker at the outer input. -/
def Served (d : Catalog) (last : String) (c : CallSite) : Plan → Evidence → Prop
  | .qualified b, a => Satisfies d.decls last c.table c.site.arg b a
  | .known s k, .last a => inferChain d.lib (asTerm s) [] k [c.site] = some [a]
  | .known .., .link .. => False

private theorem single (d p c a) :
    discharge d p c = some a ↔ execute d [c] p = some [a] := by
  unfold discharge
  cases execute d [c] p with
  | none => simp
  | some xs =>
    match xs with
    | [] | [_] | _ :: _ :: _ => simp

theorem discharge_exact {d g q p} (h : Selected d g q p) (c a) :
    discharge d p c = some a ↔ Served d q.last c p a := by
  rw [single]
  cases p with
  | qualified b =>
    obtain ⟨t, _, hf⟩ := h
    obtain ⟨_, hb⟩ := Deferred.tail_bound hf
    rw [execute_qualified_exact hb]
    constructor
    · intro hc; cases hc; assumption
    · exact fun serv => .cons serv .nil
  | known s k =>
    cases a <;> simp [execute, Served, inferChain, result_asTerm, follow]
    all_goals cases finish d.lib s k [c.site] with
    | none => simp
    | some xs =>
      match xs with
      | [] | [_] | _ :: _ :: _ => simp

theorem resolve_exact (d g q c a) :
    resolveAt d g q c = some a ↔
      ∃ p, Selected d g q p ∧ Served d q.last c p a := by
  simp only [resolveAt, Option.bind_eq_some_iff, select_exact]
  exact exists_congr fun _ => and_congr_right fun h => discharge_exact h c a

theorem fixed_binding {d : Catalog} {k r} (only : Qualified.Only (d.lib.scope.roles k) r) :
    Qualified.generalize d.lib.scope .var k =
      some (.role r (d.lib.scope.result r k)) := by
  have one := (Qualified.unique_exact _ _).mpr only
  unfold Qualified.generalize
  cases h : d.lib.scope.roles k with
  | nil => simp [h, Qualified.unique] at one
  | cons a as => simp [Qualified.lower, h ▸ one]

/-- A role selected while the outer slot is still abstract can only be
    discharged by a unique dictionary, even on a later record with field k. -/
theorem role_fixed {d : Catalog} {g i k r}
    (src : Grounded d g i (.leaf ())) (only : Qualified.Only (d.lib.scope.roles k) r)
    (fixed : d.returnsValue r k = false) :
    let b := Schema.last (.role r (d.lib.scope.result r k))
    select d g ⟨i, [], k⟩ = some (.qualified b) ∧
    ∀ c : CallSite, resolveAt d g ⟨i, [], k⟩ c =
      (Qualified.unique (c.site.visible none r c.site.arg)).map fun j =>
        Evidence.last ⟨.atom (d.lib.scope.result r k), some j⟩ := by
  intro b
  have pick := fixed_binding (d := d) only
  have plan : select d g ⟨i, [], k⟩ = some (.qualified b) :=
    (select_exact _ _ _ _).mpr ⟨_, src, .unknown (.fixed pick fixed)⟩
  refine ⟨plan, fun c => ?_⟩
  rw [resolveAt, plan]
  simp [discharge, execute, b, instantiate, Qualified.useAt, CallSite.table]
  cases Qualified.unique (c.site.visible none r c.site.arg) <;> rfl

/-- The same label is a projection if the group derived the field first. -/
theorem field_first {d : Catalog} {g i k}
    (src : Grounded d g i (.field k (.leaf ()))) (c : CallSite) :
    resolveAt d g ⟨i, [], k⟩ c = some (.last ⟨c.site.arg.ty, none⟩) := by
  have plan : select d g ⟨i, [], k⟩ = some (.known (.field k (.leaf ())) k) :=
    (select_exact _ _ _ _).mpr ⟨_, src, .known rfl rfl⟩
  rw [resolveAt, plan]
  change discharge d (.known (.field k (.leaf ())) k) c = _
  rw [single]
  change ((Qualified.inferLet d.lib.scope (.record k .var) k
    [c.site.atOwner none]).map (List.map Evidence.last)) = _
  simp only [Qualified.inferLet, Qualified.generalize, Qualified.lower, ↓reduceIte]
  rfl

/-- A known producer is selected regardless of the roles in scope.
    The payload can still depend on the outer slot. -/
theorem producer_first {d : Catalog} {g i o v k body shape}
    (src : Grounded d g i (.nominal o v))
    (member : d.lib.member o k = some (.producer body))
    (out : payload (plug v (result body)) = some shape) (c : CallSite) :
    resolveAt d g ⟨i, [], k⟩ c =
      some (.last ⟨(shape.fill c.site.arg).ty, none⟩) := by
  have plan : select d g ⟨i, [], k⟩ = some (.known (.nominal o v) k) :=
    (select_exact _ _ _ _).mpr ⟨_, src, .known rfl (by simp [supported, member])⟩
  simp [resolveAt, plan, discharge, execute, finish, member, out]

end Fresh.CapturedMethod
