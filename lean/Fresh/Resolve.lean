import Fresh.Deferred
import Fresh.Associated

namespace Fresh.Deferred
open Flow Chain Associated Companion

structure Catalog where
  lib : Library
  returnsValue : Nat → String → Bool

def Catalog.decls (d : Catalog) : Declarations := ⟨d.lib.scope, d.returnsValue⟩

/-- The observed slot, intermediate dots, and last dot are recorded before
    solving the group. An unbound receiver denotes the generalizable input. -/
structure Query where
  slot : Nat
  keys : List String
  last : String

inductive Plan where
  | known (receiver : Result) (last : String)
  | qualified (scheme : Schema)

def hole : Result → Bool
  | .leaf _ => true
  | _ => false

/-- A terminal role in the earlier solver must have a fixed result. -/
def supported (d : Catalog) (s : Result) (k : String) : Bool :=
  match s with
  | .nominal o _ =>
    match d.lib.member o k with
    | some _ => true
    | none =>
      match Qualified.unique (d.lib.scope.roles k) with
      | some i => !(d.returnsValue i k)
      | none => false
  | _ => true

def freeze (d : Catalog) (last : String) (s : Result) (ks : List String) : Option Plan :=
  if hole s then (generalizePath d.decls last ks).map .qualified
  else
    match ks with
    | [] => if supported d s last then some (.known s last) else none
    | k :: rest => (advance d.lib k s).bind fun v => freeze d last v rest

/-- Internal method constraints must actually fire. A blocked internal dot
    cannot be silently discarded when exporting the final query. -/
def discharged (lib : Library) (s : State) (r : Rule) : Bool :=
  match r.rhs with
  | .dot .. => (read lib s r.rhs).isSome
  | _ => true

def resolve (d : Catalog) (q : Query) (rs : List Rule) : Option Plan := do
  let s ← solveGroup d.lib rs
  if rs.all (discharged d.lib s) then
    freeze d q.last ((s q.slot).getD (.leaf ())) q.keys
  else none

structure CallSite where
  site : Site
  value : Nat → Input → Nat → Input

def CallSite.table (c : CallSite) : InstanceTable :=
  ⟨c.site.visible none, c.value⟩

def execute (d : Catalog) (cs : List CallSite) : Plan → Option (List Evidence)
  | .known s k => (finish d.lib s k (cs.map CallSite.site)).map (List.map Evidence.last)
  | .qualified schema => cs.mapM fun c => instantiate c.table c.site.arg schema

def inferGroup (d : Catalog) (q : Query) (rs : List Rule) (cs : List CallSite) :=
  (resolve d q rs).bind (execute d cs)

inductive Frozen (d : Catalog) (last : String) : Result → List String → Plan → Prop where
  | unknown : Binds d.decls last ks schema →
      Frozen d last (.leaf ()) ks (.qualified schema)
  | known : hole s = false → supported d s last = true →
      Frozen d last s [] (.known s last)
  | step : advance d.lib k s = some v → Frozen d last v ks p →
      Frozen d last s (k :: ks) p

theorem freeze_exact (d last s ks p) :
    freeze d last s ks = some p ↔ Frozen d last s ks p := by
  constructor
  · induction ks generalizing s with
    | nil =>
      rw [freeze]
      split
      · rename_i h
        cases s <;> simp [hole] at h
        intro e
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
        exact .unknown ((binds_exact _ _ _ _).mp hb)
      · rename_i h
        split
        · rename_i ok; intro e; cases e; exact .known (by simpa using h) ok
        · intro e; contradiction
    | cons k ks ih =>
      rw [freeze]
      split
      · rename_i h
        cases s <;> simp [hole] at h
        intro e
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
        exact .unknown ((binds_exact _ _ _ _).mp hb)
      · intro e
        obtain ⟨v, hv, he⟩ := Option.bind_eq_some_iff.mp e
        exact .step hv (ih v he)
  · intro h
    induction h with
    | unknown h => rw [freeze.eq_def]; simp [hole, (binds_exact _ _ _ _).mpr h]
    | known h ok => rw [freeze]; simp [h, ok]
    | @step k s v ks p hv _ ih =>
      have no : hole s = false := by cases s <;> simp_all [hole, advance]
      rw [freeze]; simp [no, hv, ih]

theorem resolve_exact (d q rs p) :
    resolve d q rs = some p ↔
      ∃ s, (Closed d.lib rs s ∧ ∀ t, Closed d.lib rs t → Extends s t) ∧
        (∀ r ∈ rs, discharged d.lib s r = true) ∧
        Frozen d q.last ((s q.slot).getD (.leaf ())) q.keys p := by
  simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, solve_exact,
    List.all_eq_true]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  split
  · rename_i h; rw [freeze_exact]; exact ⟨fun f => ⟨h, f⟩, And.right⟩
  · rename_i h; simp only [h, false_and]; simp

theorem group_order (d q cs) {rs us : List Rule} (same : ∀ r, r ∈ rs ↔ r ∈ us) :
    inferGroup d q rs cs = inferGroup d q us cs := by
  have all (s) : rs.all (discharged d.lib s) = us.all (discharged d.lib s) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, same]
  simp only [inferGroup, resolve, solve_order d.lib same, all]

theorem tail_bound {d k s ks b} (f : Frozen d k s ks (.qualified b)) :
    ∃ rest, Binds d.decls k rest b := by
  induction ks generalizing s with
  | nil => cases f with | unknown h => exact ⟨_, h⟩
  | cons _ _ ih =>
    cases f with
    | unknown h => exact ⟨_, h⟩
    | step _ h => exact ih h

inductive Calls (d : Catalog) (k : String) (b : Schema) :
    List CallSite → List Evidence → Prop where
  | nil : Calls d k b [] []
  | cons : Satisfies d.decls k c.table c.site.arg b e → Calls d k b cs es →
      Calls d k b (c :: cs) (e :: es)

theorem execute_qualified_exact {d : Catalog} {k ks b} (hb : Binds d.decls k ks b)
    (cs es) : execute d cs (.qualified b) = some es ↔ Calls d k b cs es := by
  simp only [execute]
  induction cs generalizing es with
  | nil =>
    constructor
    · intro h; change some [] = some es at h; cases h; constructor
    · intro h; cases h; rfl
  | cons c cs ih =>
    constructor
    · simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq]
      rintro ⟨e, he, tail, ht, rfl⟩
      exact .cons ((instance_path hb _ _ _).mp he) ((ih _).mp ht)
    · intro h
      cases h with
      | cons he ht =>
        rw [List.mapM_cons, (instance_path hb _ _ _).mpr he, (ih _).mpr ht]
        rfl

theorem qualified_exact {d q rs b} (resolved : resolve d q rs = some (.qualified b))
    (cs es) : inferGroup d q rs cs = some es ↔ Calls d q.last b cs es := by
  obtain ⟨_, _, _, f⟩ := (resolve_exact _ _ _ _).mp resolved
  obtain ⟨_, hb⟩ := tail_bound f
  simp only [inferGroup, resolved, Option.bind_some]
  exact execute_qualified_exact hb cs es

theorem known_exact {d q rs s k} (resolved : resolve d q rs = some (.known s k)) (cs) :
    inferGroup d q rs cs =
      (inferChain d.lib (asTerm s) [] k (cs.map CallSite.site)).map
        (List.map Evidence.last) := by
  simp [inferGroup, resolved, execute, inferChain, result_asTerm, follow]

end Fresh.Deferred
