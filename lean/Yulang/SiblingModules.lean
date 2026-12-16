import Yulang.OpenedNames

/-! §2.1–4. Resolve ordered sibling modules together, from an empty
directory. Exported names and imported aliases denote absolute levels in
one block. Only a value declaration allocates a level. -/
namespace Yulang.UnifiedInference.QualifiedExecution.SiblingModules

open FieldInference (Term Program Layout shapes)
open WithScope (Scope resolve)
open LexicalFiles (UsesOnly)
open Reexports (Entry Table read)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

-- none = my, some false = our, some true = pub
abbrev Access := Option Bool

structure Value (n : Nat) (Key Atom : Type) where
  name : Nat
  access : Access
  rhs : Term n Key Atom

inductive Import (Owner : Type) where
  | named (owner : Owner) (source name : Nat) (access : Access)
  | glob (owner : Owner) (exceptNames : List Nat)

abbrev Use := Import Nat

structure UnitSource (Owner : Type) (n : Nat) (Key Atom : Type) where
  band : Nat
  imports : List (Import Owner)
  values : List (Value n Key Atom)

abbrev UnitDecl := UnitSource Nat

structure View where
  band : Nat
  names : Table

abbrev Directory := Nat → Option View

structure Header where
  named : Scope := fun _ => none
  globs : List Scope := []
  exposed : Table := fun _ => none

def lookup (h : Header) (k : Nat) : Option Nat :=
  h.named k <|> OpenedNames.unique (h.globs.filterMap (· k))

theorem glob_exact (h : Header) (k i : Nat) (absent : h.named k = none) :
    lookup h k = some i ↔
      (∃ g ∈ h.globs, g k = some i) ∧ ∀ g ∈ h.globs, ∀ j, g k = some j → j = i := by
  simp [lookup, absent, OpenedNames.unique_exact, List.mem_filterMap]
  grind

private def widthAt (t : Table) (k level : Nat) (wide : Bool) :=
  match t k with
  | none => some wide
  | some old => if old.origin = level then some (old.wide || wide) else none

def publish (t : Table) (k level : Nat) : Access → Option Table
  | none => some t
  | some wide => do
    let width ← widthAt t k level wide
    return fun x => if x = k then some ⟨level,width⟩ else t x

theorem merge (t : Table) (k i : Nat) (a b : Bool) (old : t k = some ⟨i,a⟩) :
    publish t k i (some b) =
      some (fun x => if x = k then some ⟨i,a || b⟩ else t x) := by
  simp [publish, widthAt, old]

def Header.add (dir : Directory) (band : Nat) (locals : List Nat) (h : Header) :
    Use → Option Header
  | .glob owner skip => do
    let view ← dir owner
    let g : Scope := fun k => if k ∈ skip then none else read view.names (band != view.band) k
    return { h with globs := g :: h.globs }
  | .named owner src k access => do
    let view ← dir owner
    let i ← read view.names (band != view.band) src
    guard (k ∉ locals && (h.named k).all (· == i))
    let t ← publish h.exposed k i access
    return { h with named := fun x => if x = k then some i else h.named x, exposed := t }

def header (dir : Directory) (u : UnitDecl n Key Atom) :=
  u.imports.foldlM (Header.add dir u.band (u.values.map Value.name)) ({} : Header)

/-- Do not fall through to a glob while the local declaration is pending. -/
def start (h : Header) (ds : List (Value n Key Atom)) : Scope :=
  fun k => if k ∈ ds.map Value.name then none else lookup h k

def index (size : Nat) (s : Scope) : Scope := fun k => do
  let i ← s k
  if i < size then some (size - 1 - i) else none

theorem index_exact (size : Nat) (s : Scope) (k j : Nat) :
    index size s k = some j ↔ ∃ i, s k = some i ∧ i + j + 1 = size := by
  unfold index
  cases e : s k with
  | none => simp
  | some i => simp; omega

def emit (size : Nat) (s : Scope) (t : Table) : List (Value n Key Atom) →
    Option (List (Term n Key Atom) × Scope × Table)
  | [] => some ([],s,t)
  | d :: ds => do
    let rhs ← resolve (index size s) 0 d.rhs
    let t' ← publish t d.name size d.access
    let (more, locals, exports) ← emit (size+1) (fun k => if k = d.name then some size else s k) t' ds
    return (rhs :: more, locals, exports)

def compile (dir : Directory) (size : Nat) (u : UnitDecl n Key Atom) := do
  let h ← header dir u
  emit size (start h u.values) h.exposed u.values

def load (dir : Directory) (size : Nat) : List (Nat × UnitDecl n Key Atom) →
    Option (List (Term n Key Atom) × Directory)
  | [] => some ([],dir)
  | (name,u) :: us => do
    guard (dir name).isNone
    let (here, _, t) ← compile dir size u
    let (rest, final) ← load (fun k => if k = name then some ⟨u.band,t⟩ else dir k)
      (size + here.length) us
    return (here ++ rest,final)

abbrev Units (n : Nat) (Key Atom : Type) := List (Nat × UnitDecl n Key Atom)

def link (us : Units n Key Atom) (entry : UnitDecl n Key Atom) (client : Term n Key Atom) :
    Option (Program n Key Atom) := do
  let (prev,dir) ← load (fun _ => none) 0 us
  let (here,s,_) ← compile dir prev.length entry
  let out ← resolve (index (prev.length + here.length) s) 0 client
  return (prev ++ here).foldr Program.bind (.last out)

def Public (ds : List (Value n Key Atom)) (i : Nat) : Prop :=
  ∃ d, ds[i]? = some d ∧ d.access.isSome = true

theorem Public.keep {ds : List (Value n Key Atom)} {i : Nat}
    (h : Public ds i) (more : List (Value n Key Atom)) : Public (ds ++ more) i := by
  obtain ⟨d, hd, ha⟩ := h
  exact ⟨d, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).choose], ha⟩

def Honest (ds : List (Value n Key Atom)) (t : Table) :=
  ∀ k e, t k = some e → Public ds e.origin

def Authentic (ds : List (Value n Key Atom)) (dir : Directory) :=
  ∀ key v, dir key = some v → Honest ds v.names

theorem Honest.keep {ds : List (Value n Key Atom)} {t : Table} (h : Honest ds t)
    (more : List (Value n Key Atom)) : Honest (ds ++ more) t :=
  fun k e atKey => (h k e atKey).keep more

theorem Honest.readable {ds : List (Value n Key Atom)} {t : Table} (h : Honest ds t)
    {b : Bool} {k i : Nat} (ok : read t b k = some i) : Public ds i := by
  obtain ⟨e, he, eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · cases Option.some.inj eq
    exact h k e he
  · contradiction

theorem published {ds : List (Value n Key Atom)} {t out : Table} {k i : Nat} {a : Access}
    (h : Honest ds t) (source : a.isSome = true → Public ds i)
    (ok : publish t k i a = some out) : Honest ds out := by
  cases a with
  | none => cases Option.some.inj ok; exact h
  | some b =>
    rw [publish] at ok
    obtain ⟨w, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    intro x e hx
    dsimp only at hx
    split at hx
    · cases Option.some.inj hx
      exact source rfl
    · exact h x e hx

def Imports (prev : List (Value n Key Atom)) (s : Scope) :=
  ∀ k i, s k = some i → Public prev i

structure Proper (prev : List (Value n Key Atom)) (h : Header) : Prop where
  named : Imports prev h.named
  globs : ∀ g ∈ h.globs, Imports prev g
  exposed : Honest prev h.exposed

theorem Proper.lookup {prev : List (Value n Key Atom)} {h : Header}
    (safe : Proper prev h) : Imports prev (SiblingModules.lookup h) := by
  intro k i ok
  cases present : h.named k with
  | some j =>
    simp [SiblingModules.lookup, present] at ok
    subst j
    exact safe.named _ _ present
  | none =>
    obtain ⟨⟨g, hg, found⟩, _⟩ := (glob_exact h k i present).mp ok
    exact safe.globs g hg k i found

theorem header_honest {prev : List (Value n Key Atom)} {dir : Directory}
    (hd : Authentic prev dir) (band : Nat) (locals : List Nat) (us : List Use)
    (h out : Header) (base : Proper prev h)
    (ok : us.foldlM (Header.add dir band locals) h = some out) :
    Proper prev out := by
  induction us generalizing h with
  | nil => cases Option.some.inj ok; exact base
  | cons u us ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    apply ih middle _ rest
    cases u with
    | glob owner skip =>
      rw [Header.add] at first
      obtain ⟨v, found, eq⟩ := Option.bind_eq_some_iff.mp first
      cases Option.some.inj eq
      refine ⟨base.named, ?_, base.exposed⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | member
      · intro k i visible
        dsimp only at visible
        split at visible
        · contradiction
        · exact (hd owner v found).readable visible
      · exact base.globs _ member
    | named owner name k a =>
      rw [Header.add] at first
      obtain ⟨v, found, rest⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨i, permitted, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨t, put, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      have source := (hd owner v found).readable permitted
      refine ⟨?_, base.globs, published base.exposed (fun _ => source) put⟩
      intro x j hit
      dsimp only at hit
      split at hit
      · cases Option.some.inj hit
        exact source
      · exact base.named _ _ hit

theorem prepared {prev : List (Value n Key Atom)} {dir : Directory}
    (base : Authentic prev dir) (u : UnitDecl n Key Atom) (h : Header)
    (ok : header dir u = some h) : Proper prev h := by
  apply header_honest base u.band (u.values.map Value.name) u.imports {} h _ ok
  constructor
  · intro k i; simp
  · simp
  · intro k e; simp

def Within (size : Nat) (t : Term n Key Atom) := UsesOnly (· < size) 0 t

theorem bounded (size : Nat) (s : Scope) (term result : Term n Key Atom) (depth : Nat)
    (ok : resolve (index size s) depth term = some result) :
    UsesOnly (· < size) depth result := by
  induction term generalizing depth result with
  | var i =>
    rw [resolve] at ok
    split at ok
    · cases Option.some.inj ok
      exact Or.inl (by assumption)
    · obtain ⟨j, found, eq⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨_, _, bound⟩ := (index_exact ..).mp found
      subst result
      simp only [UsesOnly]
      omega
  | head | lit => cases Option.some.inj ok; trivial
  | _ =>
    simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    grind [UsesOnly]

def Scoped : Nat → List (Term n Key Atom) → Prop
  | _, [] => True
  | size, x :: xs => Within size x ∧ Scoped (size+1) xs

theorem append_scoped (size : Nat) (xs ys : List (Term n Key Atom))
    (a : Scoped size xs) (b : Scoped (size + xs.length) ys) : Scoped size (xs ++ ys) := by
  induction xs generalizing size with
  | nil => simpa using b
  | cons x xs ih =>
    rw [Scoped] at a
    exact ⟨a.1, ih _ a.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

-- Every source position has its own binder. The index used for the
-- initializer counts precisely the declarations which precede it.
def Ordered (size : Nat) (ds : List (Value n Key Atom)) (ts : List (Term n Key Atom)) :=
  ∀ i d, ds[i]? = some d → ∃ s rhs,
    resolve (index (size+i) s) 0 d.rhs = some rhs ∧ ts[i]? = some rhs

theorem Ordered.append {size : Nat} {xs ys : List (Value n Key Atom)}
    {a b : List (Term n Key Atom)} (len : a.length = xs.length)
    (left : Ordered size xs a) (right : Ordered (size + xs.length) ys b) :
    Ordered size (xs ++ ys) (a ++ b) := by
  intro i d found
  rw [List.getElem?_append] at found
  simp only [List.getElem?_append, len]
  split at found
  · rename_i h
    simpa [h] using left _ _ found
  · rename_i h
    have eq : size + xs.length + (i - xs.length) = size + i := by omega
    simpa [h,eq] using right _ _ found

theorem emit_checked (prev ds : List (Value n Key Atom)) (s : Scope) (t : Table)
    (ts : List (Term n Key Atom)) (locals : Scope) (out : Table)
    (base : Honest prev t)
    (ok : emit prev.length s t ds = some (ts, locals, out)) :
    ts.length = ds.length ∧ Scoped prev.length ts ∧ Ordered prev.length ds ts ∧ Honest (prev ++ ds) out := by
  induction ds generalizing prev s t ts with
  | nil =>
    simp [emit] at ok
    obtain ⟨rfl, _, rfl⟩ := ok
    simpa [Scoped, Ordered] using base
  | cons d ds ih =>
    rw [emit] at ok
    obtain ⟨rhs, found, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t', put, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨more, names, publicView⟩, next, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    have honest : Honest (prev ++ [d]) t' :=
      published (base.keep [d]) (fun access => ⟨d, by simp, access⟩) put
    have h := ih (prev ++ [d]) _ t' more honest (by simpa using next)
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at h
    refine ⟨by simp [h.1], ⟨bounded _ _ _ _ 0 found, h.2.1⟩, ?_, h.2.2.2⟩
    intro i decl atI
    cases i with
    | zero =>
      cases Option.some.inj atI
      exact ⟨s,rhs,found,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at atI
      simpa only [List.getElem?_cons_succ,
        show prev.length + 1 + i = prev.length + i.succ by omega] using h.2.2.1 _ _ atI

theorem compile_checked (prev : List (Value n Key Atom)) (dir : Directory)
    (u : UnitDecl n Key Atom) (ts : List (Term n Key Atom)) (locals : Scope) (out : Table)
    (base : Authentic prev dir) (ok : compile dir prev.length u = some (ts,locals,out)) :
    ts.length = u.values.length ∧ Scoped prev.length ts ∧
    Ordered prev.length u.values ts ∧ Honest (prev ++ u.values) out := by
  obtain ⟨h, first, rest⟩ := Option.bind_eq_some_iff.mp ok
  apply emit_checked _ _ _ _ _ _ _ _ rest
  exact (prepared base u h first).exposed

-- A lookup outside the local prefix of a module must resolve to a
-- declaration which was actually exported by an earlier module.
theorem external_origin (prev : List (Value n Key Atom)) (dir : Directory)
    (u : UnitDecl n Key Atom) (ts : List (Term n Key Atom)) (locals : Scope) (out : Table)
    (base : Authentic prev dir) (ok : compile dir prev.length u = some (ts,locals,out))
    (k i : Nat) (readLocal : locals k = some i) (foreign : i < prev.length) : Public prev i := by
  obtain ⟨h, first, rest⟩ := Option.bind_eq_some_iff.mp ok
  have walk (ds : List (Value n Key Atom)) (size : Nat) (s : Scope) (t : Table)
      (body : List (Term n Key Atom)) (hit : emit size s t ds = some (body,locals,out))
      (hi : i < size) : s k = some i := by
    induction ds generalizing size s t body with
    | nil =>
      simp [emit] at hit
      rw [hit.2.1]
      exact readLocal
    | cons d ds ih =>
      rw [emit] at hit
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨more, _, _⟩, step, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj eq
      have earlier := ih _ _ _ more step (by omega)
      split at earlier
      · have := Option.some.inj earlier; omega
      · exact earlier
  have earlier := walk _ _ _ _ _ rest foreign
  unfold start at earlier
  split at earlier
  · contradiction
  · exact (prepared base u _ first).lookup _ _ earlier

def values (us : Units n Key Atom) := us.flatMap (fun p => p.2.values)

theorem load_checked (prev : List (Value n Key Atom)) (dir : Directory)
    (us : Units n Key Atom) (ts : List (Term n Key Atom)) (out : Directory)
    (base : Authentic prev dir) (ok : load dir prev.length us = some (ts,out)) :
    ts.length = (values us).length ∧ Scoped prev.length ts ∧
    Ordered prev.length (values us) ts ∧ Authentic (prev ++ values us) out := by
  induction us generalizing dir prev ts with
  | nil =>
    simp [load] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simpa [values, Scoped, Ordered] using base
  | cons item us ih =>
    obtain ⟨name,u⟩ := item
    rw [load] at ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨here,s,t⟩, first, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨more,d⟩, next, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    obtain ⟨len, scope, order, ht⟩ := compile_checked _ _ _ _ _ _ base first
    rw [len, ← List.length_append] at next
    have auth : Authentic (prev ++ u.values)
        (fun k => if k = name then some ⟨u.band,t⟩ else dir k) := by
      intro k v hv
      dsimp only at hv
      split at hv
      · cases Option.some.inj hv
        exact ht
      · exact (base k v hv).keep _
    obtain ⟨count, hscope, suffixOrder, final⟩ := ih _ _ more auth next
    simp only [values, List.flatMap_cons, List.length_append, List.append_assoc] at *
    exact ⟨by omega, append_scoped _ _ _ scope (by rwa [len]), order.append len suffixOrder, final⟩

def Closed (ds : List (Value n Key Atom)) (program : Program n Key Atom) :=
  ∃ ts result, program = ts.foldr Program.bind (.last result) ∧
    ts.length = ds.length ∧ Scoped 0 ts ∧ Ordered 0 ds ts ∧ Within ds.length result

def Linked (us : Units n Key Atom) (entry : UnitDecl n Key Atom)
    (client : Term n Key Atom) (program : Program n Key Atom) :=
  Closed (values us ++ entry.values) program ∧
  ∃ prev dir here s t,
    load (fun _ => none) 0 us = some (prev,dir) ∧
    compile dir prev.length entry = some (here,s,t) ∧
    Authentic (values us) dir ∧ Honest (values us ++ entry.values) t ∧
    (∀ k i, s k = some i → i < prev.length → Public (values us) i) ∧
    UsesOnly (fun k => ∃ i, s k = some i ∧ i < prev.length + here.length) 0 client

theorem linked (us : Units n Key Atom) (entry : UnitDecl n Key Atom)
    (client : Term n Key Atom) (program : Program n Key Atom)
    (ok : link us entry client = some program) : Linked us entry client program := by
  obtain ⟨⟨prev, dir⟩, modules, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨here, s, t⟩, localOk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨out, found, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  obtain ⟨len, valid, order, hd⟩ := load_checked [] _ _ _ _ (by intro k v; simp) modules
  rw [List.nil_append] at hd
  have localOk' := localOk
  rw [len] at localOk'
  obtain ⟨len', valid', hereOrder, ht⟩ := compile_checked _ _ _ _ _ _ hd localOk'
  have good := bounded _ _ _ _ 0 found
  refine ⟨⟨prev ++ here, out, rfl, by simp [len,len'], append_scoped _ _ _ valid ?_,
    order.append len (by simpa), ?_⟩,
    prev, dir, here, s, t, modules, localOk, hd, ht, ?_, ?_⟩
  · simpa [len]
  · rwa [List.length_append, ← len, ← len']
  · rw [len]
    exact external_origin _ _ _ _ _ _ hd localOk'
  · apply (LexicalFiles.resolve_exact client (index (prev.length + here.length) s) _ _ 0).mp
    · exact Option.isSome_iff_exists.mpr ⟨_, found⟩
    · intro k
      simp only [Option.isSome_iff_exists, index_exact]
      constructor
      · rintro ⟨j, i, hi, bound⟩
        exact ⟨i, hi, by omega⟩
      · rintro ⟨i, hi, bound⟩
        exact ⟨prev.length + here.length - 1 - i, i, hi, by omega⟩

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)
  (us : Units n Key Atom) (entry : UnitDecl n Key Atom) (client : Term n Key Atom)

def infer : Option (Artifact δ Γ α) :=
  (link us entry client).bind fun body =>
  QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx requires us entry client = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ body, Linked us entry client body ∧
      QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩ = some out) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨body, done, checked⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨body, linked us entry client body done, checked⟩,
    QualifiedExecution.sound δ p Γ ctx ⟨requires, .finish body⟩ out σ c env depth valid checked typed inputs⟩

end Yulang.UnifiedInference.QualifiedExecution.SiblingModules
