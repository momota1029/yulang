import Yulang.LexicalFiles

/-! §2.2–4. Resolved, explicitly named value reexports. Names include
their namespaces. The destination file contributes the original public
declarations. No alias allocates a binding or re-evaluates an initializer. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Reexports

open FileSearch
open FileModules (Body exports)
open WithScope (resolve Scope)
open LexicalFiles (UsesOnly)
open FieldInference (Term Program Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

structure Alias where
  source : Nat
  name : Nat
  wide : Bool

/-- The origin is an original export name, unique in the selected
file. A wide entry is visible beyond the current band (`pub`). -/
structure Entry where
  origin : Nat
  wide : Bool
  deriving DecidableEq

abbrev Table := Nat → Option Entry

def read (t : Table) (external : Bool) : Scope := fun name => do
  let e ← t name
  if !external || e.wide then some e.origin else none

def add (t : Table) (a : Alias) : Option Table := do
  let e ← t a.source
  let granted := a.wide
  let width ← match t a.name with
    | none => some granted
    | some old => if old.origin = e.origin then some (old.wide || granted) else none
  return fun k => if k = a.name then some ⟨e.origin, width⟩ else t k

theorem merge (t : Table) (a : Alias) (e old : Entry)
    (src : t a.source = some e) (prev : t a.name = some old)
    (same : old.origin = e.origin) :
    add t a = some (fun k => if k = a.name then
      some ⟨e.origin, old.wide || a.wide⟩ else t k) := by
  simp [add, src, prev, same]

theorem conflict (t : Table) (a : Alias) (e old : Entry)
    (src : t a.source = some e) (prev : t a.name = some old)
    (diff : old.origin ≠ e.origin) : add t a = none := by
  simp [add, src, prev, diff]

theorem add_exact (t t' : Table) (a : Alias) (ok : add t a = some t')
    (external : Bool) (k i : Nat) :
    read t' external k = some i ↔ read t external k = some i ∨
      (k = a.name ∧ read t false a.source = some i ∧ (!external || a.wide) = true) := by
  cases src : t a.source with
  | none => simp [add, src] at ok
  | some e =>
    cases prev : t a.name with
    | none =>
      simp [add, src, prev] at ok
      subst t'
      by_cases h : k = a.name
      · subst k
        cases external <;> cases a.wide <;> simp [read, src, prev]
      · simp [read, h]
    | some old =>
      by_cases same : old.origin = e.origin
      · rw [merge t a e old src prev same] at ok
        cases ok
        by_cases h : k = a.name
        · subst k
          cases external <;> cases hw : old.wide <;> cases a.wide <;> simp [read, src, prev, same, hw]
        · simp [read, h]
      · rw [conflict t a e old src prev same] at ok
        contradiction

section
variable (names : List Nat) (wide : Nat → Bool)

/-- The dependency order is supplied by import resolution. Private
names are absent from names, so they cannot seed a reexport. -/
private def build : List Alias → Option Table
  | [] => some fun k => if k ∈ names then some ⟨k, wide k⟩ else none
  | a :: rest => (build rest).bind fun t => add t a

def table (aliases : List Alias) : Option Table := build names wide aliases.reverse

/-- Independent route semantics, newest alias first. A resolved source
is visible inside the band. The new name has its own visibility. -/
def RouteTo : Bool → List Alias → Nat → Nat → Prop
  | external, [], k, i => k ∈ names ∧ (!external || wide k) = true ∧ k = i
  | external, a :: rest, k, i => RouteTo external rest k i ∨
      (k = a.name ∧ RouteTo false rest a.source i ∧ (!external || a.wide) = true)

theorem table_exact (aliases : List Alias) (t : Table) (ok : table names wide aliases = some t)
    (external : Bool) (k i : Nat) :
    read t external k = some i ↔ RouteTo names wide external aliases.reverse k i := by
  unfold table at ok
  generalize aliases.reverse = rev at *
  induction rev generalizing t external k with
  | nil =>
    simp [build] at ok
    subst t
    by_cases h : k ∈ names <;> cases external <;> cases hw : wide k <;> simp [read, RouteTo, h, hw]
  | cons a rest ih =>
    rw [build] at ok
    obtain ⟨before,h,step⟩ := Option.bind_eq_some_iff.mp ok
    rw [add_exact before t a step, ih before _ _ h, ih before _ _ h, RouteTo]

theorem origin (external : Bool) (rev : List Alias) (k i : Nat)
    (ok : RouteTo names wide external rev k i) :
    i ∈ names := by
  induction rev generalizing external k with
  | nil => rw [RouteTo] at ok; exact ok.2.2 ▸ ok.1
  | cons a rest ih =>
    rw [RouteTo] at ok
    exact ok.elim (ih external k) (fun h => ih false a.source h.2.1)

theorem retained (aliases : List Alias) (t : Table) (ok : table names wide aliases = some t)
    (external : Bool) (k : Nat) (initial : k ∈ names) (visible : (!external || wide k) = true) :
    read t external k = some k := by
  apply (table_exact _ _ _ _ ok ..).mpr
  induction aliases.reverse with
  | nil => exact ⟨initial,visible,rfl⟩
  | cons _ _ ih => exact Or.inl ih


end

variable (disk : Disk (Body n Key Atom)) (entry : Path) (root : File (Body n Key Atom))
  (path : List String) (wide : Nat → Bool) (aliases : List Alias) (external : Bool) (client : Term n Key Atom)

def link : Option (Program n Key Atom) := do
  let (frames, dest) ← FileSearch.trace disk [] true entry root path
  guard (∀ ds ∈ dest.body :: frames, (exports ds).Nodup)
  let t ← table (exports dest.body) wide aliases
  let target ← resolve (read t external) 0 client
  WithScope.emit target (LexicalFiles.lookup []) (LexicalFiles.lookup [])
    (LexicalFiles.inherited frames ++ dest.body)

def Linked (p : Program n Key Atom) : Prop :=
  ∃ frames dest t target, Chain disk [] true entry root dest path frames ∧
    (∀ ds ∈ dest.body :: frames, (exports ds).Nodup) ∧
    table (exports dest.body) wide aliases = some t ∧
    resolve (read t external) 0 client = some target ∧
    LexicalFiles.Elaborates target [] [] (LexicalFiles.inherited frames ++ dest.body) p

theorem link_exact (p : Program n Key Atom) :
    link disk entry root path wide aliases external client = some p ↔
      Linked disk entry root path wide aliases external client p := by
  simp only [link, Linked, bind, Option.bind_eq_some_iff, Prod.exists, trace_exact]
  simp [guard, LexicalFiles.emit_exact, and_assoc, ← exists_and_left]

theorem exported (p : Program n Key Atom)
    (ok : link disk entry root path wide aliases external client = some p) :
    ∃ dest, Route disk [] true entry root dest path ∧
      UsesOnly (fun k => ∃ i, RouteTo (exports dest.body) wide external aliases.reverse k i)
        0 client := by
  obtain ⟨frames,dest,t,target,chain,_,built,resolved,_⟩ := (link_exact ..).mp ok
  have found := (trace_exact ..).mpr chain
  refine ⟨dest, (follow_exact ..).mp (by simp [follow, found]), ?_⟩
  apply (LexicalFiles.resolve_exact client (read t external) _ _ 0).mp
  · simp [resolved]
  · intro k
    simp only [Option.isSome_iff_exists, table_exact _ _ _ _ built]

/-- Reexporting even a computed value produces the same reference to the
same initialized slot as its origin. No new let or generalization appears. -/
theorem selected (k : Nat) (p : Program n Key Atom)
    (ok : link disk entry root path wide aliases external (.var k) = some p) :
    ∃ frames dest i slot, Chain disk [] true entry root dest path frames ∧
      RouteTo (exports dest.body) wide external aliases.reverse k i ∧
      i ∈ exports dest.body ∧
      LexicalFiles.link disk entry root path (.var i) = some p ∧
      FileModules.install (LexicalFiles.inherited frames ++ dest.body)
        (LexicalFiles.lookup []) i = some slot ∧ FileModules.last p = .var slot := by
  obtain ⟨frames,dest,t,target,chain,unique,built,resolved,emitted⟩ := (link_exact ..).mp ok
  simp [resolve, Option.map_eq_some_iff] at resolved
  obtain ⟨i, found, rfl⟩ := resolved
  have route := (table_exact _ _ _ _ built _ _ _).mp found
  have generated := (LexicalFiles.emit_exact ..).mpr emitted
  obtain ⟨slot, atSlot, done⟩ := FileModules.selected _ _ _ _ _ generated
  exact ⟨frames,dest,i,slot,chain,route,origin _ _ _ _ _ _ route,
    (LexicalFiles.link_exact ..).mpr ⟨frames,dest,chain,unique,emitted⟩,atSlot,done⟩

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)

def infer : Option (Artifact δ Γ α) :=
  (link disk entry root path wide aliases external client).bind fun body =>
    QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer disk entry root path wide aliases external client δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ body, Linked disk entry root path wide aliases external client body ∧
      QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩ = some out) ∧
    (∃ dest, Route disk [] true entry root dest path ∧
      UsesOnly (fun k => ∃ i, RouteTo (exports dest.body) wide external aliases.reverse k i)
        0 client) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨body, found, checked⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨body, (link_exact ..).mp found, checked⟩,
    exported _ _ _ _ _ _ _ _ _ found,
    QualifiedExecution.sound δ p Γ ctx ⟨requires, .finish body⟩ out σ c env depth valid checked typed inputs⟩

end Yulang.UnifiedInference.QualifiedExecution.Reexports
