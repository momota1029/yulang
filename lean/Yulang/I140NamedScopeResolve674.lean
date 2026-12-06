import Yulang.I139DeclaredAstRelayAllRows673

/-!
# I-140: written module paths, ordered bindings, and independent resolution

Scope: one band; queries after local bindings; qualified paths and single-name
explicit imports (possibly renamed and re-exported). The import target is an
authored band-root path to a direct declaration. No glob or import chains.
The model does not add a language rule for unrepresented declaration forms.
-/
namespace Dots.I140.C674
open Dots.I139.C673 (UniqueHit pick)
abbrev Path := List String

inductive Access where
  | localOnly | band | outside
  deriving DecidableEq, Repr

structure Ref where
  qualifier : Path
  name : String
  deriving DecidableEq, Repr

/-- The represented receiver is a real one-argument function binding, with
an authored constant Boolean body. Bare receiver signatures are not syntax. -/
structure Receiver where
  name : String
  argumentType : Ref
  upper : Dots.I139.C673.UpperSyntax
  parameterName : String
  bodyLiteral : Bool
  deriving DecidableEq

structure Operation where
  name : String
  access : Access
  signature : Dots.I139.C673.OpType
  deriving DecidableEq

structure Family where
  name : String
  operations : List Operation
  deriving DecidableEq

inductive Decl where
  | receiver (d : Receiver)
  | nominal (d : Dots.I139.C673.NominalDecl)
  | family (d : Family)
  deriving DecidableEq

def Decl.name : Decl → String
  | .receiver d => d.name
  | .nominal d => d.name
  | .family d => d.name

def Decl.isReceiver : Decl → Prop
  | .receiver _ => True
  | _ => False

instance (d : Decl) : Decidable d.isReceiver := by cases d <;> simp [Decl.isReceiver] <;> infer_instance

inductive Entry where
  | binding (access : Access) (declaration : Decl)
  | useOne (access : Access) (alias : String) (writtenTarget : Ref)
  deriving DecidableEq

inductive Tree where
  | module (name : String) (access : Access) (entries : List Entry) (children : List Tree)

def Tree.name : Tree → String
  | .module n _ _ _ => n

def Tree.access : Tree → Access
  | .module _ v _ _ => v

def Tree.entries : Tree → List Entry
  | .module _ _ es _ => es

def Tree.children : Tree → List Tree
  | .module _ _ _ cs => cs

def Prefix (a b : Path) : Prop := b.take a.length = a
instance (a b : Path) : Decidable (Prefix a b) := inferInstanceAs (Decidable (_ = _))

/-- A lexical binding is inherited by descendants of its containing module.
We only model one band, so the two exported accesses agree here. -/
def Sees (caller owner : Path) (a : Access) : Prop :=
  a ≠ .localOnly ∨ Prefix owner caller

instance (p q : Path) (a : Access) : Decidable (Sees p q a) := inferInstanceAs (Decidable (_ ∨ _))

/-- Private imports, unlike ordinary lexical bindings, belong to the module
where the import is written. A non-private import re-exports in this band. -/
def SeesImport (caller owner : Path) (a : Access) : Prop :=
  a ≠ .localOnly ∨ caller = owner

instance (p q : Path) (a : Access) : Decidable (SeesImport p q a) := inferInstanceAs (Decidable (_ ∨ _))

/-- Ordinary-tree descent. Each step uses the authored child occurrence.
No flattened list of visible declarations is given to this relation. -/
inductive Reach (caller : Path) : (base : Path) → Tree → Path → Tree → Prop where
  | here {path t} : Reach caller path t [] t
  | step {path t n ns child out} :
      UniqueHit (fun c : Tree => c.name = n) t.children child →
      Sees caller (path ++ [n]) child.access →
      Reach caller (path ++ [n]) child ns out →
      Reach caller path t (n :: ns) out

structure Located where
  origin : Path
  ordinal : Nat
  decl : Decl
  deriving DecidableEq

def BindingAt (caller path : Path) (t : Tree) (n : String) (l : Located) : Prop :=
  ∃ v, l.origin = path ∧ t.entries[l.ordinal]? = some (.binding v l.decl) ∧
    l.decl.name = n ∧ Sees caller path v

def PlainMyAt (t : Tree) (l : Located) : Prop :=
  t.entries[l.ordinal]? = some (.binding .localOnly l.decl) ∧ l.decl.isReceiver

/-- Selection is relational: uniqueness by authored occurrence, or greatest
authored ordinal when all matching declarations are ordinary my bindings. -/
def SelectedDirect (caller path : Path) (t : Tree) (n : String) (l : Located) : Prop :=
  BindingAt caller path t n l ∧
    ((∀ other, BindingAt caller path t n other → other = l) ∨
     (∀ other, BindingAt caller path t n other →
        PlainMyAt t other ∧ other.ordinal ≤ l.ordinal))

def ImportAt (caller path : Path) (t : Tree) (n : String) (i : Nat) (q : Ref) : Prop :=
  ∃ v, t.entries[i]? = some (.useOne v n q) ∧ SeesImport caller path v

def AtName (tree : Tree) (caller path : Path) (t : Tree) (n : String) (l : Located) : Prop :=
  (SelectedDirect caller path t n l ∧ ¬ ∃ i q, ImportAt caller path t n i q) ∨
  ((¬ ∃ d, BindingAt caller path t n d) ∧
    ∃ i q, ImportAt caller path t n i q ∧
      (∀ j v, ImportAt caller path t n j v → j = i ∧ v = q) ∧
      ∃ target, Reach path [] tree q.qualifier target ∧
        SelectedDirect path q.qualifier target q.name l)

def Occupied (caller path : Path) (t : Tree) (n : String) : Prop :=
  (∃ d, BindingAt caller path t n d) ∨ ∃ i q, ImportAt caller path t n i q

/-- Declarative name resolution from the call's relative module. A conflicting
closer name does not let lookup fall back to an earlier ancestral scope. -/
def Resolves (tree : Tree) (caller : Path) (q : Ref) (l : Located) : Prop :=
  (∃ own, Reach caller [] tree caller own) ∧
  ∃ scope t, Prefix scope caller ∧ Reach caller [] tree (scope ++ q.qualifier) t ∧
    AtName tree caller (scope ++ q.qualifier) t q.name l ∧
    (∀ nearer t', Prefix nearer caller → scope.length < nearer.length →
      Reach caller [] tree (nearer ++ q.qualifier) t' →
      ¬ Occupied caller (nearer ++ q.qualifier) t' q.name)

/- Executable side. In particular, the declarative relations above do not
call any function below. Closest scope is chosen before testing its conflicts. -/
def follow (caller path : Path) (t : Tree) : Path → Option Tree
  | [] => some t
  | n :: ns => do
      let c ← pick (t.children.filter (fun d => decide (d.name = n)))
      let p := path ++ [n]
      if Sees caller p c.access then follow caller p c ns else none

structure DirectHit where
  located : Located
  access : Access
  deriving DecidableEq

def directs (caller path : Path) (t : Tree) (n : String) : List DirectHit :=
  t.entries.zipIdx.filterMap fun (entry,i) =>
    match entry with
    | .binding v d =>
      if d.name = n ∧ Sees caller path v then some ⟨⟨path,i,d⟩,v⟩ else none
    | .useOne .. => none

def aliases (caller path : Path) (t : Tree) (n : String) : List (Nat × Ref) :=
  t.entries.zipIdx.filterMap fun (entry,i) =>
    match entry with
    | .binding .. => none
    | .useOne v alias target =>
      if alias = n ∧ SeesImport caller path v then some (i,target) else none

def eligible (ds : List DirectHit) (h : DirectHit) : Bool :=
  ds.all (fun d => decide (d.located = h.located)) ||
    ds.all (fun d => decide (d.access = .localOnly ∧ d.located.decl.isReceiver ∧
      d.located.ordinal ≤ h.located.ordinal))

def chooseDirect (ds : List DirectHit) : Option Located :=
  (ds.find? (eligible ds)).map DirectHit.located

def chooseAlias (imports : List (Nat × Ref)) : Option (Nat × Ref) :=
  imports.find? (fun i => imports.all (fun j => decide (j = i)))

def chooseAt (tree : Tree) (path : Path)
    (d : List DirectHit) (imports : List (Nat × Ref)) : Option Located :=
  match d, imports with
  | ds, [] => chooseDirect ds
  | [], i :: is => (chooseAlias (i :: is)).bind fun (_,q) =>
      (follow path [] tree q.qualifier).bind fun target =>
        chooseDirect (directs path q.qualifier target q.name)
  | _, _ => none

def search (tree : Tree) (caller : Path) (q : Ref) : List Path → Option Located
  | [] => none
  | s :: ss =>
    let path := s ++ q.qualifier
    match follow caller [] tree path with
    | none => search tree caller q ss
    | some t =>
      let ds := directs caller path t q.name
      let im := aliases caller path t q.name
      if ds.isEmpty && im.isEmpty then search tree caller q ss
      else chooseAt tree path ds im

def resolve (tree : Tree) (caller : Path) (q : Ref) : Option Located := do
  let _ ← follow caller [] tree caller
  search tree caller q (((List.range (caller.length+1)).reverse).map (fun i => caller.take i))

theorem follow_exact (caller path : Path) (tree : Tree) (q : Path) (out : Tree) :
    follow caller path tree q = some out ↔ Reach caller path tree q out := by
  induction q generalizing path tree with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .here
    · intro h
      cases h
      rfl
  | cons n ns ih =>
    change (pick (tree.children.filter (fun d => decide (d.name = n)))).bind
      (fun c => if Sees caller (path ++ [n]) c.access then
        follow caller (path ++ [n]) c ns else none) = some out ↔ _
    simp only [Option.bind_eq_some_iff, Dots.I139.C673.pick_eq_some]
    constructor
    · rintro ⟨c, hc, hr⟩
      by_cases v : Sees caller (path ++ [n]) c.access
      · rw [ite_eq_left v] at hr
        exact .step ((Dots.I139.C673.hit_exact _ _ _).mp hc) v ((ih _ _).mp hr)
      · rw [ite_eq_right v] at hr
        contradiction
    · intro h
      cases h with
      | step hc hv hr =>
        exact ⟨_, (Dots.I139.C673.hit_exact _ _ _).mpr hc,
          by rw [ite_eq_left hv]; exact (ih _ _).mpr hr⟩

end Dots.I140.C674
