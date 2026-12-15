import Yulang.FileModules

/-! §2.1–3. A chain of file modules, each containing ordered value bindings
before the next module. Derive the lexical context of every initializer,
including those of the destination, from the actual files. The client can
only use exports of the destination. -/
namespace Yulang.UnifiedInference.QualifiedExecution.LexicalFiles

open FileSearch
open FileModules (Body exports)
open WithScope (Binding Scope push resolve)
open FieldInference (Term Program Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

/-- Newest slot first. A private declaration still occupies a slot even
when its name is absent from the client's view. -/
abbrev Slots := List (Option Nat)

def lookup : Slots → Scope
  | [], _ => none
  | x :: xs, k => if x = some k then some 0 else (lookup xs k).map Nat.succ

theorem nearest (xs : Slots) (k i : Nat) :
    lookup xs k = some i ↔ ∃ before after, xs = before ++ some k :: after ∧
      before.length = i ∧ some k ∉ before := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons x xs ih =>
    constructor
    · rw [lookup]
      split
      · rintro h
        exact ⟨[], xs, by simp_all⟩
      · rename_i h
        intro found
        obtain ⟨j, atJ, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨pre, post, eq, len, fresh⟩ := (ih j).mp atJ
        exact ⟨x :: pre, post, by simp [eq, len, fresh, Ne.symm h]⟩
    · rintro ⟨_ | ⟨y, ys⟩, post, eq, rfl, fresh⟩
      · simp at eq
        simp [lookup, eq]
      · simp at eq fresh
        rcases eq with ⟨rfl, eq⟩
        have later := (ih ys.length).mpr ⟨ys, post, eq, rfl, fresh.2⟩
        simp [lookup, Ne.symm fresh.1, later]

theorem extend (xs : Slots) (k : Nat) (visible : Bool) :
    push (lookup xs) k visible = lookup ((if visible then some k else none) :: xs) := by
  funext i
  cases visible <;> by_cases h : i = k <;> simp [push, lookup, h, Ne.symm]

/-- A relational specification of source-order elaboration. Only already
initialized names are in scope on the right of a value binding. -/
def Elaborates (client : Term n Key Atom) : Slots → Slots → Body n Key Atom →
    Program n Key Atom → Prop
  | _, pub, [], .last t => resolve (lookup pub) 0 client = some t
  | localNames, pub, b :: bs, .bind t p =>
    resolve (lookup localNames) 0 b.rhs = some t ∧
      Elaborates client (some b.name :: localNames)
        ((if b.exported then some b.name else none) :: pub) bs p
  | _, _, _, _ => False

theorem emit_exact (client : Term n Key Atom) (locals pub : Slots) (ds : Body n Key Atom)
    (p : Program n Key Atom) :
    WithScope.emit client (lookup locals) (lookup pub) ds = some p ↔
      Elaborates client locals pub ds p := by
  induction ds generalizing locals pub p with
  | nil => cases p <;> simp [WithScope.emit, Elaborates, Option.bind_eq_some_iff]
  | cons b bs ih =>
    cases p <;> simp [WithScope.emit, Elaborates, Option.bind_eq_some_iff, extend, ih]

def atIndex : Nat → Program n Key Atom → Option (Term n Key Atom)
  | _, .last _ => none
  | 0, .bind x _ => some x
  | k + 1, .bind _ rest => atIndex k rest

/-- For an alias at any position, the generated reference points to the
last preceding occurrence. Later declarations, including the one being
initialized, are absent from the search. -/
theorem alias_slot (client : Term n Key Atom) (locals pub : Slots)
    (pre post : Body n Key Atom) (name key : Nat) (isPublic : Bool)
    (p : Program n Key Atom)
    (ok : Elaborates client locals pub
      (pre ++ ⟨name, isPublic, .var key⟩ :: post) p) :
    ∃ i before after, (pre.map fun d => some d.name).reverse ++ locals =
        before ++ some key :: after ∧ before.length = i ∧ some key ∉ before ∧
      atIndex pre.length p = some (.var i) := by
  induction pre generalizing locals pub p with
  | nil =>
    cases p with
    | last => simp [Elaborates] at ok
    | bind t rest =>
      simp [Elaborates, resolve, Option.map_eq_some_iff] at ok
      obtain ⟨⟨i, slot, rfl⟩, _⟩ := ok
      obtain ⟨a,b,e,len,h⟩ := (nearest ..).mp slot
      exact ⟨i,a,b,by simpa using e,len,h,rfl⟩
  | cons d ds ih =>
    cases p with
    | last => simp [Elaborates] at ok
    | bind t rest =>
      simp only [List.cons_append, Elaborates] at ok
      simpa [atIndex] using ih _ _ rest ok.2

/-- Keep all ancestor bindings for initialization, but export none of
them under the child's name. -/
def inherited (frames : List (Body n Key Atom)) : Body n Key Atom :=
  frames.flatten.map fun b => { b with exported := false }

theorem public_names (frames : List (Body n Key Atom)) (dest : Body n Key Atom) :
    exports (inherited frames ++ dest) = exports dest := by
  simp [exports, inherited, List.filter_map]

variable (disk : Disk (Body n Key Atom)) (entry : Path) (root : File (Body n Key Atom))
    (path : List String) (client : Term n Key Atom)

def link : Option (Program n Key Atom) := do
  let (frames, dest) ← FileSearch.trace disk [] true entry root path
  guard (∀ ds ∈ dest.body :: frames, (exports ds).Nodup)
  WithScope.emit client (lookup []) (lookup []) (inherited frames ++ dest.body)

def Linked (p : Program n Key Atom) : Prop :=
  ∃ frames dest, Chain disk [] true entry root dest path frames ∧
    (∀ ds ∈ dest.body :: frames, (exports ds).Nodup) ∧
    Elaborates client [] [] (inherited frames ++ dest.body) p

theorem link_exact (p : Program n Key Atom) :
    link disk entry root path client = some p ↔ Linked disk entry root path client p := by
  simp only [link, Linked, bind, Option.bind_eq_some_iff, Prod.exists, trace_exact]
  simp [guard, emit_exact, and_assoc]

/-- A local binder needs no export. Free names, including those below
a handler's payload and continuation binders, must all be public. -/
def UsesOnly (allowed : Nat → Prop) (depth : Nat) : Term n Key Atom → Prop
  | .var i => i < depth ∨ allowed (i - depth)
  | .head _ | .lit _ => True
  | .pair a b | .app a b => UsesOnly allowed depth a ∧ UsesOnly allowed depth b
  | .field a _ | .record _ a | .request _ a | .boundary _ a => UsesOnly allowed depth a
  | .letE a b => UsesOnly allowed depth a ∧ UsesOnly allowed (depth+1) b
  | .lam _ a => UsesOnly allowed (depth+1) a
  | .handler _ a ret op =>
    UsesOnly allowed depth a ∧ UsesOnly allowed (depth+1) ret ∧ UsesOnly allowed (depth+2) op

private theorem any_const {β : Type} (x : Option β) (b : Bool) :
    x.any (fun _ => b) = (x.isSome && b) := by cases x <;> simp

theorem resolve_exact (s : Scope) (allowed : Nat → Prop)
    (vis : ∀ i, (s i).isSome = true ↔ allowed i) (depth : Nat) :
    (resolve s depth client).isSome = true ↔ UsesOnly allowed depth client := by
  induction client generalizing depth <;>
    simp [resolve, UsesOnly, Option.isSome_bind, any_const, *]
  split <;> simp_all <;> omega

theorem resolved (inner outer : Scope) (ds : Body n Key Atom) (p : Program n Key Atom)
    (ok : WithScope.emit client inner outer ds = some p) :
    (resolve (FileModules.install ds outer) 0 client).isSome = true := by
  induction ds generalizing inner outer p with
  | nil =>
    simp [WithScope.emit, Option.bind_eq_some_iff] at ok
    obtain ⟨_, h, _⟩ := ok
    simp [FileModules.install, h]
  | cons d ds ih =>
    rw [WithScope.emit] at ok
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ih _ _ tail ht

theorem exported (p : Program n Key Atom)
    (ok : link disk entry root path client = some p) :
    ∃ dest, Route disk [] true entry root dest path ∧
      UsesOnly (fun i => i ∈ exports dest.body) 0 client := by
  obtain ⟨frames, dest, chain, _, compiled⟩ := (link_exact ..).mp ok
  have found := (trace_exact ..).mpr chain
  have selected := (emit_exact ..).mpr compiled
  refine ⟨dest, (follow_exact ..).mp (by simp [follow, found]), ?_⟩
  apply (resolve_exact client _ _ _ 0).mp (resolved client _ _ _ p selected)
  intro i
  simp [FileModules.visible, public_names, lookup]

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)

def infer : Option (Artifact δ Γ α) :=
  (link disk entry root path client).bind fun body =>
  QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer disk entry root path client δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ body, Linked disk entry root path client body ∧
      QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩ = some out) ∧
    (∃ dest, Route disk [] true entry root dest path ∧
      UsesOnly (fun i => i ∈ exports dest.body) 0 client) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨body, found, checked⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨body, (link_exact ..).mp found, checked⟩,
    exported _ _ _ _ _ _ found,
    QualifiedExecution.sound δ p Γ ctx ⟨requires, .finish body⟩ out σ c env depth valid checked typed inputs⟩

end Yulang.UnifiedInference.QualifiedExecution.LexicalFiles
