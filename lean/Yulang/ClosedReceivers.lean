import Yulang.QualifiedExecution

/-! §6. A nominal term and its ordered type arguments. Cells are allocated
after their inputs. Copying a closed cell at a use site requires no fresh
parameters. The other cells still use the caller's substitution. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Receivers

open Roles (Term Subst Goal substArgs)
open DictionaryParameters

structure Cell where
  term : Term
  closed : Bool

def Cell.Valid (c : Cell) := c.closed = true → ∀ ρ : Subst, c.term.subst ρ = c.term

def Cell.openAt (c : Cell) (ρ : Subst) : Term :=
  if c.closed then c.term else c.term.subst ρ

theorem Cell.exact (c : Cell) (ok : c.Valid) (ρ : Subst) :
    c.openAt ρ = c.term.subst ρ := by
  unfold openAt
  split
  · exact (ok ‹_› ρ).symm
  · rfl

def variableCell (i : Nat) : Cell := ⟨.var i, false⟩

def construct (head : Nat) (args : List Cell) : Cell :=
  ⟨.app head (args.map Cell.term), args.all Cell.closed⟩

private theorem fixedArgs (args : List Cell) (ok : ∀ c ∈ args, c.Valid)
    (closed : args.all Cell.closed = true) (ρ : Subst) :
    substArgs ρ (args.map Cell.term) = args.map Cell.term := by
  induction args with
  | nil => rfl
  | cons a ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at closed
    simp only [List.map_cons, substArgs, ok a (.head ts) closed.1 ρ,
      ih (fun c m => ok c (.tail a m)) closed.2]

theorem construct_valid (head : Nat) (args : List Cell) (ok : ∀ c ∈ args, c.Valid) :
    (construct head args).Valid := by
  intro h ρ
  simp only [construct, Term.subst, fixedArgs args ok h ρ]

/-- A port may be used by many parents. A repeated edge never changes
which cell supplies the value. The inputs are indices into the existing
table, in parameter order. -/
inductive Node where
  | input (i : Nat)
  | nominal (head : Nat) (args : List Nat)
  | alias (i : Nat)

abbrev Table := List Cell

def emit (t : Table) : Node → Option Cell
  | .input i => some (variableCell i)
  | .nominal h args => (args.mapM (fun i => t[i]?)).map (construct h)
  | .alias i => t[i]?

def build : List Node → Option Table
  | [] => some []
  | a :: rest => do
    let t ← build rest
    let c ← emit t a
    return c :: t

private theorem lookup_valid {t : Table} (ok : ∀ c ∈ t, c.Valid)
    {indices : List Nat} {cs : List Cell} (h : indices.mapM (fun i => t[i]?) = some cs) :
    ∀ c ∈ cs, c.Valid := by
  induction indices generalizing cs with
  | nil =>
    simp at h
    subst cs; simp
  | cons i is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, found, next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, more, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    intro c m
    rcases List.mem_cons.mp m with rfl | mem
    · exact ok _ (List.mem_of_getElem? found)
    · exact ih more _ mem

theorem build_valid (nodes : List Node) {t : Table} (h : build nodes = some t) :
    ∀ c ∈ t, c.Valid := by
  induction nodes generalizing t with
  | nil => simp [build] at h; subst t; simp
  | cons n ns ih =>
    rw [build] at h
    obtain ⟨prev, built, next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, emitted, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    have ok := ih built
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · cases n with
      | input => simp [emit] at emitted; subst x; simp [Cell.Valid, variableCell]
      | alias => exact ok _ (List.mem_of_getElem? emitted)
      | nominal head args =>
        simp only [emit, Option.map_eq_some_iff] at emitted
        obtain ⟨cs, found, rfl⟩ := emitted
        exact construct_valid _ _ (lookup_valid ok found)
    · exact ok x m

/-- Method selection has supplied a role, an index into the receiver
table and any additional arguments, in their original order. -/
structure Demand where
  receiver : Nat
  role : Nat
  args : List Term

def requirement (t : Table) (d : Demand) : Option Goal := do
  let c ← t[d.receiver]?
  return ⟨d.role, c.term :: d.args⟩

private theorem required {t : Table} {ds : List Demand} {gs : List Goal}
    (h : ds.mapM (requirement t) = some gs) (d : Demand) (m : d ∈ ds) :
    ∃ c, t[d.receiver]? = some c ∧ (⟨d.role, c.term :: d.args⟩ : Goal) ∈ gs := by
  induction ds generalizing gs with
  | nil => cases m
  | cons a tail ih =>
    rw [List.mapM_cons] at h
    obtain ⟨g, head, next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, more, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨c, found, eq⟩ := Option.bind_eq_some_iff.mp head
      cases Option.some.inj eq
      exact ⟨c, found, .head _⟩
    · obtain ⟨c, found, member⟩ := ih more m
      exact ⟨c, found, .tail _ member⟩

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (nodes : List Node) (ds : List Demand) (body : RecursiveExecution.Program n Key Atom)

/-- An invalid receiver or edge rejects the program before linking.
Duplicate demands are kept in order so dictionary slots do not move. -/
def elaborate : Option (Artifact δ Γ α) :=
  match build nodes with
  | none => none
  | some t =>
    match ds.mapM (requirement t) with
    | none => none
    | some gs => infer δ p Γ ctx ⟨gs, body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : elaborate δ p Γ ctx nodes ds body = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ out.requires g → Resolved δ σ g) ∧
    ∃ t, build nodes = some t ∧ ds.mapM (requirement t) = some out.requires ∧
      ∀ d ∈ ds, ∃ receiver, t[d.receiver]? = some receiver ∧
        Resolved δ σ ⟨d.role, receiver.openAt σ.nominal :: substArgs σ.nominal d.args⟩ := by
  unfold elaborate at ok
  split at ok
  · contradiction
  next t built =>
    cases goals : ds.mapM (requirement t) with
    | none => simp [goals] at ok
    | some gs =>
      simp only [goals] at ok
      obtain ⟨safe, resolved, _⟩ := QualifiedExecution.sound δ p Γ ctx ⟨gs, body⟩ out σ c env
        depth valid ok typed inputs
      have same : out.requires = gs := by
        unfold infer at ok
        obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
        cases Option.some.inj eq
        rfl
      subst gs
      refine ⟨safe, resolved, t, built, goals, ?_⟩
      intro d m
      obtain ⟨receiver, found, member⟩ := required goals d m
      refine ⟨receiver, found, ?_⟩
      rw [receiver.exact (build_valid nodes built receiver (List.mem_of_getElem? found))]
      exact resolved _ (.root _ member)

end Yulang.UnifiedInference.QualifiedExecution.Receivers
