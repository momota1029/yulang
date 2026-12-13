import Fresh.UnionHeadProgram
import Fresh.UnionCapture

/-! Strict module bindings in the unary language with inferred result heads.
    A read has the same typing obligations as a call at the private Bool
    address. It returns the stored datum, including the actual constructor. -/
namespace Fresh.Interval.UnionFlow.Returns.Cells
open Heads
open Capture (addr Stored Ready)
open Specialize (key)

abbrev Heap := Fresh.Mono.Index Datum

instance : Capture.Calls Module where
  deps := Module.deps
  targets m i := (m.defs i).body.targets

def get (slot arg i : Nat) : Heads.Raw := .jump slot i (.lit arg (.bit false))

/-- Before initialization, a source-level read cannot call the producer. -/
def fetch (jobs : List Nat) (h : Heap) (f : Exec) : Exec := fun i v =>
  match h.read (key i v.kind) with
  | some x => .ok x
  | none => if i ∈ jobs ∧ v.kind = .bool then .stuck else f i v

def source (p : Source) (jobs : List Nat) (h : Heap) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v =>
    (p.defs i).body.eval (fetch jobs h (source p jobs h n)) (fun _ => .scalar v)

def intercept (h : Heap) (f : Exec) : Exec := fun i v =>
  match h.read (key i v.kind) with
  | some x => .ok x
  | none => f i v

def vm (t : Table) (h : Heap) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => step t (intercept h (vm t h n))

def resolved (m : Module) (h : Heap) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v =>
    evaluate (intercept h (resolved m h n)) (fun _ => .scalar v) (m.defs i).body

variable {p : Source} {s : Heads.Env} {m : Module} {b : Bank} {h : Heap} {i : Nat}

/-- Replace the literal and jump with a direct load even at zero
    remaining call depth. No destructuring or boxing of the payload. -/
theorem load_cell {x} (hit : h.read (addr i) = some x) (p s slot arg f mem) :
    execute (intercept h f) mem (lower ((get slot arg i).lower p s)) = .ok x := by
  change intercept h f i (.bit false) = _
  change h.read (key i (Value.bit false).kind) = some x at hit
  rw [intercept,hit]

theorem dispatch_cell {o tag v} (hit : h.read (addr i) = some (.tagged o tag v))
    {arms : Array Nat} {j} (select : arms[tag]? = some j) (p s slot arg f mem) :
    execute (intercept h f) mem (.cases o arms (lower ((get slot arg i).lower p s))) =
      intercept h f j v := by
  simp only [execute,load_cell hit,Result.bind,dispatch,↓reduceIte,select]

def Valid (ds : Catalog) (t : Table) (h : Heap) :=
  ∀ pc e, t.read pc = some e → ∀ x, h.read pc = some x → Matches ds e.kind e.row x

theorem Valid.write {ds t e x} (ok : Valid ds t h)
    (hit : t.read (addr i) = some e) (good : Matches ds e.kind e.row x) :
    Valid ds t (h.write (addr i) x) := by
  intro pc entry found y stored
  rw [Fresh.Mono.Index.read_write] at stored
  split at stored
  next eq =>
    subst pc
    cases Option.some.inj (found.symm.trans hit)
    cases stored
    exact good
  exact ok _ _ found _ stored

theorem safe (ok : analyze m = some b) (valid : Valid m.catalog (load (build m b)) h) (n) :
    Implements m.catalog (vm (load (build m b)) h n) (view m.catalog b) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ n ih =>
    apply step_safe ok
    intro i k a r use v arg
    rw [intercept]
    split
    next x stored =>
      obtain ⟨mem,_,e,found,eq,sub⟩ := concrete ok use arg
      have here := valid _ e (by rw [lookup_entry,ite_eq_left mem,found]) x stored
      exact wider (x := .ok x) here eq fun j _ => sub j
    exact ih _ _ _ _ use _ arg

theorem refines (m b h n i v) :
    Refines .stuck (vm (load (build m b)) h n i v) (resolved m h n i v) := by
  induction n generalizing i v with
  | zero => exact refl
  | succ n ih =>
    apply step_refines m b
    intro j w
    simp only [intercept]
    split
    · exact refl
    exact ih j w


theorem edge (decl : i ∈ m.names) {j} (call : j ∈ (m.defs i).body.targets) :
    (i,j) ∈ m.deps.graph :=
  List.mem_map.mpr ⟨⟨i,j,.any,.any⟩,List.mem_flatMap.mpr
    ⟨i,decl,List.mem_map.mpr ⟨j,call,rfl⟩⟩,rfl⟩

variable {jobs pending : List Nat}

/-- Initialization order applies to all syntactic targets, including
    every arm in a dispatch table, through arbitrarily many calls. -/
theorem ready_source (heads : p.Rules s) (valid : (p.lower s).Valid)
    (stored : Stored jobs pending h) (decl : i ∈ p.names)
    (ready : Ready (p.lower s) i pending) (n) :
    source p jobs h n i = resolved (p.lower s) h n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closed,r,sol⟩ := valid
    obtain ⟨t,group⟩ := (sol i decl).1
    have typed := group.1 i (Scc.Program.self decl)
    funext v
    rw [source,resolved]
    apply Heads.Raw.simulation (heads i decl).2 typed
    · intro x mem
      cases List.mem_singleton.mp mem
      simp [Source.lower,place,Place.scalar,(heads i decl).1]
    intro j mem
    have dj := closed i decl j mem
    have past : j ∉ pending := fun later => ready j mem j later .refl
    have next : Ready (p.lower s) j pending := fun a arg k later path =>
      ready j mem k later ((Components.Path.next .refl (edge dj arg)).trans path)
    funext w
    simp only [fetch,intercept,ih dj next]
    cases eq : h.read (key j w.kind) with
    | some => rfl
    | none =>
      refine ite_eq_right ?_
      rintro ⟨job,k⟩
      obtain ⟨_,hit⟩ := stored j job past
      rw [k] at eq
      cases eq.symm.trans hit

def Agrees (ds : Catalog) (e : Entry) (x y : Result) := y = x ∧ y.Safe ds e.kind e.row

theorem simulate (heads : p.Rules s) (ok : analyze (p.lower s) = some b)
    (valid : Valid p.catalog (load (build (p.lower s) b)) h) (stored : Stored jobs pending h)
    (ready : Ready (p.lower s) i pending) {e} (v : Value)
    (hit : (load (build (p.lower s) b)).read (key i v.kind) = some e) (n) :
    Agrees p.catalog e (source p jobs h n i v) (vm (load (build (p.lower s) b)) h n i v) := by
  rw [lookup_entry] at hit
  split at hit
  next mem =>
    have use := (admitted _ _ _ _ _ e.kind e.row).mp ⟨e,hit,rfl,fun _ _ => id⟩
    have typed := safe ok valid n _ _ _ _ use v rfl
    have solved : (p.lower s).Valid := ⟨(import_ok ok).1,_,(import_ok ok).2.2⟩
    rw [ready_source heads solved stored mem ready]
    exact ⟨(refines _ _ _ _ _ _).resolve_left fun bad => by rw [bad] at typed; exact typed,typed⟩
  contradiction


/-- Startup evaluates in source order, even on a path that never uses
    the initialized value. A failure prevents all subsequent work. -/
def startup (run : Heap → Exec) (root : Nat) (v : Value) (h : Heap) : List Nat → Result
  | [] => run h root v
  | j::js => (run h j (.bit false)).bind fun x => startup run root v (h.write (addr j) x) js

def original (p : Source) (jobs : List Nat) (n : Nat) : Heap → Exec :=
  fun h => source p jobs h n

def loaded (t : Table) (n : Nat) : Heap → Exec := fun h => vm t h n

def Present (t : Table) (jobs : List Nat) := ∀ j ∈ jobs, ∃ e, t.read (addr j) = some e

theorem sequence_match (heads : p.Rules s) (ok : analyze (p.lower s) = some b)
    (valid : Valid p.catalog (load (build (p.lower s) b)) h) (stored : Stored jobs pending h)
    (order : Capture.Ordered (p.lower s) pending) (has : Present (load (build (p.lower s) b)) pending)
    {e} (v : Value) (hit : (load (build (p.lower s) b)).read (key i v.kind) = some e) (n) :
    Agrees p.catalog e (startup (original p jobs n) i v h pending)
      (startup (loaded (load (build (p.lower s) b)) n) i v h pending) := by
  induction pending generalizing h with
  | nil => exact simulate heads ok valid stored (by simp [Ready]) v hit n
  | cons j js ih =>
    obtain ⟨_,ready,rest⟩ := order
    obtain ⟨u,found⟩ := has j (.head _)
    have same : Agrees p.catalog u (original p jobs n h j (.bit false))
        (loaded (load (build (p.lower s) b)) n h j (.bit false)) :=
      simulate heads ok valid stored ready (.bit false) found n
    rw [startup,startup,same.1]
    have safe := same.1 ▸ same.2
    cases eq : original p jobs n h j (.bit false) with
    | ok x =>
      rw [eq] at safe
      exact ih (valid.write found safe) (stored.write x) rest (fun k mem => has k (.tail _ mem))
    | stuck => rw [eq] at safe; exact False.elim safe
    | _ => exact ⟨rfl,trivial⟩

end Fresh.Interval.UnionFlow.Returns.Cells
