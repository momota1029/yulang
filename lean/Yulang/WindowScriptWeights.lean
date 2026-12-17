import Yulang.WindowScriptRestore
import Yulang.WindowPermissions

/-!
# Signed input at an ordinary Script delimiter

A debit is a pair (owner, scope). The owner is the delimiter's code
identity. The scope selects a weight coordinate. Neither projection is
injective. Debits are supplied *before* the compiler discards repetitions
from its grants. The old Boolean mask cannot reconstruct such a list.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights

open Directed (Occurrence Capturable allowNone raw)
open SignedHandler (cross)
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark pack pack_eq pack_live)
open Origins (Source Account protections)

variable {n : Nat} (coord : Nat → Fin n)

abbrev Debits := List (Nat × Nat)

def reasons (xs : Debits) (owner : Nat) :=
  xs.filterMap fun x => if x.1 = owner then some x.2 else none

theorem empty (xs : Debits) (owner : Nat) :
    reasons xs owner = [] ↔ owner ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [reasons]
  | cons x xs ih =>
    by_cases eq : x.1 = owner
    · simp [reasons,eq]
    · simp only [reasons,List.filterMap_cons,eq,ite_false,List.map_cons,List.mem_cons]
      simpa [reasons,Ne.symm eq] using ih

/-- The sparse starting vector is shared by all missing owners. A
transfer can share a whole vector even if its recipient already has
entries. Only a protection needs to touch a coordinate. -/
structure Store (n : Nat) where
  start : Mark n Nat
  rows : Std.TreeMap Nat (Mark n Nat)

def Store.atOwner (s : Store n) (owner : Nat) : Mark n Nat :=
  s.rows[owner]?.getD s.start

def Store.write (s : Store n) (owner : Nat) (m : Mark n Nat) : Store n :=
  { s with rows := s.rows.insert owner m }

theorem write (s : Store n) (o i : Nat) (m : Mark n Nat) :
    (s.write o m).atOwner i = if i = o then m else s.atOwner i := by
  by_cases eq : i = o
  · subst i; simp [Store.atOwner,Store.write]
  · simp [Store.atOwner,Store.write,Std.TreeMap.getElem?_insert,eq,Ne.symm eq]

def seed (m : Mark n Nat) (xs : Debits) : Store n :=
  xs.foldr (fun x s =>
    s.write x.1 ((s.atOwner x.1).move .protect (coord x.2) allowNone)) ⟨m,∅⟩

theorem seed_start (m : Mark n Nat) (xs : Debits) : (seed coord m xs).start = m := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem seed_at (m : Mark n Nat) (xs : Debits) (owner : Nat) :
    (seed coord m xs).atOwner owner = Script.advance coord m (reasons xs owner) := by
  induction xs with
  | nil => simp [seed,Store.atOwner,reasons,Script.advance]
  | cons x xs ih =>
    change ((seed coord m xs).write x.1 (((seed coord m xs).atOwner x.1).move .protect
      (coord x.2) allowNone)).atOwner owner = _
    rw [write]
    by_cases eq : x.1 = owner
    · simp only [eq,ite_true,ih,reasons,List.filterMap_cons,Script.advance]
    · simp only [Ne.symm eq,ite_false,ih,reasons,List.filterMap_cons,eq]

def Represents (m : Mark n Nat) (cs : Nat → List Nat) (s : Store n) : Prop :=
  s.start = m ∧ ∀ i, s.atOwner i = Script.advance coord m (cs i)

theorem seeded (m : Mark n Nat) (xs : Debits) :
    Represents coord m (reasons xs) (seed coord m xs) :=
  ⟨seed_start coord m xs,seed_at coord m xs⟩

def Store.openAt (s : Store n) (owner : Nat) : Bool :=
  (s.atOwner owner).catches s.start.key

theorem visible {m : Mark n Nat} {cs : Nat → List Nat} {s : Store n}
    (valid : m.live) (h : Represents coord m cs s) (owner : Nat) :
    s.openAt owner = true ↔
      ∀ i, m.read.weights i + (((cs owner).map coord).count i : Int) = 0 := by
  rw [Store.openAt,h.1,h.2,Mark.catches_eq (Script.arrive coord valid _),Script.inwards]
  exact Origins.balance ..

theorem fresh {key : Nat} {cs : Nat → List Nat} {s : Store n}
    (h : Represents coord (pack (raw key)) cs s) (owner : Nat) :
    s.openAt owner = true ↔ cs owner = [] := by
  rw [visible coord (pack_live _) h,pack_eq,← Origins.balance,Origins.protected_raw]
  simp [Capturable,Directed.ofBarriers_zero_iff]
  exact fun _ => rfl

/-- Specialize the opening state to grants *before* the meet. This retains
two denials at the same scope, even though their meet equals a single
denial. An original offer remains a separate test. -/
def ledger (owner : Nat) (live installed : List Nat)
    (history : WindowPermissions.History) (parent : Nat) : Debits :=
  (WindowPermissions.denials live installed history parent).map fun i => (owner,i)

theorem ledger_at (owner : Nat) (live installed : List Nat)
    (history : WindowPermissions.History) (parent : Nat) :
    reasons (ledger owner live installed history parent) owner =
      WindowPermissions.denials live installed history parent := by
  simp [reasons,ledger,List.filterMap_map,Function.comp_def]

theorem offered (owner : Nat) (live installed : List Nat) (hs : WindowPermissions.History)
    (grant : WindowPermissions.Grant) (o : Occurrence n Nat) :
    let s := seed coord (pack o) (ledger owner live installed hs o.key)
    (grant.allows o.key && s.openAt owner) = true ↔
      WindowPermissions.eligible coord live installed hs grant o := by
  dsimp only
  rw [Bool.and_eq_true,visible coord (pack_live o) (seeded coord _ _),pack_eq,
    ledger_at,WindowPermissions.signed]

theorem fresh_grant (owner : Nat) (live installed : List Nat) (hs : WindowPermissions.History)
    (grant : WindowPermissions.Grant) (parent : Nat) :
    let s := seed coord (pack (raw parent)) (ledger owner live installed hs parent)
    (grant.allows parent && s.openAt owner) =
      (WindowPermissions.compose live installed hs grant).allows parent := by
  exact Bool.eq_iff_iff.mpr ((offered coord owner live installed hs grant (raw parent)).trans
    (WindowPermissions.fresh coord live installed hs grant parent).symm)

/-- Simultaneous writes. Even when a target occurs twice, both writes
read the *same* environment, so a frame cannot protect its own output
a second time. Distinct frame occurrences still have distinct effects. -/
def Store.assign (s : Store n) (targets : List Nat) (v : Nat → Mark n Nat) :=
  targets.foldl (fun a i => a.write i (v i)) s

theorem assign_start (s : Store n) (targets : List Nat) (v : Nat → Mark n Nat) :
    (s.assign targets v).start = s.start := by
  induction targets generalizing s with
  | nil => rfl
  | cons t ts ih => exact ih (s.write t (v t))

theorem assign_at (s : Store n) (targets : List Nat) (v : Nat → Mark n Nat) (i : Nat) :
    (s.assign targets v).atOwner i = if i ∈ targets then v i else s.atOwner i := by
  induction targets generalizing s with
  | nil => simp [Store.assign]
  | cons t ts ih =>
    change ((s.write t (v t)).assign ts v).atOwner i = _
    rw [ih, write]
    by_cases seen : i ∈ ts <;> by_cases here : i = t <;> simp [seen,here]

/-- The normal form available from a compiled Boolean send. Each hidden
owner contributes a single barrier here. For nonzero input use `seed`
if the full pre-composition history matters. -/
def canonical (m : Mark n Nat) (hidden : List Nat) : Store n :=
  (Store.assign ⟨m,∅⟩ hidden fun i => m.move .protect (coord i) allowNone)

theorem ordinary (src : Source) (links : List CallbackDenial.GrantSource) (m : Mark n Nat) :
    Represents coord m (Origins.origin src links).causes (canonical coord m src.denied) := by
  refine ⟨assign_start ..,?_⟩
  intro i
  rw [canonical,assign_at]
  by_cases h : i ∈ src.active ++ src.callers ∧ src.accepts i = false
  · simp only [Origins.Source.denied,List.mem_filter,Bool.not_eq_true',h,Origins.origin]
    rfl
  · simp only [Origins.Source.denied,List.mem_filter,Bool.not_eq_true',h,ite_false,Origins.origin]
    simp [Store.atOwner,Script.advance]

/-- The active names and caller IDs only affect the raw Boolean projection
in `Origins.origin`. Supplying the full ledger replaces that projection
and keeps the same lexical guards and callback eligibility. -/
def enriched (src : Source) (links : List CallbackDenial.GrantSource) (xs : Debits) : Account :=
  { Origins.origin src links with causes := reasons xs }

def supplied (src : Source) (links : List CallbackDenial.GrantSource) (xs : Debits) : Mask :=
  { Origins.start src links with hidden := xs.map Prod.fst }

theorem opening (src : Source) (links : List CallbackDenial.GrantSource) (xs : Debits) :
    let v := MeasuredRequest.init (xs.map Prod.fst) src.scopes
      (MeasuredRequest.fromLinks src.parent links)
    Origins.Agrees (enriched src links xs) v ∧
      MeasuredRequest.Agrees (supplied src links xs) v := by
  have h := Origins.initial src links
  have r := Origins.start_exact src links
  exact ⟨⟨fun i => by simp [enriched,empty,MeasuredRequest.init],h.guards,h.eligible⟩,
    ⟨fun _ => Iff.rfl,r.guards,r.release⟩⟩

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights
