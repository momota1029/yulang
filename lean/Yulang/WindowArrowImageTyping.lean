import Yulang.WindowArrowImage
import Yulang.ArrowGroups
import Yulang.ArrowLink

/-!
# A syntactically checked, mutually recursive function table

Each address has one declared computation arrow. Checks use every
declared function at every body, including its own address. The numeric
index in the soundness proof is a logical observation depth. Neither
the image nor the runtime has a recursion limit.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image

open Inference (CompTerm)
open InfiniteOperationalCorrespondence (Model rowView CoreComp CoreType CoreBinding)
open OperationPackets (Protocol Interface Related)
open RecursiveEffects (Scheme Formula)
open RecursiveExecution (Ctx pureType)

variable {n : Nat} {Key α : Type}

/-- Only the slots in a finite library are consulted. Symbolic signatures
are compile-time data. A single computation variable may be shared by
many entries and by the operation protocol. -/
structure Signature (α : Type) where
  input : CompTerm α
  output : CompTerm α

abbrev Signatures (α : Type) := Nat → Signature α

variable (S : Signatures α) (ρ : α → CoreComp n Key)

def domain (i : Nat) := (S i).input.eval (Model n Key) ρ
def codomain (i : Nat) := (S i).output.eval (Model n Key) ρ

def arrow (i : Nat) : CoreType n Key :=
  .arrow (domain S ρ i).1 (domain S ρ i).2 (codomain S ρ i).1 (codomain S ρ i).2

def declarations (is : List Nat) : Ctx n Key α := is.map fun i =>
  Scheme.mono (.pure (CompTerm.arrow (S i).input (S i).output))

def bindings (is : List Nat) : List (CoreBinding n Key) :=
  is.map fun i => .mono (pureType (arrow S ρ i))

theorem exact_declarations (api : Interface n Key Word) (ids : List Nat) :
    Related api ρ (declarations S ids) (bindings S ρ ids) := by
  induction ids with
  | nil => exact RecursiveEffects.EnvRel.nil _ _ _ _
  | cons i ids ih =>
    exact ih.mono (.pure (CompTerm.arrow (S i).input (S i).output))

variable (lib : Library n Key) (api : Interface n Key Word)

def Checked :=
  ∀ i body, lib[i]? = some body →
    Checks (machine lib) api (.mono (domain S ρ i) :: bindings S ρ (slots lib)) body
      (codomain S ρ i)

variable (p : Protocol Key Word α) [DecidableEq Key]

def inspect (i : Nat) : Formula Key (Fin n) α :=
  match lib[i]? with
  | none => .bot
  | some body =>
    (inferGroups (machine lib) p
      (Scheme.mono (S i).input :: declarations S (slots lib)) body).instantiate (S i).output

def obligations : List Nat → Formula Key (Fin n) α
  | [] => .top
  | i :: ids => .and (inspect S lib p i) (obligations ids)

def check := obligations S lib p (slots lib)

theorem inspect_iff {i : Nat} {body : Program n Key Word} (hit : lib[i]? = some body) :
    (inspect S lib p i).Holds (Model n Key) (rowView n Key) ρ ↔
      Checks (machine lib) (p.eval ρ)
        (.mono (domain S ρ i) :: bindings S ρ (slots lib)) body (codomain S ρ i) := by
  simp only [inspect, hit]
  rw [Scheme.holds_instantiate (Model n Key) (rowView n Key) ρ]
  have h := groups_iff (M := machine lib) (p := p) (c := codomain S ρ i)
    ((exact_declarations S ρ _ (slots lib)).mono (S i).input) body
  unfold Instance at h
  exact h

theorem obligations_iff (ids : List Nat) :
    (obligations S lib p ids).Holds (Model n Key) (rowView n Key) ρ ↔
      ∀ i ∈ ids, (inspect S lib p i).Holds (Model n Key) (rowView n Key) ρ := by
  induction ids with
  | nil => simp [obligations, Formula.Holds]
  | cons i ids ih => simp [obligations, Formula.Holds, ih]

/-- An exact static check. Even functions that will never be called
contribute a body constraint. No runtime function is a premise. -/
theorem check_iff :
    (check S lib p).Holds (Model n Key) (rowView n Key) ρ ↔ Checked S ρ lib (p.eval ρ) := by
  rw [check, obligations_iff]
  constructor
  · intro all i body found
    have mem : i ∈ slots lib :=
      List.mem_range.mpr ((Array.getElem?_eq_some_iff.mp found).elim fun h _ => h)
    exact (inspect_iff S ρ lib p found).mp (all i mem)
  · intro ok i mem
    have bound : i < lib.size := List.mem_range.mp mem
    have hit := Array.getElem?_eq_getElem bound
    exact (inspect_iff S ρ lib p hit).mpr (ok i _ hit)

variable {S ρ lib api}

theorem supply {k : Nat} (ids : List Nat)
    (ready : ∀ i ∈ ids, Member (machine lib) api k (arrow S ρ i) (.external (address i))) :
    Supplies (machine lib) api k (bindings S ρ ids) (references ids) := by
  induction ids with
  | nil =>
    intro i b hit
    simp [bindings] at hit
  | cons i ids ih =>
    exact (ih fun j m => ready j (.tail _ m)).add (ready i (.head _))

/-- A recursive handle is callable at depth k whenever *all* the
handles are callable at strictly smaller observation depths. This
also covers non-tail recursion and calls back through the argument. -/
theorem Checked.member (ok : Checked S ρ lib api) (k : Nat) (i : Nat)
    (mem : i ∈ slots lib) :
    Member (machine lib) api k (arrow S ρ i) (.external (address i)) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [Member, arrow, valid.eq_def]
    refine ⟨trivial,?_⟩
    intro j lt arg safeArg
    have table := supply (slots lib) (ih j lt)
    have bound : i < lib.size := List.mem_range.mp mem
    have hit := Array.getElem?_eq_getElem bound
    have body := ok i _ hit
    simp only [ArrowPackets.call, machine, fetch, address, hit]
    exact body.safe (table.mono safeArg)

theorem Checked.functions (ok : Checked S ρ lib api) (i : Nat) (mem : i ∈ slots lib) :
    Has (machine lib) api (arrow S ρ i) (.external (address i)) :=
  fun k => ok.member k i mem

theorem Checked.inputs (ok : Checked S ρ lib api) :
    Link.Inputs (machine lib) api (bindings S ρ (slots lib)) (references (slots lib)) :=
  fun k => supply _ (ok.member k)

end Yulang.UnifiedInference.ArrowPackets.Windows.Image
