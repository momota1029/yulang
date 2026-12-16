import Yulang.SiblingModules

/-! Check all immediate child file declarations, including files which
are never opened. Module names in imports are strings at this boundary.
The files are supplied by a disk, not by a prelinked table. -/
namespace Yulang.UnifiedInference.QualifiedExecution.SiblingFiles

open FileSearch SiblingModules
open FieldInference (Term Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

abbrev Parsed := UnitSource String

def owner : Import String → String
  | .named name .. | .glob name .. => name

def translate (names : List String) : Import String → Use
  | .named name k target access => .named (names.idxOf name) k target access
  | .glob name skip => .glob (names.idxOf name) skip

def lower (names : List String) (file : Parsed n Key Atom) : Option (UnitDecl n Key Atom) :=
  if file.imports.all (fun u => names.contains (owner u)) then
    some ⟨file.band,file.imports.map (translate names),file.values⟩
  else none

theorem key_exact (names : List String) (name : String) :
    names[names.idxOf name]? = some name ↔ name ∈ names := by
  constructor
  · intro ok
    exact List.idxOf_lt_length_iff.mp (List.getElem?_eq_some_iff.mp ok).choose
  · intro mem
    exact List.getElem?_eq_some_iff.mpr
      ⟨List.idxOf_lt_length_iff.mpr mem, List.getElem_idxOf _⟩

def Lowered (names : List String) (raw : Parsed n Key Atom) (u : UnitDecl n Key Atom) :=
  (∀ use ∈ raw.imports, names[names.idxOf (owner use)]? = some (owner use)) ∧
  u = ⟨raw.band,raw.imports.map (translate names),raw.values⟩

theorem lower_exact (names : List String) (raw : Parsed n Key Atom) (u : UnitDecl n Key Atom) :
    lower names raw = some u ↔ Lowered names raw u := by
  simp [lower, Lowered, key_exact]
  grind

variable (disk : Disk (Parsed n Key Atom)) (path : Path) (root : File (Parsed n Key Atom))
  (names : List String)

/-- The source list is the ordered list of mod declarations. FileSearch
also checks that each head is present in the parsed file's child map. -/
def gather : List String → Option (Units n Key Atom)
  | [] => some []
  | name :: rest => do
    let file ← follow disk [] true path root [name]
    let u ← lower names file.body
    let us ← gather rest
    return (names.idxOf name,u) :: us

def Loaded : List String → Units n Key Atom → Prop
  | [], us => us = []
  | name :: rest, us =>
    ∃ file u more, Route disk [] true path root file [name] ∧
      Lowered names file.body u ∧ Loaded rest more ∧ us = (names.idxOf name,u) :: more

theorem gather_exact (todo : List String) (us : Units n Key Atom) :
    gather disk path root names todo = some us ↔ Loaded disk path root names todo us := by
  induction todo generalizing us with
  | nil => simp [gather, Loaded, eq_comm]
  | cons name rest ih =>
    simp only [gather, Loaded, Option.bind_eq_bind, Option.bind_eq_some_iff, follow_exact,
      lower_exact, ih, pure, Option.some.injEq]
    grind

def discover : Option (Units n Key Atom × UnitDecl n Key Atom) := do
  guard names.Nodup
  let us ← gather disk path root names names
  let entry ← lower names root.body
  return (us,entry)

theorem discover_exact (us : Units n Key Atom) (entry : UnitDecl n Key Atom) :
    discover disk path root names = some (us,entry) ↔
      names.Nodup ∧ Loaded disk path root names names us ∧ Lowered names root.body entry := by
  simp [discover, guard, Option.bind_eq_some_iff, gather_exact, lower_exact]

theorem every_file (todo : List String) (us : Units n Key Atom)
    (ok : Loaded disk path root names todo us) (name : String) (mem : name ∈ todo) :
    ∃ file u, Route disk [] true path root file [name] ∧
      Lowered names file.body u ∧ (names.idxOf name,u) ∈ us := by
  induction todo generalizing us with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨file,u,more,route,h,rest,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,route,h,.head _⟩
    · obtain ⟨_,_,r,l,found⟩ := ih _ rest later
      exact ⟨_,_,r,l,.tail _ found⟩

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)
  (client : Term n Key Atom)

def infer : Option (Artifact δ Γ α) :=
  (discover disk path root names).bind fun pair =>
    SiblingModules.infer δ p Γ ctx requires pair.1 pair.2 client

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer disk path root names δ p Γ ctx requires client = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ us entry body, names.Nodup ∧ Loaded disk path root names names us ∧
      Lowered names root.body entry ∧ Linked us entry client body ∧
      QualifiedExecution.infer δ p Γ ctx ⟨requires, .finish body⟩ = some out) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨⟨us,entry⟩, disc, check⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨unique, loaded, hdr⟩ := (discover_exact ..).mp disc
  obtain ⟨⟨body, linked, compiled⟩, safe⟩ :=
    SiblingModules.sound δ p Γ ctx requires us entry client out σ c env depth valid check typed inputs
  exact ⟨⟨us,entry,body,unique,loaded,hdr,linked,compiled⟩,safe⟩

end Yulang.UnifiedInference.QualifiedExecution.SiblingFiles
