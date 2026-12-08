import Yulang.I144ComposedCodeC691

/-! Executable selection of a finite compositional model. It is a
model plan, not a successful ground solve or a new finite decision
procedure for arbitrary subtype obligations. -/
namespace Yulang.I144.C691.Composed
open C690.Fragment (Program F test)
open C690.Interface (Valuation)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (comp_refl)

def modelScheme (i : SymbolicEntry.Input n) (p : Packet i.table i.ast) :
    Scheme (Program.family (s := s) i) :=
  { Params := fun v => {_u : Unit // p.code.Holds v}
    instantiate := fun v _ => p.code.read v
    sound := fun v witness => (p.exact v _).mpr ⟨witness.property,comp_refl _⟩ }

inductive NextOutcome : Program s n → Type 1 where
  | inherited {i : Program s n} : Outcome i → NextOutcome i
  | plan (i : SymbolicEntry.Input n) : Packet i.table i.ast → NextOutcome (Program.family i)

def NextOutcome.results : {i : Program s n} → NextOutcome i → List (Scheme i)
  | _, .inherited o => o.results
  | _, .plan i p => [modelScheme i p]

def extendFamily (i : SymbolicEntry.Input n) (o : Outcome (Program.family (s := s) i)) :
    NextOutcome (Program.family (s := s) i) :=
  match o with
  | .deferred _ =>
    match compile i.table i.ast with
    | some plan => .plan i plan
    | none => .inherited o
  | _ => .inherited o

def candidate (i : Program s n) : NextOutcome i :=
  if test i then
    match i with
    | .ground g => .inherited (Lexical.candidate (.ground g))
    | .family x => extendFamily x (Lexical.candidate (.family x))
  else .inherited (original i)

theorem exact_scheme (i : SymbolicEntry.Input n) (p : Packet i.table i.ast)
    (v : Fin n → Common.Ty) (out : Computation) :
    C690.Interface.Typed (Program.family (s := s) i) v out ↔ (modelScheme (s := s) i p).Up v out :=
  (p.exact v out).trans ⟨fun ⟨h,le⟩ => ⟨⟨(),h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.property,le⟩⟩

theorem actual_plan (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (waiting : Pending (Program.family (s := s) i))
    (old : Lexical.candidate (Program.family (s := s) i) = .deferred waiting)
    (p : Packet i.table i.ast) (compiled : compile i.table i.ast = some p) :
    candidate (Program.family (s := s) i) = .plan i p := by
  change test (Program.family (s := s) i) = true at inside
  simp only [candidate,inside,ite_true,old,extendFamily,compiled]

theorem actual_principal (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (waiting : Pending (Program.family (s := s) i))
    (old : Lexical.candidate (Program.family (s := s) i) = .deferred waiting)
    (p : Packet i.table i.ast) (compiled : compile i.table i.ast = some p) :
    ∃ a ∈ (candidate (Program.family (s := s) i)).results, ∀ v out,
      C690.Interface.Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [actual_plan i inside waiting old p compiled]
  exact ⟨modelScheme i p,List.mem_singleton_self _,exact_scheme i p⟩

theorem actual_exact (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (waiting : Pending (Program.family (s := s) i))
    (old : Lexical.candidate (Program.family (s := s) i) = .deferred waiting)
    (p : Packet i.table i.ast) (compiled : compile i.table i.ast = some p)
    (v : Fin n → Common.Ty) (out : Computation) :
    C690.Interface.Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (candidate (Program.family (s := s) i)).results, a.Up v out := by
  rw [actual_plan i inside waiting old p compiled]
  change _ ↔ ∃ a ∈ [modelScheme i p], a.Up v out
  simpa only [List.mem_singleton,exists_eq_left] using exact_scheme (s := s) i p v out

theorem keeps_symbolic (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (p : C690.ResidualComposition.Packet i.table i.ast)
    (old : run (Program.family (s := s) i) = .symbolic i p) :
    candidate (Program.family (s := s) i) = .inherited (.symbolic i p) := by
  have eq := Lexical.preserves_symbolic i inside p old
  change test (Program.family (s := s) i) = true at inside
  simp only [candidate,inside,ite_true,eq,extendFamily]

theorem off_fragment (i : Program s n) (outside : test i = false) :
    candidate i = .inherited (original i) := by simp [candidate,outside]

end Yulang.I144.C691.Composed
