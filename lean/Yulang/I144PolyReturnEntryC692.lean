import Yulang.I144PolyReturnC692

/-! The first-class candidate follows the frozen C692 entry rather than
modifying its code or its false whole-fragment propositions. A result
still carries explicit local witnesses to validate after a valuation. -/
namespace Yulang.I144.C692.Escape
open C691
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open C690.FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

inductive Plan (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Type where
  | root (e : Resolved 1) : PolyReturn.Packet table 0 e → Plan table e
  | lambda (e : Resolved 1) : PolyReturn.Packet table 1 e → Plan table (.lam e)

def Plan.scheme : (i : SymbolicEntry.Input n) → Plan i.table i.ast →
    Scheme (Program.family (s := s) i)
  | ⟨_,_⟩,.root _ p =>
    { Params := fun v => {x : p.code.Params // p.code.Holds v BoundLambda.emptyEnv x}
      instantiate := fun v x => p.code.read v BoundLambda.emptyEnv x.val
      sound := fun v x => (p.exact v BoundLambda.emptyEnv _).mpr ⟨x.val,x.property,comp_refl _⟩ }
  | ⟨_,.lam _⟩,.lambda _ p =>
    { Params := fun v => {x : Computation × p.code.Params // p.code.Holds v (BoundLambda.env x.1) x.2}
      instantiate := fun v x => pure (Comp.arrow Common.model x.val.1 (p.code.read v (BoundLambda.env x.val.1) x.val.2))
      sound := fun v x =>
        let body := (p.exact v (BoundLambda.env x.val.1) _).mpr ⟨x.val.2,x.property,comp_refl _⟩
        .lam (by simpa only [BoundLambda.environment_exact] using body) (comp_refl _) }

theorem scheme_exact (i : SymbolicEntry.Input n) (p : Plan i.table i.ast) (v : Fin n → Common.Ty)
    (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (p.scheme (s := s) i).Up v out := by
  obtain ⟨table,term⟩ := i
  cases p with
  | root e p =>
    exact (p.exact v BoundLambda.emptyEnv out).trans ⟨fun ⟨x,h,t⟩ => ⟨⟨x,h⟩,t⟩,fun ⟨x,t⟩ => ⟨x.val,x.property,t⟩⟩
  | lambda e p =>
    constructor
    · intro typing
      change Typing _ [] (.lam e.embed) out at typing
      obtain ⟨a,b,inside,bigger⟩ := (Typing.lam_iff _ _ _ _).mp typing
      rw [← BoundLambda.environment_exact a] at inside
      obtain ⟨w,good,lower⟩ := (p.exact v (BoundLambda.env a) b).mp inside
      refine ⟨⟨(a,w),good⟩,le_trans _ _ _ ?_ bigger⟩
      exact ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,lower.1,lower.2⟩,Common.rowEmpty_le _⟩
    · exact indexed_up_sound _ _ _ _

def compile (table : List (SymbolicCenter.Ref n)) : (t : Resolved 1) → Option (Plan table t)
  | .lam a => (PolyReturn.compile table 1 a).map (.lambda a)
  | a => (PolyReturn.compile table 0 a).map (.root a)

inductive Outcome : Program s n → Type 1 where
  | inherited {i : Program s n} : Outer.Outcome i → Outcome i
  | symbolic (i : SymbolicEntry.Input n) : Plan i.table i.ast → Outcome (Program.family i)

def Outcome.results : {i : Program s n} → Outcome i → List (Scheme i)
  | _, .inherited prev => prev.results
  | _, .symbolic i p => [p.scheme i]

def resume (i : SymbolicEntry.Input n) (before : Outer.Outcome (Program.family (s := s) i)) :
    Outcome (Program.family (s := s) i) :=
  match before with
  | .inherited (.before (.before (.inherited (.deferred _)))) =>
    match compile i.table i.ast with
    | some p => .symbolic i p
    | none => .inherited before
  | _ => .inherited before

def candidate (i : Program s n) : Outcome i :=
  if test i then match i with
    | .ground g => .inherited (Outer.run (.ground g))
    | .family x => resume x (Outer.run (.family x))
  else .inherited (Outer.run i)

theorem actual_principal (i : SymbolicEntry.Input n) (p : Plan i.table i.ast)
    (arrived : candidate (Program.family (s := s) i) = .symbolic i p) :
    ∃ a ∈ (candidate (Program.family (s := s) i)).results, ∀ v out,
      Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [arrived]
  exact ⟨_,List.mem_singleton_self _,scheme_exact i p⟩

theorem actual_exact (i : SymbolicEntry.Input n) (p : Plan i.table i.ast)
    (arrived : candidate (Program.family (s := s) i) = .symbolic i p) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (candidate (Program.family (s := s) i)).results, a.Up v out := by
  rw [arrived]
  change _ ↔ ∃ a ∈ [p.scheme i], a.Up v out
  simpa only [List.mem_singleton,exists_eq_left] using scheme_exact (s := s) i p v out

theorem keeps_symbolic (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    (p : Outer.Plan i.table i.ast) (prior : Outer.run (Program.family (s := s) i) = .symbolic i p) :
    candidate (Program.family (s := s) i) = .inherited (.symbolic i p) := by
  change test (Program.family (s := s) i) = true at inside
  simp only [candidate,inside,ite_true,prior,resume]

def Outcome.isRejected : {i : Program s n} → Outcome i → Bool
  | _, .inherited old => old.isRejected
  | _, .symbolic _ _ => false

theorem reject_safe (i : Program s n) (proposal : Outcome i)
    (no : proposal.isRejected = true) : ∀ v out, ¬ Typed i v out := by
  cases proposal with
  | symbolic => contradiction
  | inherited before => cases before with
    | symbolic => contradiction
    | inherited older => exact C691.CandidateSafety.candidate_rejection older no

end Yulang.I144.C692.Escape
