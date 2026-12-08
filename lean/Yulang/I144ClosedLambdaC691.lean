import Yulang.I144ScopeSupportC691

/-! A generic binder case: a syntactically closed body can be compiled as
a closed model, yet a lambda's independent argument computation type is
retained in the scheme. No capture-dependent term uses this rule. -/
namespace Yulang.I144.C691.ClosedLambda
open C690.Fragment (Program F test)
open C690.Interface (Valuation)
open C691.ScopeSupport (bounded closed_env)
open C691.Composed (Packet NextOutcome)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

inductive Plan (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Type where
  | constant (e : Resolved 1) (closed : bounded 0 e = true)
      (body : Packet table e) : Plan table (.lam e)

def Plan.scheme : (i : SymbolicEntry.Input n) →
    Plan i.table i.ast → Scheme (Program.family (s := s) i)
  | ⟨_,.lam _⟩,.constant _ h p =>
    { Params := fun v => Computation × { _unit : Unit // p.code.Holds v }
      instantiate := fun v param => pure (Comp.arrow Common.model param.1 (p.code.read v))
      sound := fun v p' =>
        .lam ((closed_env _ _ h _ _).mpr ((p.exact v _).mpr ⟨p'.2.property,comp_refl _⟩)) (comp_refl _) }

theorem exact_scheme (i : SymbolicEntry.Input n) (p : Plan i.table i.ast)
    (v : Fin n → Common.Ty) (out : Computation) :
    C690.Interface.Typed (Program.family (s := s) i) v out ↔ (p.scheme (s := s) i).Up v out := by
  obtain ⟨table,e⟩ := i
  cases p with
  | constant e closed body =>
    have rules (arg b : Computation) :
        CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics table v)
          [.mono arg] e.embed b ↔ body.code.Holds v ∧ Comp.le Common.model (body.code.read v) b :=
      (closed_env _ e closed _ _).trans (body.exact v b)
    have sem := C690.BindingConstructors.lambda_scheme (SymbolicTyping.semantics table v) []
      e.embed (fun _ => body.code.Holds v) (fun _ => body.code.read v) rules out
    exact sem.trans ⟨fun ⟨a,h,le⟩ => ⟨(a,⟨(),h⟩),le⟩,fun ⟨p,le⟩ => ⟨p.1,p.2.property,le⟩⟩

def compile (table : List (SymbolicCenter.Ref n)) : (e : Resolved 1) → Option (Plan table e)
  | .lam e => if h : bounded 0 e = true then (Composed.compile table e).map (.constant e h) else none
  | _ => none

inductive Stage : Program s n → Type 1 where
  | before {i : Program s n} : NextOutcome i → Stage i
  | lambda (i : SymbolicEntry.Input n) : Plan i.table i.ast → Stage (Program.family i)

def Stage.results : {i : Program s n} → Stage i → List (Scheme i)
  | _, .before prev => prev.results
  | _, .lambda i p => [p.scheme i]

def step (i : SymbolicEntry.Input n) (before : NextOutcome (Program.family (s := s) i)) :
    Stage (Program.family (s := s) i) :=
  match before with
  | .inherited (.deferred _) =>
    match compile i.table i.ast with
    | some p => .lambda i p
    | none => .before before
  | _ => .before before

def candidate (i : Program s n) : Stage i :=
  if test i then match i with
    | .ground g => .before (Composed.candidate (.ground g))
    | .family x => step x (Composed.candidate (.family x))
  else .before (.inherited (original i))

theorem actual (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    {waiting : Pending (Program.family (s := s) i)}
    (old : Composed.candidate (Program.family (s := s) i) = .inherited (.deferred waiting))
    (p : Plan i.table i.ast) (ready : compile i.table i.ast = some p) :
    candidate (Program.family (s := s) i) = .lambda i p := by
  change test (Program.family (s := s) i) = true at inside
  simp only [candidate,inside,ite_true,old,step,ready]

theorem actual_principal (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    {waiting : Pending (Program.family (s := s) i)}
    (old : Composed.candidate (Program.family (s := s) i) = .inherited (.deferred waiting))
    (p : Plan i.table i.ast) (ready : compile i.table i.ast = some p) :
    ∃ a ∈ (candidate (Program.family (s := s) i)).results, ∀ v out,
      C690.Interface.Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [actual i inside old p ready]
  exact ⟨_,List.mem_singleton_self _,exact_scheme i p⟩

end Yulang.I144.C691.ClosedLambda
