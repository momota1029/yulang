import Yulang.I144PolyLetC692

/-! A separate outer plan for generalized let. It attempts only an actual
pending family input inside F and preserves every old return or rejection.
The plan is symbolic: validating a valuation or argument is a separate step. -/
namespace Yulang.I144.C692.Outer
open C691 (Scheme Pending)
open C691.BoundLambda (env emptyEnv)
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation Admissible)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

inductive Plan (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Type where
  | root (e : Resolved 1) : PolyLet.Packet table 0 e → Plan table e
  | lambda (e : Resolved 1) : PolyLet.Packet table 1 e → Plan table (.lam e)

def Plan.scheme : (i : SymbolicEntry.Input n) → Plan i.table i.ast → Scheme (Program.family (s := s) i)
  | ⟨_,_⟩,.root _ p =>
    { Params := fun v => { _unit : Unit // p.code.Holds v emptyEnv }
      instantiate := fun v _ => p.code.read v emptyEnv
      sound := fun v w => (p.exact v emptyEnv _).mpr ⟨w.property,comp_refl _⟩ }
  | ⟨_,.lam _⟩,.lambda _ p =>
    { Params := fun v => { a : Computation // p.code.Holds v (env a) }
      instantiate := fun v w => pure (Comp.arrow Common.model w.val (p.code.read v (env w.val)))
      sound := fun v w =>
        let valid := (p.exact v (env w.val) _).mpr ⟨w.property,comp_refl _⟩
        .lam (by simpa only [C691.BoundLambda.environment_exact] using valid) (comp_refl _) }

theorem plan_exact (i : SymbolicEntry.Input n) (p : Plan i.table i.ast) (v : Fin n → Common.Ty)
    (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ (p.scheme (s := s) i).Up v out := by
  obtain ⟨table,t⟩ := i
  cases p with
  | root e p =>
    exact (p.exact v emptyEnv out).trans ⟨fun ⟨h,l⟩ => ⟨⟨(),h⟩,l⟩,fun ⟨w,l⟩ => ⟨w.property,l⟩⟩
  | lambda e p =>
    have rules (a b : Computation) :
        Typing (SymbolicTyping.semantics table v) [.mono a] e.embed b ↔
        p.code.Holds v (env a) ∧ Comp.le Common.model (p.code.read v (env a)) b := by
      simpa only [C691.BoundLambda.environment_exact] using p.exact v (env a) b
    exact (C690.BindingConstructors.lambda_scheme (SymbolicTyping.semantics table v) []
      e.embed (fun a => p.code.Holds v (env a)) (fun a => p.code.read v (env a)) rules out).trans
      ⟨fun ⟨a,h,l⟩ => ⟨⟨a,h⟩,l⟩,fun ⟨w,l⟩ => ⟨w.val,w.property,l⟩⟩

def compile (table : List (SymbolicCenter.Ref n)) : (e : Resolved 1) → Option (Plan table e)
  | .lam e => (PolyLet.compile table 1 e).map (.lambda e)
  | e => (PolyLet.compile table 0 e).map (.root e)

inductive Outcome : Program s n → Type 1 where
  | inherited {i : Program s n} : C691.BoundLambda.Stage i → Outcome i
  | symbolic (i : SymbolicEntry.Input n) : Plan i.table i.ast → Outcome (Program.family i)

def Outcome.results : {i : Program s n} → Outcome i → List (Scheme i)
  | _, .inherited old => old.results
  | _, .symbolic i p => [p.scheme i]

def Outcome.isRejected : {i : Program s n} → Outcome i → Bool
  | _, .inherited old => C691.CandidateSafety.boundRejected old
  | _, .symbolic _ _ => false

def resume (i : SymbolicEntry.Input n) (old : C691.BoundLambda.Stage (Program.family (s := s) i)) :
    Outcome (Program.family (s := s) i) :=
  match old with
  | .before (.before (.inherited (.deferred _))) =>
    match compile i.table i.ast with
    | none => .inherited old
    | some p => .symbolic i p
  | _ => .inherited old

def run (i : Program s n) : Outcome i :=
  if test i then match i with
    | .ground g => .inherited (C691.BoundLambda.candidate (.ground g))
    | .family x => resume x (C691.BoundLambda.candidate (.family x))
  else .inherited (.before (.before (.inherited (C691.original i))))

def FixedExactC692 : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i → ∀ v out,
    Typed i v out ↔ ∃ p ∈ (run i).results, p.Up v out

def FixedPrincipalC692 : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i →
    (∃ v out, Typed i v out) → ∃ p ∈ (run i).results, ∀ v out, Typed i v out ↔ p.Up v out

def FixedRejectionC692 : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i →
    (run i).isRejected = true → ∀ v out, ¬ Typed i v out

theorem actual_plan (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    {waiting : Pending (Program.family (s := s) i)}
    (before : C691.BoundLambda.candidate (Program.family (s := s) i) =
      .before (.before (.inherited (.deferred waiting))))
    (p : Plan i.table i.ast) (built : compile i.table i.ast = some p) :
    run (Program.family (s := s) i) = .symbolic i p := by
  change test (Program.family (s := s) i) = true at inside
  simp only [run, inside, ite_true, before, resume, built]

theorem actual_principal (i : SymbolicEntry.Input n) (p : Plan i.table i.ast)
    (arrived : run (Program.family (s := s) i) = .symbolic i p) :
    ∃ a ∈ (run (Program.family (s := s) i)).results, ∀ v out,
      Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [arrived]
  exact ⟨_,List.mem_singleton_self _,plan_exact i p⟩

theorem actual_exact (i : SymbolicEntry.Input n) (p : Plan i.table i.ast)
    (arrived : run (Program.family (s := s) i) = .symbolic i p) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ a ∈ (run (Program.family (s := s) i)).results, a.Up v out := by
  rw [arrived]
  change _ ↔ ∃ a ∈ [p.scheme i], a.Up v out
  simpa only [List.mem_singleton,exists_eq_left] using plan_exact (s := s) i p v out

theorem safe : FixedRejectionC692 := by
  intro s n i _ no
  generalize h : run i = o at no
  cases o with
  | symbolic => contradiction
  | inherited before => exact C691.CandidateSafety.candidate_rejection before no

theorem outside (i : Program s n) (notIn : test i = false) :
    run i = .inherited (.before (.before (.inherited (C691.original i)))) := by simp [run,notIn]

theorem keeps_returned (i : SymbolicEntry.Input n)
    (o : C691.BoundLambda.Stage (Program.family (s := s) i)) (has : o.results ≠ []) :
    resume i o = .inherited o := by
  cases o with
  | plan => rfl
  | before step =>
    cases step with
    | lambda => rfl
    | before older =>
      cases older with
      | plan => rfl
      | inherited base => cases base <;> first | rfl | contradiction

end Yulang.I144.C692.Outer
