import Yulang.I144OpenBodyC691

/-! A lambda with an actually referenced binder. Its scheme shares the
same computation slot throughout the body, even across ordinary solver
calls. Open finite-model compilation may still decline other syntax. -/
namespace Yulang.I144.C691.BoundLambda
open C690.Fragment (Program F test)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

def env (a : Computation) : Fin 1 → Computation := fun _ => a

theorem environment_exact (a : Computation) :
    OpenBody.bindings (env a) = [.mono a] := rfl

inductive Plan (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Type where
  | root (e : Resolved 1) (body : OpenBody.Packet table 0 e) : Plan table e
  | bound (e : Resolved 1) (body : OpenBody.Packet table 1 e) : Plan table (.lam e)

def emptyEnv : Fin 0 → Computation := Fin.elim0

def Plan.scheme : (i : SymbolicEntry.Input n) → Plan i.table i.ast → Scheme (Program.family (s := s) i)
  | ⟨_,_⟩,.root _ q =>
    { Params := fun v => { _unit : Unit // q.code.Holds v emptyEnv }
      instantiate := fun v _ => q.code.read v emptyEnv
      sound := fun v w => (q.exact v emptyEnv _).mpr ⟨w.property,comp_refl _⟩ }
  | ⟨_,.lam _⟩,.bound _ q =>
    { Params := fun v => {a : Computation // q.code.Holds v (env a)}
      instantiate := fun v w => pure (Comp.arrow Common.model w.val (q.code.read v (env w.val)))
      sound := fun v w =>
        let candidate := (q.exact v (env w.val) _).mpr ⟨w.property,comp_refl _⟩
        .lam (by simpa only [environment_exact] using candidate) (comp_refl _) }

theorem exact_scheme (i : SymbolicEntry.Input n) (p : Plan i.table i.ast) (v : Fin n → Common.Ty)
    (out : Computation) :
    C690.Interface.Typed (Program.family (s := s) i) v out ↔ (p.scheme (s := s) i).Up v out := by
  obtain ⟨table,term⟩ := i
  cases p with
  | root e body =>
    exact (body.exact v emptyEnv out).trans
      ⟨fun ⟨h,le⟩ => ⟨⟨(),h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.property,le⟩⟩
  | bound e body =>
    have rules (a b : Computation) :
        Typing (SymbolicTyping.semantics table v) [.mono a] e.embed b ↔
        body.code.Holds v (env a) ∧ Comp.le Common.model (body.code.read v (env a)) b := by
      simpa only [environment_exact] using body.exact v (env a) b
    have sem := C690.BindingConstructors.lambda_scheme (SymbolicTyping.semantics table v) []
      e.embed (fun a => body.code.Holds v (env a)) (fun a => body.code.read v (env a)) rules out
    exact sem.trans ⟨fun ⟨a,h,le⟩ => ⟨⟨a,h⟩,le⟩,fun ⟨w,le⟩ => ⟨w.val,w.property,le⟩⟩

def compile (table : List (SymbolicCenter.Ref n)) : (e : Resolved 1) → Option (Plan table e)
  | .lam e => (OpenBody.compile table 1 e).map (.bound e)
  | e => (OpenBody.compile table 0 e).map (.root e)

inductive Stage : Program s n → Type 1 where
  | before {i : Program s n} : ClosedLambda.Stage i → Stage i
  | plan (i : SymbolicEntry.Input n) : Plan i.table i.ast → Stage (Program.family i)

def Stage.results : {i : Program s n} → Stage i → List (Scheme i)
  | _, .before prev => prev.results
  | _, .plan i p => [p.scheme i]

def step (i : SymbolicEntry.Input n) (prior : ClosedLambda.Stage (Program.family (s := s) i)) :
    Stage (Program.family (s := s) i) :=
  match prior with
  | .before (.inherited (.deferred _)) =>
    match compile i.table i.ast with
    | some p => .plan i p
    | none => .before prior
  | _ => .before prior

def candidate (i : Program s n) : Stage i :=
  if test i then match i with
    | .ground g => .before (ClosedLambda.candidate (.ground g))
    | .family x => step x (ClosedLambda.candidate (.family x))
  else .before (.before (.inherited (original i)))

theorem actual_plan (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    {waiting : Pending (Program.family (s := s) i)}
    (old : ClosedLambda.candidate (Program.family (s := s) i) = .before (.inherited (.deferred waiting)))
    (p : Plan i.table i.ast) (ready : compile i.table i.ast = some p) :
    candidate (Program.family (s := s) i) = .plan i p := by
  change test (Program.family (s := s) i) = true at inside
  simp only [candidate,inside,ite_true,old,step,ready]

theorem actual_principal (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i))
    {waiting : Pending (Program.family (s := s) i)}
    (old : ClosedLambda.candidate (Program.family (s := s) i) = .before (.inherited (.deferred waiting)))
    (p : Plan i.table i.ast) (ready : compile i.table i.ast = some p) :
    ∃ a ∈ (candidate (Program.family (s := s) i)).results, ∀ v out,
      C690.Interface.Typed (Program.family (s := s) i) v out ↔ a.Up v out := by
  rw [actual_plan i inside old p ready]
  exact ⟨_,List.mem_singleton_self _,exact_scheme i p⟩

end Yulang.I144.C691.BoundLambda
