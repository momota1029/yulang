import Yulang.ArrowQualified
import Yulang.ArrowShared
import Yulang.ArrowWitness
import Yulang.QualifiedCall

/-!
Reuse the declarations and two possible implementations of the display
role from `QualifiedExecution.Call`. Here the method sends a closure
capturing its argument and applies the reply to a second number. Two
replies to the same request distinguish the captured and supplied values.
-/
namespace Yulang.UnifiedInference.ArrowPackets.DictionaryExample

open QualifiedExecution.Call (db caller result signature rule both)
open RecursiveExecution.Stream (atom)
open DictionaryParameters
open InfiniteRowHygiene (emptyRow)
open InfiniteOperationalCorrespondence (CoreComp Model)
open Roles.Examples (display int)
open Witness (machine api)
open Inference (Comp)

def source (x y : Nat) : Link.Code 1 Nat Nat where
  requires := [display (.var 0)]
  methods i := some (.finish (.lam (if i.key = 1 then
    .app (.request 7 (.lam (.var 1))) (.lit y) else .var 0)))
  client := .finish (.app (.var 0) (.lit x))

private theorem refl (c : CoreComp 1 Nat) : Comp.le (Model 1 Nat) c c :=
  ⟨.refl _,fun _ => id⟩

private theorem judgment (x y : Nat) :
    Catalog.Typing db (caller true) machine (api.eval (caller true).outer) (fun _ => [])
      [] (source x y) (result true) := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,?_,?_⟩
  · intro g reach
    have resolved := Catalog.resolved QualifiedExecution.Call.valid
      (QualifiedExecution.Call.solution true).1 g reach
    refine ⟨resolved,?_⟩
    have member := (closure_exact _ _ _ _).mpr reach
    change g ∈ [display int] at member
    cases List.mem_singleton.mp member
    intro i mem _
    change i ∈ [rule true] at mem
    cases List.mem_singleton.mp mem
    refine ⟨_,rfl,.finish ?_⟩
    refine RecursiveEffects.Typing.lam (a := atom) (b := result true) ?_ (refl _)
    refine .app (a := atom) (b := atom) (ef := (result true).2) ?_ (.lit (refl _)) ?_
    · refine .request (er := emptyRow) ?_ (.refl _) ?_
      · refine .lam (a := atom) (b := atom) ?_ (refl _)
        exact .var (n := 1) (b := .mono atom) rfl (.mono (refl _))
      · exact fun _ h => h.elim False.elim (fun r => r.elim id False.elim)
    · exact ⟨.refl _, fun _ h => h.elim id False.elim⟩
  · refine .finish (.app (a := atom) (b := result true) (ef := emptyRow) ?_ (.lit (refl _)) ?_)
    · exact .var (n := 0) (b := .mono (signature true)) rfl (.mono (refl _))
    · exact ⟨.refl _,fun _ h => h.elim False.elim id⟩

theorem accepted (cut x y : Nat) :
    ∃ published, Catalog.infer cut db machine api [] [] (source x y) = some published ∧
      QualifiedExecution.Instance db published (caller true) (result true) :=
  (Catalog.infer_iff (helpers := fun _ => []) (bs := []) cut QualifiedExecution.Call.valid
    (fun _ => RecursiveEffects.EnvRel.nil _ _ _ _) (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr
    (judgment x y)

theorem safe (x y : Nat) :
    Link.Runs machine (api.eval (caller true).outer) (result true)
      (Link.start db (caller true) (source x y) [] []) := by
  obtain ⟨_,published,typed⟩ := accepted 1 x y
  have empty (θ) : Link.Outer db (caller true) machine api θ [] [] :=
    ⟨[],RecursiveEffects.EnvRel.nil _ _ _ _,by intro _ _ _ hit; simp at hit⟩
  exact ((Catalog.sound QualifiedExecution.Call.valid published typed).2 [] empty).2 [] (empty _)

private def observe : Nat → Job 1 Nat Nat → Head 1 Nat Nat
  | 0, j => next machine j
  | i+1, j => match next machine j with
    | .step j' => observe i j'
    | h => h

private def twoReplies (x y : Nat) :=
  match Link.start db (caller true) (source x y) [] [] with
  | none => none
  | some j =>
    match observe 32 j with
    | .request m packet stack =>
      some (m, observe 32 (plug stack packet), observe 32 (plug stack (.closure (.var 0) [])))
    | _ => none

theorem resumed (x y : Nat) :
    twoReplies x y = some (Directed.raw 7, .done (.leaf x), .done (.leaf y)) := by
  with_unfolding_all rfl

theorem ambiguous (cut x y : Nat) (c : CoreComp 1 Nat) :
    ¬ ∃ published, Catalog.infer cut db machine api [] [] (source x y) = some published ∧
      QualifiedExecution.Instance db published both c := by
  rintro ⟨_,ok,typed⟩
  have resolved := (Catalog.sound QualifiedExecution.Call.valid ok typed).1 _
    (.root _ List.mem_cons_self)
  obtain ⟨i,chosen,_⟩ := resolved.2.2.2
  change [rule false, rule true] = [i] at chosen
  cases chosen

/-- Neither the client type nor its visibility can justify sending an
integer when the selected implementation must send a function. -/
theorem malformed (cut x y : Nat) (c : CoreComp 1 Nat) :
    ¬ ∃ published, Catalog.infer cut db machine api [] [] { source x y with
        methods := fun _ => some (.finish (.lam (.request 7 (.lit 4)))) } = some published ∧
      QualifiedExecution.Instance db published (caller true) c := by
  rw [Catalog.infer_iff (helpers := fun _ => []) (bs := []) cut QualifiedExecution.Call.valid
    (fun _ => RecursiveEffects.EnvRel.nil _ _ _ _) (RecursiveEffects.EnvRel.nil _ _ _ _)]
  intro typing
  have required := typing.methods _ (.root _ List.mem_cons_self)
  obtain ⟨_,eq,body⟩ := required.2 (rule true) (show rule true ∈ [rule true] from .head _)
    ⟨rfl,fun _ => int,rfl⟩
  cases Option.some.inj eq
  cases body with
  | finish typed =>
    cases typed with
    | lam request _ =>
      cases request with
      | request payload _ _ =>
        cases payload with
        | lit le => exact StructuralBase.scalar_preserved le.1 (observed := .int) rfl

/-- The hidden implementation must be present before publication. -/
theorem missing (cut x y : Nat) :
    Catalog.infer cut db machine api [] [] { source x y with
      methods := fun i => if i.key = 1 then (source x y).methods i else none } = none := by
  rfl

open QualifiedExecution.Call (compiled inferred solution)
open RecursiveExecution.Stream (protocol)

private def literals : Lowering.Literals machine protocol.describe :=
  Lowering.scalars (fun _ => rfl)

/-- The layout frontend runs its own compiled body under either choice
of visibility, without reproving any client or method typing. -/
theorem original (b : Bool) :
    Link.Runs machine (protocol.eval (caller b).outer) (result b)
      (Link.start db (caller b) (Qualified.executable literals compiled) [] []) := by
  have execution := (Qualified.soundWith (p := protocol) (frame := bare)
    (stage := RecursiveExecution.unchanged) (ctx := []) (src := QualifiedExecution.Call.src)
    literals QualifiedExecution.Call.valid inferred (solution b)).2
  exact execution.safe [] Qualified.bare_helpers []
    ⟨[],RecursiveEffects.EnvRel.nil _ _ _ _,by intro _ _ _ hit; simp at hit⟩

private def client (x : Nat) : Session.Client 1 Nat Nat Empty :=
  ⟨[],(source x 23).requires,(source x 23).client⟩

private def call (x : Nat) : Session.Call 1 Nat Nat Empty :=
  ⟨client x,[]⟩

private def reply (job : Option (Job 1 Nat Nat)) : Option Nat := do
  let j ← job
  let .request m packet stack := observe 32 j | none
  if m.key != 7 then none else
    let .done (.leaf y) := observe 32 (plug stack packet) | none
    return y

/-- Executable regression. Report preparation attempts, published
schemes, distinct goals, and whether every job retained its own argument. -/
def batchExample (n : Nat) : Nat × Nat × Nat × Bool :=
  let xs := List.range n
  let methods := (source 0 23).methods
  let prepared := Session.batch db machine api [] methods 1 (xs.map client)
  let calls := xs.map call
  let goals := closure db (caller true) (calls.flatMap (fun t => t.query.requires))
  let jobs := Session.run db (caller true) methods [] calls
  (prepared.1,(prepared.2.filter (·.isSome)).length,goals.length,jobs.map reply == xs.map some)

#guard batchExample 0 == (0,0,0,true)
#guard batchExample 200 == (2,200,1,true)
#guard (Session.batch db machine api [] (fun _ => none) 1 [client 1,client 2]).1 == 1
#guard (Session.batch db machine api [] (fun _ => none) 1 [client 1,client 2]).2.all (·.isNone)
#guard (Session.run db both (source 0 23).methods [] [call 1,call 2]).all (·.isNone)

end Yulang.UnifiedInference.ArrowPackets.DictionaryExample
