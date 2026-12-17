import Yulang.ArrowGroups

/-!
The first reply is the captured payload. The second is a fresh identity
function. Both calls of the same resumption must reinstall the skipped
inner handler (which appends 7), including its position outside the
pending application. The matching outer handler must stay off the
resumed stack. Otherwise its return clause would duplicate each pair.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Witness

open InfiniteOperationalCorrespondence (Model CoreType CoreComp CoreBinding rowView)
open InfiniteRowHygiene (emptyRow)
open RecursiveExecution (pureType)
open OperationPackets (Protocol Typing)
open Inference (Comp)

def machine : Machine 1 Nat Nat := ⟨fun _ => .int, fun x => x != 0, fun _ _ => .stuck⟩

private def slot : Inference.TyTerm Empty := .arrow (.base .int) .empty (.base .int) .empty

def api : Protocol Nat Nat Empty := ⟨fun _ => .scalar .int, fun _ => slot, fun _ => slot⟩

abbrev Code := Term 1 Nat Nat

def program (captured actual : Nat) : Code :=
  .letE (.lit captured)
    (.handler 0
      (.handler 1 (.app (.request 0 (.lam (.var 1))) (.lit actual))
        (.pair (.var 0) (.lit 7)) (.pair (.lit 8) (.lit 9)))
      (.pair (.var 0) (.var 0))
      (.pair (.app (.var 1) (.var 0)) (.app (.var 1) (.lam (.var 0)))))

private def observe : Nat → Job 1 Nat Nat → Head 1 Nat Nat
  | 0, j => next machine j
  | i+1, j => match next machine j with
    | .step j' => observe i j'
    | h => h

theorem resumed (captured actual : Nat) :
    observe 64 (.eval (program captured actual) []) =
      .done (.pair (.pair (.leaf captured) (.leaf 7)) (.pair (.leaf actual) (.leaf 7))) := by
  rfl

abbrev C := CoreComp 1 Nat
abbrev T := CoreType 1 Nat
private def int : T := .base .int
private def callback : T := .arrow int emptyRow int emptyRow
private def pair : T := .pair int int
private def single : RecursiveRows.SetRow 1 Nat := fun o => o = Directed.raw 0

def expected : C := (.pair pair pair, single)

def noneAt : Empty → C := Empty.elim

private def σ := api.eval noneAt
private abbrev Check := Typing σ

private theorem refl (c : C) : Comp.le (Model 1 Nat) c c := ⟨.refl _,fun _ => id⟩

private theorem closed : OperationPackets.Related σ noneAt [] [] :=
  RecursiveEffects.EnvRel.nil _ _ _ _

private theorem leaf {bs} : Check bs (.lit .int) (pureType int) :=
  .lit (refl _)

private theorem makePair {bs x y t row}
    (l : Check bs x (t,row)) (r : Check bs y (t,row)) :
    Check bs (.pair x y) (.pair t t,row) :=
  .pair l r ⟨.refl _,fun _ h => h.elim id id⟩

private theorem inner :
    Check [.mono (pureType int)] (.handler 1 (.app (.request 0 (.lam (.var 1))) (.lit .int))
      (.pair (.var 0) (.lit .int)) (.pair (.lit .int) (.lit .int))) (pair,single) := by
  refine .handler (input := (int,single)) (returned := pureType pair) (operated := pureType pair)
    ?_ ?_ ?_ (.unionElim (.refl _) (.refl _)) ?_
  · refine .app (a := pureType int) (b := pureType int) (ef := single) ?_ leaf ?_
    · refine .request (er := emptyRow) ?_ (.refl _) ?_
      · refine .lam (a := pureType int) (b := pureType int) ?_ (refl _)
        exact .var rfl (.mono (refl _))
      · intro _ h
        exact h.elim False.elim (fun r => r.elim id False.elim)
    · exact ⟨.refl _,fun _ h => h.elim id False.elim⟩
  · exact makePair (.var rfl (.mono (refl _))) leaf
  · exact makePair leaf leaf
  · exact fun _ h => h.elim And.left (fun r => r.elim False.elim False.elim)

private theorem useReply {bs : List (CoreBinding 1 Nat)} {x}
    (reply : Check bs x (pureType callback))
    (atOne : bs[1]? = some (.mono (pureType (.arrow callback emptyRow pair single)))) :
    Check bs (.app (.var 1) x) (pair,single) := by
  refine .app (a := pureType callback) (b := (pair,single)) (ef := emptyRow)
    (.var atOne (.mono (refl _))) reply ?_
  exact ⟨.refl _,fun _ h => h.elim False.elim id⟩

theorem inferred (captured actual : Nat) :
    Instance (infer machine api [] (program captured actual)) noneAt expected := by
  apply (infer_iff _ _ _ _ _ closed expected).mpr
  refine RecursiveEffects.Typing.letComputed (a := pureType int) (b := expected) ?_ ?_ ?_
  · exact leaf
  · refine .handler (input := (pair,single)) (returned := pureType (.pair pair pair))
      (operated := expected) ?_ ?_ ?_ ?_ ?_
    · exact inner
    · exact makePair (.var rfl (.mono (refl _))) (.var rfl (.mono (refl _)))
    · refine makePair (useReply (.var rfl (.mono (refl _))) rfl) (useReply ?_ rfl)
      exact .lam (a := pureType int) (b := pureType int) (.var rfl (.mono (refl _))) (refl _)
    · exact .unionElim (.refl _) (.refl _)
    · exact fun _ h => h.elim And.left (fun r => r.elim False.elim id)
  · exact ⟨.refl _,fun _ h => h.elim False.elim id⟩

theorem safe (captured actual : Nat) :
    Typed machine σ expected (.eval (program captured actual) []) := by
  refine sound machine api [] _ noneAt expected (inferred captured actual) ⟨[],closed,?_⟩
  intro _ i b hit
  simp at hit

/-- A leaf of type int cannot serve as a callback payload. -/
theorem rejects (c : C) : ¬ Instance (infer machine api [] (.request 0 (.lit 4))) noneAt c := by
  intro accepted
  have h := (infer_iff machine api [] _ noneAt closed c).mp accepted
  cases h with
  | request payload _ _ =>
    cases payload with
    | lit le =>
      have impossible := StructuralBase.scalar_preserved le.1 (observed := .int) rfl
      exact impossible

end Yulang.UnifiedInference.ArrowPackets.Witness
