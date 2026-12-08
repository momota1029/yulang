import Yulang.I144FinitePositiveC694

namespace Yulang.I144.C694.Chain
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open C693.GroundSchema.Plus.ExtremalControls
  (declaration sourceValue action returned fetched queued)
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Binding Typing)
open CommonEffectRequestGeneration (Computation)
open CommonEffectDeclarationInterpretation (interpret)
open Yulang.I143.C679.LetEta (pure comp_refl)
open C690.HandlerComposition (operation returns)

def nestedChain (n k : Nat) : Resolved 2 :=
  match n with
  | 0 => .var k
  | n+1 => .letE (.request 1 (.lit .unit))
      (.pair (.app (.var (k+2)) (.var 0)) (nestedChain n (k+1)))

def input (n : Nat) : Input 2 :=
  ⟨[declaration 1,sourceValue],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) (nestedChain n 0)⟩

def sig := interpret Empty.elim (declaration 1)
def pick := interpret Empty.elim sourceValue
def table := [sig,pick]
def domain (l : Fin sig.locals → Common.Ty) : Computation := pure (sig.output l)
def base (l : Fin sig.locals → Common.Ty) : List (Binding 2) := operation [] sig l action
def stack (l : Fin sig.locals → Common.Ty) (k : Nat) : List (Binding 2) :=
  List.replicate k (.mono (domain l)) ++ base l

def out (n : Nat) (payload : Common.Ty) : Computation :=
  match n with
  | 0 => pure payload
  | n+1 => (Common.model.pair action.1 (out n payload).1,
      Common.rowJoin fetched (Common.rowJoin queued (out n payload).2))

theorem stack_step (l : Fin sig.locals → Common.Ty) (k : Nat) :
    stack l (k+1) = .mono (domain l) :: stack l k := by
  simp only [stack,List.replicate_succ,List.cons_append]

theorem at_value (l : Fin sig.locals → Common.Ty) (k : Nat) :
    (stack l k)[k]? = some (.mono (pure (sig.input l))) := by
  unfold stack
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_replicate,Nat.sub_self]
  rfl

theorem at_cont (l : Fin sig.locals → Common.Ty) (k : Nat) :
    (stack l k)[k+1]? = some (.mono (pure (Comp.arrow Common.model (domain l) action))) := by
  unfold stack
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_replicate,Nat.add_sub_cancel_left]
  rfl

theorem is_typed (n k : Nat) (l : Fin sig.locals → Common.Ty) :
    Typing table (stack l k) (nestedChain n k).embed (out n (sig.input l)) := by
  induction n generalizing k with
  | zero => exact .var (at_value l k) (.mono (comp_refl _))
  | succ n ih =>
    have first : Typing table (stack l k) (.request 1 (.lit .unit)) (sig.output l,fetched) :=
      .request (signature := pick) (locals := fun _ => sig.output l) (payloadRow := Common.rowEmpty)
        rfl (.lit (comp_refl _)) (Common.subtype_refl _) (Common.rowLe_refl _)
    have cont : Typing table (stack l (k+1)) (.var (k+2))
        (pure (Comp.arrow Common.model (domain l) action)) :=
      .var (at_cont l (k+1)) (.mono (comp_refl _))
    have val : Typing table (stack l (k+1)) (.var 0) (domain l) := by
      rw [stack_step]
      exact .var rfl (.mono (comp_refl _))
    have called : Typing table (stack l (k+1)) (.app (.var (k+2)) (.var 0)) action :=
      .app cont val ⟨Common.subtype_refl _,fun _ ev => ev.elim False.elim id⟩
    have together : Typing table (stack l (k+1))
        (.pair (.app (.var (k+2)) (.var 0)) (nestedChain n (k+1)).embed)
        (Common.model.pair action.1 (out n (sig.input l)).1,
          Common.rowJoin queued (out n (sig.input l)).2) :=
      .pair called (ih (k+1)) (comp_refl _)
    rw [stack_step] at together
    exact .letComputed first together (comp_refl _)

def row (n : Nat) : Common.Row :=
  match n with
  | 0 => Common.rowEmpty
  | n+1 => Common.rowJoin fetched (Common.rowJoin queued (row n))

theorem out_row (n : Nat) (payload : Common.Ty) :
    (out n payload).2 = row n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [out,row,ih]; rfl

theorem input_typed (n : Nat) :
    Declarative (input n) (CommonSyntax.Layer.top,
      Common.rowJoin (CommonSignedRows.commonResidual [sig.key] queued)
        (Common.rowJoin returned.2 (row n))) := by
  have body : Typing (scopes := 2) table [] (.request 0 (.lit .bool)) action :=
    .request (signature := sig) (locals := fun _ => .base .bool) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) (Common.rowLe_refl _)
  have after : Typing (scopes := 2) table (returns [] action) (.var 0) returned :=
    .var rfl (.mono (comp_refl _))
  exact .handler (signature := sig) (operated := fun l => out n (sig.input l)) rfl rfl body after
    (fun l => is_typed n 0 l)
    (fun _ => CommonEffectTypeNormalisation.subtype_top _)
    (fun l => by
      change Common.rowLe
        (Common.rowJoin (CommonSignedRows.commonResidual [sig.key] queued)
          (Common.rowJoin Common.rowEmpty (out n (sig.input l)).2))
        (Common.rowJoin (CommonSignedRows.commonResidual [sig.key] queued)
          (Common.rowJoin Common.rowEmpty (row n)))
      rw [out_row n (sig.input l)]
      exact Common.rowLe_refl _)

def testedDepths : List Nat := [0,1,2,3,4,5,8,16,32]

def meetsThreshold (n : Nat) : Bool :=
  let credit := 2*n+2
  let a := probeSearch 2 (credit-1) (input n)
  let b := probeSearch 2 credit (input n)
  let d := probeSearch 2 (credit+4) (input n)
  a.2.isNone && b.2.isSome && (b.1 == 0) && d.2.isSome && (d.1 == 4)

end Yulang.I144.C694.Chain
