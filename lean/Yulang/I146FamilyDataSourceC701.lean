import Yulang.I146CenteredSchemeBridgeC700

/-! Source-only family-data slice. Each visited request is a literal
Unit payload to a resolved declaration index. The result and negative
case refer to the independent typing judgment, not a compiled receipt. -/
namespace Yulang.I146.C701.FamilyData

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I144.C690.FamilySemantics (Exact Typed pure_branch productComp unionComp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty)

inductive Expr (table : List (SymbolicCenter.Ref n)) where
  | lit (b : Inference.Base)
  | emptyRecord
  | request (op : Nat) (d : SymbolicCenter.Ref n) (ref : table[op]? = some d)
  | pair (a b : Expr table)
  | variant (tag : Nat) (x : Expr table)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def Expr.ast : Expr table → Resolved 1
  | .lit b => .lit b
  | .emptyRecord => .emptyRecord
  | .request op _ _ => .request op (.lit .unit)
  | .pair a b => .pair a.ast b.ast
  | .variant tag a => .variant tag a.ast

def Expr.input (e : Expr table) : SymbolicEntry.Input n := ⟨table,e.ast⟩

def Expr.model (v : Fin n → Common.Ty) : Expr table → Computation
  | .lit b => pure (.base b)
  | .emptyRecord => pure Common.model.exactEmpty
  | .request _ x _ => FixedSend.requested x.declaration (v x.center)
  | .pair a b => productComp (a.model v) (b.model v)
  | .variant tag a => (Common.variant tag (a.model v).1,(a.model v).2)

theorem uniform_unit_request (table : List (SymbolicCenter.Ref n)) (op : Nat) (d : SymbolicCenter.Ref n)
    (found : table[op]? = some d) :
    Exact table (.request op (.lit .unit)) (fun v => FixedSend.requested d.declaration (v d.center)) := by
  intro v out
  have existsDecl := SymbolicTyping.declarations_found table v op d found
  change Typing _ [] (.request op (.lit .unit) : CommonEffectRecursiveSource.Expr 1) out ↔ _
  constructor
  · intro typed
    obtain ⟨sig,rq,localVars,ef,payload,result,row⟩ := (Typing.request_iff _ _ _ _ _).mp typed
    obtain rfl := Option.some.inj (rq.symm.trans existsDecl)
    exact ⟨result,fun j mem => row j (Or.inr (Or.inl mem))⟩
  · intro upper
    refine .request (signature := FixedSend.sig d.declaration (v d.center))
      (locals := fun _ => .top) (payloadRow := rowEmpty) existsDecl (.lit (comp_refl _)) upper.1 ?_
    intro p seen
    exact seen.elim False.elim (fun m => m.elim (upper.2 p) False.elim)

theorem independent_family_data_models (e : Expr table) :
    Exact table e.ast (fun v => e.model v) := by
  induction e with
  | lit b => exact Yulang.I144.C690.FamilySemantics.literal _ _
  | emptyRecord => exact Yulang.I144.C690.FamilySemantics.empty_record _
  | request op d found => exact uniform_unit_request _ _ _ found
  | pair l r il ir => exact Yulang.I144.C690.FamilySemantics.pair _ _ _ _ _ il ir
  | variant k t ih => exact Yulang.I144.C690.FamilySemantics.variant _ _ _ _ ih

def parse (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Option (Expr table)
  | .lit b => some (.lit b)
  | .emptyRecord => some .emptyRecord
  | .request op (.lit .unit) =>
    if h : op < table.length then some (.request op table[op] (List.getElem?_eq_getElem h)) else none
  | .pair l r => do return .pair (← parse table l) (← parse table r)
  | .variant k t => (parse table t).map (.variant k)
  | _ => none

theorem parse_on_ast (e : Expr table) : parse table e.ast = some e := by
  induction e with
  | lit b => rfl
  | emptyRecord => rfl
  | request op d found =>
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
    simp [Expr.ast,parse,inside]
  | pair l r il ir => simp [Expr.ast,parse,il,ir,bind,Option.pure_def]
  | variant k t ih => simp [Expr.ast,parse,ih]

end Yulang.I146.C701.FamilyData
