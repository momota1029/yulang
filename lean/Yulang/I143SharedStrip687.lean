import Yulang.I143LiteralCallReject687

/-! Real pure-condition branch duplication does not duplicate the
captured row. Compare semantic models, not residual bytes. -/
namespace Yulang.I143.C687.SharedStrip
open Common (Ty rowLe rowJoin rowEmpty)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open Core.PresenceGeneration (Comp extend TyTerm)
open C679.LetEta (comp_refl pure)
open C679.PurePairLet (mono_var)
open Yulang.I142.C677 (Input External Declarative raw infer)

def bool : Ty := .base .bool
def flag : Computation := pure bool

theorem branch_same {S : List SemanticSignature} {Γ : List (Binding s)} {cond a : Nat} {A C : Computation}
    (flagAt : Γ[cond]? = some (.mono flag)) (actionAt : Γ[a]? = some (.mono A)) :
    Typing S Γ (.branch (.var cond) (.var a) (.var a)) C ↔ Typing S Γ (.var a) C := by
  constructor
  · intro h
    cases h with
    | branch _ l r held =>
      rename_i _ L R _
      have lower := (mono_var actionAt).mp l
      have joinOrder := (Common.common_union_is_join L.1 R.1 _).mp (Common.subtype_refl (.union L.1 R.1))
      exact (mono_var actionAt).mpr
        ⟨Common.subtype_trans lower.1 (Common.subtype_trans joinOrder.1 held.1),
          fun p h => held.2 p (Or.inr (Or.inl (lower.2 p h)))⟩
  · intro h
    have base := (mono_var actionAt).mp h
    refine .branch (eg := rowEmpty) (a := A) (b := A)
      (.var flagAt (.mono (comp_refl flag))) (.var actionAt (.mono (comp_refl A)))
      (.var actionAt (.mono (comp_refl A))) ?_
    exact ⟨(Common.common_union_is_join _ _ _).mpr ⟨base.1,base.1⟩,
      fun p h => h.elim False.elim (fun h => base.2 p (h.elim id id))⟩

theorem handler_congr {S : List SemanticSignature} {Γ : List (Binding s)} (permissions)
    (k : Nat) (x y ret arm : Expr s) (out : Computation)
    (a : ∀ c, Typing S Γ x c ↔ Typing S Γ y c) :
    Typing S Γ (.handler permissions k x ret arm) out ↔ Typing S Γ (.handler permissions k y ret arm) out := by
  rw [Typing.handler_iff,Typing.handler_iff]
  exact ⟨fun ⟨sig,mem,ok,old,val,m0,m1,m2⟩ => ⟨sig,mem,ok,old,val,(a old).mp m0,m1,m2⟩,
    fun ⟨sig,mem,ok,old,val,m0,m1,m2⟩ => ⟨sig,mem,ok,old,val,(a old).mpr m0,m1,m2⟩⟩

def key : Nat := 44
def declaration : Declaration Empty := ⟨0,key,[],.base .unit,.base .bool⟩
def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim declaration
def strip : Expr 1 := .handler .all 0 (.var 1) (.var 0) (.lit .bool)
def strip2 : Expr 1 := .handler .all 0 (.branch (.var 0) (.var 1) (.var 1)) (.var 0) (.lit .bool)
def env (A : Computation) : List (Binding 1) := [.mono flag,.mono A]

def least (A : Computation) : Computation :=
  (.union A.1 bool,CommonSignedRows.commonResidual [key] A.2)

theorem equivalent (A out : Computation) :
    Typing [sig] (env A) strip2 out ↔ Typing [sig] (env A) strip out :=
  handler_congr .all 0 _ _ _ _ out (fun _ => branch_same (A := A) rfl rfl)

theorem handler_minimum (Γ : List (Binding 1)) (source : Expr 1) (A out : Computation)
    (minOf : ∀ r, Typing [sig] Γ source r ↔ Comp.le Common.model A r) :
    Typing [sig] Γ (.handler .all 0 source (.var 0) (.lit .bool)) out ↔ Comp.le Common.model (least A) out := by
  constructor
  · intro typed
    obtain ⟨s,found,_,action,ret,body,returnValue,interprets⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    obtain rfl := (Option.some.inj found).symm
    have before := (minOf action).mp body
    have normal := (mono_var (i := 0) rfl).mp returnValue
    obtain ⟨v,rule,below,row⟩ := interprets (fun _ => .top)
    have after : Comp.le Common.model (pure bool) v := by cases rule with | lit h => exact h
    have union := (CommonEffectUniversalArms.union_le_iff _ _ _).mp below
    exact ⟨(CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_trans before.1 (Common.subtype_trans normal.1 union.1),
          Common.subtype_trans after.1 union.2⟩,
      fun p seen => row p (Or.inl ⟨before.2 p seen.1,seen.2⟩)⟩
  · intro bound
    refine .handler (signature := sig) (input := A) (returned := pure A.1) (operated := fun _ => pure bool)
      rfl rfl ((minOf A).mpr (comp_refl _)) (.var rfl (.mono (comp_refl _)))
      (fun _ => .lit (comp_refl _)) (fun _ => bound.1) ?_
    intro _ p seen
    rcases seen with original | extra
    · exact bound.2 p original
    · exact extra.elim False.elim False.elim

theorem strip_least (A out : Computation) : Typing [sig] (env A) strip out ↔ Comp.le Common.model (least A) out :=
  handler_minimum (env A) (.var 1) A out (fun _ => mono_var (i := 1) rfl)

theorem both_least (A out : Computation) : Typing [sig] (env A) strip2 out ↔ Comp.le Common.model (least A) out :=
  (equivalent A out).trans (strip_least A out)

def plain (action : External) : Input 1 :=
  ⟨[declaration],[⟨.base .bool,[]⟩,action],.handler .all 0 (.var 1) (.var 0) (.lit .bool)⟩
def repeated (action : External) : Input 1 :=
  ⟨[declaration],[⟨.base .bool,[]⟩,action],
    .handler .all 0 (.branch (.var 0) (.var 1) (.var 1)) (.var 0) (.lit .bool)⟩

theorem authored_models (action : External) (out : Computation) :
    Declarative (repeated action) out ↔ Declarative (plain action) out :=
  equivalent (action.eval 1) out

theorem generated_models (action : External) (out : Computation) :
    (raw (repeated action)).Holds (extend Empty.elim out) ↔ (raw (plain action)).Holds (extend Empty.elim out) :=
  (Yulang.I142.C677.raw_models_exact142 _ out).trans
    ((authored_models action out).trans (Yulang.I142.C677.raw_models_exact142 _ out).symm)

theorem deferred_models (action : External)
    (first : infer (plain action) = .deferred f) (second : infer (repeated action) = .deferred g)
    (out : Computation) : f.Holds (extend Empty.elim out) ↔ g.Holds (extend Empty.elim out) :=
  (C678.actualDeferred_exact _ _ first out).trans
    ((authored_models action out).symm.trans (C678.actualDeferred_exact _ _ second out).symm)

end Yulang.I143.C687.SharedStrip
