import Yulang.I143SymbolicResume680
import Yulang.I143StructuredUpper679

/-! An independent characterization of the real annotated application,
including a type-annotation edit and a captured external computation
row. No constraint dump, solver path, or answer is used for typing. -/
namespace Yulang.I143.C680.AnnotatedFamily

open Yulang.I143.C679
open Yulang.I143.C679.NoFiniteProbes (edge outerWith)
open Yulang.I142.C677 (Input Declarative External)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open Core.PresenceGeneration (TyTerm Comp)
open LetEta (pure comp_refl widen)

variable {s : Nat}
def t : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
def ar {α : Type} (a b : TyTerm α) : TyTerm α := .arrow a .empty b .empty
def declaration (key : Nat) : Declaration Empty := ⟨1,key,[],t,ar (ar t t) t⟩
def sig (key : Nat) := CommonEffectDeclarationInterpretation.interpret Empty.elim (declaration key)
def unitTy : Common.Ty := .base .unit
def boolTy : Common.Ty := .base .bool
def retTy : Common.Ty := edge .top unitTy
def kTy (a : Common.Ty) := outerWith Common.rowEmpty Common.rowEmpty unitTy a

def bound (arg result : TyTerm Empty) : TyTerm Empty :=
  ar (ar arg result) (.base .unit)

def fn (arg result : TyTerm Empty) : TyTerm Empty := ar (bound arg result) (.base .bool)

def handler : Resolved s := .handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1)

def input (key : Nat) (arg result : TyTerm Empty) (immediate : List Nat) : Input s :=
  ⟨[declaration key],[⟨fn arg result,immediate⟩],.app (.var 0) handler⟩

theorem typed_mono_call (ss : List SemanticSignature) (env : List (Binding s))
    (x : Expr s) (i : Nat) (a b : Common.Ty) (row : Common.Row) (out : Computation)
    (lookup : env[i]? = some (.mono (edge a b,row))) :
    Typing ss env (.app (.var i) x) out ↔
      Typing ss env x (pure a) ∧ Comp.le Common.model (b,row) out := by
  constructor
  · intro h
    obtain ⟨arg,result,er,hf,hx,upper⟩ := (Typing.app_iff _ _ _ _ _).mp h
    have mono := (PurePairLet.mono_var lookup).mp hf
    have dom := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp mono.1
    refine ⟨widen hx ⟨dom.1,dom.2.1⟩,Common.subtype_trans dom.2.2.1 upper.1,?_⟩
    intro o member
    exact upper.2 o (Or.inl (mono.2 o member))
  · rintro ⟨arg,up⟩
    refine .app (a := pure a) (b := pure b) (ef := row)
      (.var lookup (.mono (comp_refl _))) arg ?_
    exact ⟨up.1,fun o h => h.elim (up.2 o) False.elim⟩

theorem handler_exact (key : Nat) (env : List (Binding s)) (out : Computation) :
    Typing [sig key] env (handler (s := s)).embed out ↔
      ∀ a : Common.Ty, Common.Subtype (kTy a) out.1 := by
  change Typing [sig key] env
    (.handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1)) out ↔ _
  constructor
  · intro typed a
    obtain ⟨chosen,found,_,action,_,act,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    have signature : chosen = sig key := (Option.some.inj found).symm
    subst chosen
    let ls : Fin (sig key).locals → Common.Ty := fun _ => a
    obtain ⟨_,body,v,_⟩ := arms ls
    have actual := (PurePairLet.mono_var (i := 1) rfl).mp body
    have least : Comp.le Common.model (pure unitTy) action := (Typing.lit_iff _ _ _ _).mp act
    have arrows : Common.Subtype (kTy a)
        (Comp.arrow Common.model (pure ((sig key).output ls)) action) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _, Common.rowLe_refl _,least.1,least.2⟩
    exact Common.subtype_trans arrows (Common.subtype_trans actual.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp v).2)
  · intro all
    let op (ls : Fin (sig key).locals → Common.Ty) := pure (kTy (ls ⟨0,by change 0 < 1; decide⟩))
    refine .handler (signature := sig key) (input := pure unitTy) (returned := pure retTy)
      (operated := op) rfl rfl (.lit (comp_refl _))
      (.lam (a := pure .top) (b := pure unitTy) (.lit (comp_refl _)) (comp_refl _)) ?_ ?_ ?_
    · intro ls
      exact .var rfl (.mono (comp_refl _))
    · intro ls
      let a := ls ⟨0,by change 0 < 1; decide⟩
      apply (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
      exact ⟨Common.subtype_trans (Yulang.I143.C679.ArrowJoin.arrow_mono _ _
        (CommonEffectTypeNormalisation.subtype_top _) (Common.subtype_refl _)) (all a),all a⟩
    · intro ls o h
      rcases h with closed | l | r
      · obtain ⟨_,empty,_⟩ := closed.1
      · exact l.elim
      · exact r.elim

def seen (arg result : TyTerm Empty) (keys : List Nat) : Computation :=
  External.eval s ⟨fn arg result,keys⟩

theorem family_exact (key : Nat) (arg result : TyTerm Empty) (keys : List Nat) (out : Computation) :
    Declarative (input (s := s) key arg result keys) out ↔
      Common.Subtype (edge .bottom .top) (arg.eval Common.model Empty.elim) ∧
        Common.Subtype (result.eval Common.model Empty.elim) .bottom ∧
        Comp.le Common.model (boolTy,(seen (s := s) arg result keys).2) out := by
  let anf := (bound arg result).eval Common.model Empty.elim
  let obs := seen (s := s) arg result keys
  change Typing [sig key] [.mono obs] (.app (.var 0) (handler (s := s)).embed) out ↔ _
  have known : obs = (edge anf boolTy,obs.2) := rfl
  rw [typed_mono_call _ _ _ 0 anf boolTy obs.2 _ (congrArg (fun c => some (Binding.mono c)) known)]
  rw [handler_exact]
  have cond := StructuredUpper.structured Common.rowEmpty Common.rowEmpty Common.rowEmpty Common.rowEmpty
    Common.rowEmpty Common.rowEmpty unitTy unitTy
    (arg.eval Common.model Empty.elim) (result.eval Common.model Empty.elim)
  constructor
  · rintro ⟨ht,le⟩
    exact ⟨(cond.mp ht).1,(cond.mp ht).2.1,le⟩
  · rintro ⟨argOK,resOK,le⟩
    exact ⟨cond.mpr ⟨argOK,resOK,Common.rowLe_refl _,Common.rowLe_refl _,
      Common.subtype_refl _,Common.rowLe_refl _⟩,le⟩

end Yulang.I143.C680.AnnotatedFamily
