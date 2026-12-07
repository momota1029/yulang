import Yulang.I143AxisResume680
import Yulang.I143AnnotatedFamily680

/-! An independently typed real application with three distinct rigid
source indices in one operation response. The literal target type is
still supplied by the source context, not selected by the solver. -/
namespace Yulang.I143.C680.AxisFamily
open Yulang.I143.C679
open AnnotatedFamily (ar unitTy boolTy retTy bound fn handler typed_mono_call)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.NoFiniteProbes (edge)
open Yulang.I142.C677 (Input Declarative External)
open CommonEffectRequestGeneration (Declaration Computation)
open CommonEffectRecursiveSource (Expr Binding Typing)
open Core.PresenceGeneration (TyTerm Comp)

variable {s : Nat}

def x : Fin 3 := 0
def y : Fin 3 := 1
def z : Fin 3 := 2
def localTy (i : Fin 3) : TyTerm (Empty ⊕ Fin 3) := .var (.inr i)
def declaration (key : Nat) : Declaration Empty :=
  ⟨3,key,[],.pair (localTy x) (.pair (localTy y) (localTy z)),
    ar (ar (localTy x) (localTy y)) (localTy z)⟩

def sig (key : Nat) := CommonEffectDeclarationInterpretation.interpret Empty.elim (declaration key)

def kTy (ls : Fin 3 → Common.Ty) : Common.Ty :=
  AxesUpper.left Common.rowEmpty Common.rowEmpty unitTy (ls x) (ls y) (ls z)

def input (key : Nat) (arg result : TyTerm Empty) (immediate : List Nat) : Input s :=
  ⟨[declaration key],[⟨fn arg result,immediate⟩],.app (.var 0) handler⟩

theorem handler_exact (key : Nat) (env : List (Binding s)) (out : Computation) :
    Typing [sig key] env (handler (s := s)).embed out ↔
      ∀ ls : Fin 3 → Common.Ty, Common.Subtype (kTy ls) out.1 := by
  change Typing [sig key] env
    (.handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1)) out ↔ _
  constructor
  · intro typed ls
    obtain ⟨chosen,found,_,action,_,act,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    have signature : chosen = sig key := (Option.some.inj found).symm
    subst chosen
    obtain ⟨_,body,v,_⟩ := arms ls
    have actual := (PurePairLet.mono_var (i := 1) rfl).mp body
    have least : Comp.le Common.model (pure unitTy) action := (Typing.lit_iff _ _ _ _).mp act
    have arrows : Common.Subtype (kTy ls)
        (Comp.arrow Common.model (pure ((sig key).output ls)) action) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _, Common.rowLe_refl _,least.1,least.2⟩
    exact Common.subtype_trans arrows (Common.subtype_trans actual.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp v).2)
  · intro all
    let op (ls : Fin (sig key).locals → Common.Ty) := pure (kTy ls)
    refine .handler (signature := sig key) (input := pure unitTy) (returned := pure retTy)
      (operated := op) rfl rfl (.lit (comp_refl _))
      (.lam (a := pure .top) (b := pure unitTy) (.lit (comp_refl _)) (comp_refl _)) ?_ ?_ ?_
    · intro ls
      exact .var rfl (.mono (comp_refl _))
    · intro ls
      apply (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
      exact ⟨Common.subtype_trans (ArrowJoin.arrow_mono _ _
        (CommonEffectTypeNormalisation.subtype_top _) (Common.subtype_refl _)) (all ls),all ls⟩
    · intro ls o h
      rcases h with closed | l | r
      · obtain ⟨_,empty,_⟩ := closed.1
      · exact l.elim
      · exact r.elim

theorem family_exact (key : Nat) (arg result : TyTerm Empty) (keys : List Nat) (out : Computation) :
    Declarative (input (s := s) key arg result keys) out ↔
      Common.Subtype (edge .bottom .top) (arg.eval Common.model Empty.elim) ∧
        Common.Subtype (result.eval Common.model Empty.elim) .bottom ∧
        Comp.le Common.model (boolTy,(AnnotatedFamily.seen (s := s) arg result keys).2) out := by
  let anf := (bound arg result).eval Common.model Empty.elim
  let obs := AnnotatedFamily.seen (s := s) arg result keys
  change Typing [sig key] [.mono obs] (.app (.var 0) (handler (s := s)).embed) out ↔ _
  have known : obs = (edge anf boolTy,obs.2) := rfl
  rw [typed_mono_call _ _ _ 0 anf boolTy obs.2 _ (congrArg (fun c => some (Binding.mono c)) known)]
  rw [handler_exact]
  have cond := AxesUpper.axes_conditions x y z Common.rowEmpty Common.rowEmpty Common.rowEmpty Common.rowEmpty
    Common.rowEmpty Common.rowEmpty unitTy unitTy
    (arg.eval Common.model Empty.elim) (result.eval Common.model Empty.elim)
  constructor
  · rintro ⟨ht,le⟩
    exact ⟨(cond.mp ht).1,(cond.mp ht).2.1,le⟩
  · rintro ⟨argOK,resOK,le⟩
    exact ⟨cond.mpr ⟨argOK,resOK,Common.rowLe_refl _,Common.rowLe_refl _,
      Common.subtype_refl _,Common.rowLe_refl _⟩,le⟩

end Yulang.I143.C680.AxisFamily
