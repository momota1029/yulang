import Yulang.I143AxisResume680
import Yulang.I143AxisDichotomy680

/-! An actual unannotated handler separates the two cases. When the
inner axes differ, returning the continuation has a sharp finite
envelope. Identifying those axes leaves a genuinely unbounded
observation obligation, even with a distinct third axis. -/
namespace Yulang.I143.C680.FreeAxisFamily

open Yulang.I143.C679
open LetEta (pure comp_refl)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Input Declarative)
open Core.PresenceGeneration (Comp TyTerm)
open NoFiniteProbes (edge)
open OrderedArrowMeet (atAxes envelope)

def ar {α : Type} (a b : TyTerm α) : TyTerm α := .arrow a .empty b .empty
def localTy (j : Fin 2) : TyTerm (Empty ⊕ Fin 2) := .var (.inr j)
def declare (key : Nat) (j k : Fin 2) : Declaration Empty :=
  ⟨2,key,[],localTy 0,ar (ar (localTy 0) (localTy j)) (localTy k)⟩
def sig (key : Nat) (j k : Fin 2) := CommonEffectDeclarationInterpretation.interpret Empty.elim (declare key j k)
def input (key : Nat) (j k : Fin 2) : Input 1 :=
  ⟨[declare key j k],[],.handler .all 0
    (.letE (.request 0 (.lit .bool)) (.lit .unit)) (.lam (.lit .unit)) (.var 1)⟩
def row (key : Nat) : Common.Row := (CommonSignedRows.commonAlgebra 1).head key
def unitTy : Common.Ty := .base .unit
def boolTy : Common.Ty := .base .bool
def action (key : Nat) : Computation := (unitTy,row key)
def retTy (key : Nat) : Common.Ty := Common.arrow .top Common.rowEmpty unitTy (row key)

theorem action_least (key : Nat) (j k : Fin 2) (out : Computation)
    (typed : Typing [sig key j k] ([] : List (Binding 1))
      (.letE (.request 0 (.lit .bool)) (.lit .unit)) out) :
    Comp.le Common.model (action key) out := by
  cases typed with
  | letValue yes _ _ => cases yes
  | letComputed request body holds =>
    cases body with
    | lit lit =>
      refine ⟨Common.subtype_trans lit.1 holds.1,?_⟩
      intro o member
      cases request with
      | request found payload under extra =>
        obtain rfl := (Option.some.inj found).symm
        exact holds.2 o (Or.inl (extra o (Or.inr (Or.inl member))))

theorem action_typed (key : Nat) (j k : Fin 2) :
    Typing [sig key j k] ([] : List (Binding 1))
      (.letE (.request 0 (.lit .bool)) (.lit .unit)) (action key) := by
  let sig := sig key j k
  let ls : Fin sig.locals → Common.Ty := fun _ => boolTy
  refine .letComputed (a := (sig.output ls,row key)) (b := pure unitTy)
    ?_ (.lit (comp_refl _)) ?_
  · refine .request (signature := sig) (locals := ls) (payloadRow := Common.rowEmpty)
      rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
    intro o member
    exact member.elim False.elim (fun h => h.elim id False.elim)
  · exact ⟨Common.subtype_refl _,fun _ h => h.elim id False.elim⟩

theorem residual_empty (key : Nat) (o : Common.Occurrence)
    (closed : CommonSignedRows.commonResidual [key] (row key) o) : False := by
  obtain ⟨src,member,equality⟩ := closed.1
  have raw : src = Directed.raw key := by simpa [row,CommonSignedRows.commonAlgebra,CommonSignedRows.embedRow] using member
  subst src
  rw [← equality] at closed
  exact closed.2 ((CommonSignedRows.encode_capturable_iff _ _).mpr
    ⟨List.mem_cons_self,fun _ => rfl⟩)

theorem family_exact (key : Nat) (j k : Fin 2) (out : Computation) :
    Declarative (input key j k) out ↔
      ∀ ls : Fin 2 → Common.Ty,
        Common.Subtype (atAxes 0 j k Common.rowEmpty (row key) unitTy ls) out.1 := by
  change Typing [sig key j k] ([] : List (Binding 1))
    (.handler .all 0 (.letE (.request 0 (.lit .bool)) (.lit .unit))
      (.lam (.lit .unit)) (.var 1)) out ↔ _
  constructor
  · intro h ls
    obtain ⟨s,found,_,act,ret,actTyped,_,arms⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj found).symm
    have least := action_least key j k act actTyped
    obtain ⟨_,typed,upper,_⟩ := arms ls
    have lower := (PurePairLet.mono_var (i := 1) rfl).mp typed
    have a : Common.Subtype (atAxes 0 j k Common.rowEmpty (row key) unitTy ls)
        (Comp.arrow Common.model (pure ((sig key j k).output ls)) act) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,least.1,least.2⟩
    exact Common.subtype_trans a (Common.subtype_trans lower.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2)
  · intro every
    let op (ls : Fin (sig key j k).locals → Common.Ty) :=
      pure (atAxes 0 j k Common.rowEmpty (row key) unitTy ls)
    refine .handler (signature := sig key j k) (operated := op) rfl rfl (action_typed key j k)
      (.lam (a := pure .top) (b := (unitTy,row key))
        (.lit ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩) (comp_refl (pure (retTy key)))) ?_ ?_ ?_
    · intro ls
      exact .var rfl (.mono (comp_refl _))
    · intro ls
      have ret : Common.Subtype (retTy key) (op ls).1 :=
        ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.subtype_top _) (Common.subtype_refl _)
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
        ⟨Common.subtype_trans ret (every ls),every ls⟩
    · intro ls o h
      rcases h with closed | returned | operated
      · exact False.elim (residual_empty key o closed)
      · exact returned.elim
      · exact operated.elim

theorem distinct_least (key : Nat) (j k : Fin 2) (d : (0 : Fin 2) ≠ j) (out : Computation) :
    Declarative (input key j k) out ↔
      Comp.le Common.model (pure (envelope Common.rowEmpty (row key) unitTy)) out :=
  (family_exact key j k out).trans
    ((OrderedArrowMeet.universal 0 j k d _ _ _ _).trans
      ⟨fun h => ⟨h,Common.rowEmpty_le _⟩, fun h => h.1⟩)

theorem shared_no_finite_checker (key : Nat) (k : Fin 2) (first : Fin 2 → Common.Ty)
    (more : List (Fin 2 → Common.Ty)) :
    ∃ out : Computation,
      (∀ ls ∈ first :: more, Common.Subtype (atAxes 0 0 k Common.rowEmpty (row key) unitTy ls) out.1) ∧
      ¬ Declarative (input key 0 k) out := by
  obtain ⟨bound,positive,valuation,negative⟩ :=
    AxisDichotomy.repeating_no_finite_tests 0 k Common.rowEmpty (row key) unitTy first more
  exact ⟨(bound,Common.rowEmpty),positive,fun typed =>
    negative ((family_exact key 0 k _).mp typed valuation)⟩

end Yulang.I143.C680.FreeAxisFamily
