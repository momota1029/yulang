import Yulang.I143OneWeakening687

/-! One instantiated family key. The shared codomain is the same
semantic type at the get, the continuation, and the outer result.
This does not turn the numeric key into a quantified family center. -/
namespace Yulang.I143.C687.FixedSend
open Common (Ty Row rowLe rowEmpty)
open CommonEffectRequestGeneration (Computation Declaration localEnv localEnv_comp_inl)
open CommonEffectRecursiveSource (Expr Binding Typing SemanticSignature)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open Core.PresenceGeneration (Comp TyTerm)
open C680.FreeAxisFamily (row residual_empty)
open Yulang.I142.C677 (Input Declarative)

def unit : Ty := .base .unit

def sig (key : Nat) (A : Ty) : SemanticSignature where
  locals := 0
  input _ := unit
  output _ := A
  key := key
  extra := []

def requested (key : Nat) (A : Ty) : Computation := (A,row key)
def domain (A : Ty) : Computation := pure A
def minimum (key : Nat) (A : Ty) : Computation :=
  pure (Comp.arrow Common.model (domain A) (requested key A))

def action : Expr 1 := .request 0 (.lit .unit)
def arm : Expr 1 := .app (.var 1) (.var 2)
def body : Expr 1 := .handler .all 0 action (.var 0) arm
def lambda : Expr 1 := .lam body

theorem action_lower {Γ : List (Binding 1)} (key : Nat) (A : Ty) (out : Computation) (h : Typing [sig key A] Γ action out) :
    Comp.le Common.model (requested key A) out := by
  obtain ⟨s,found,locals,row,ok,v,e⟩ := (Typing.request_iff _ _ _ _ _).mp h
  obtain rfl := (Option.some.inj found).symm
  exact ⟨v,fun p present => e p (Or.inr (Or.inl present))⟩

theorem action_typed (key : Nat) (A : Ty) : Typing [sig key A] [] action (requested key A) := by
  refine .request (signature := sig key A) (locals := fun _ => .top) (payloadRow := rowEmpty)
    rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  intro p h
  exact h.elim False.elim (fun y => y.elim id False.elim)

def armEnv (A : Ty) (X action : Computation) : List (Binding 1) :=
  [.mono (pure unit),.mono (pure (Comp.arrow Common.model (domain A) action)),.mono X]

theorem arm_checks (key : Nat) (A : Ty) (X value out : Computation)
    (h : Typing [sig key A] (armEnv A X value) arm out) :
    Comp.le Common.model X (domain A) ∧ Comp.le Common.model value out := by
  cases h with
  | app f x r =>
    have hF := (mono_var (i := 1) rfl).mp f
    have hX := (mono_var (i := 2) rfl).mp x
    have directions := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hF.1
    exact ⟨⟨Common.subtype_trans hX.1 directions.1,Common.rowLe_trans hX.2 directions.2.1⟩,
      ⟨Common.subtype_trans directions.2.2.1 r.1,
        fun p input => r.2 p (Or.inr (directions.2.2.2 p input))⟩⟩

theorem exact_body (key : Nat) (A : Ty) (X out : Computation) :
    Typing [sig key A] [.mono X] body out ↔
      Comp.le Common.model X (domain A) ∧ Comp.le Common.model (requested key A) out := by
  constructor
  · intro h
    change Typing [sig key A] [.mono X] (.handler .all 0 action (.var 0) arm) out at h
    obtain ⟨s,hit,_,input,res,actionProof,retProof,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj hit).symm
    have lower := action_lower key A input actionProof
    obtain ⟨result,applied,upper,rows⟩ := arms (fun _ => .top)
    have constraints := arm_checks key A X input result applied
    have right := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp upper).2
    exact ⟨constraints.1,⟨Common.subtype_trans lower.1 (Common.subtype_trans constraints.2.1 right),
      fun p seen => rows p (Or.inr (Or.inr (constraints.2.2 p (lower.2 p seen))))⟩⟩
  · rintro ⟨canCall,above⟩
    change Typing [sig key A] [.mono X] (.handler .all 0 action (.var 0) arm) out
    refine .handler (signature := sig key A) (input := requested key A) (returned := pure A)
      (operated := fun _ => requested key A) rfl rfl ?_ (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · -- The outer monomorphic binding is unused by a closed request.
      exact .request (signature := sig key A) (locals := fun _ => .top) (payloadRow := rowEmpty)
        rfl (.lit (comp_refl _)) (Common.subtype_refl _)
        (fun _ h => h.elim False.elim (fun y => y.elim id False.elim))
    · intro ls
      refine .app (a := domain A) (b := requested key A) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl _))) (.var rfl (.mono canCall)) ?_
      exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨above.1,above.1⟩
    · intro _ p h
      rcases h with res | ret | op
      · exact False.elim (residual_empty key p res)
      · exact False.elim ret
      · exact above.2 p op

theorem semantic_minimum (key : Nat) (A : Ty) (out : Computation) :
    Typing [sig key A] [] lambda out ↔ Comp.le Common.model (minimum key A) out := by
  constructor
  · intro h
    cases h with
    | lam typed ends =>
      rename_i input result
      have bounds := (exact_body key A input result).mp typed
      have v := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨bounds.1.1,bounds.1.2,bounds.2.1,bounds.2.2⟩
      exact ⟨Common.subtype_trans v ends.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam (a := domain A) (b := requested key A)
      ((exact_body key A _ _).mpr ⟨comp_refl _,comp_refl _⟩) h

def operation (key : Nat) (A : TyTerm Empty) : Declaration Empty :=
  ⟨0,key,[],.base .unit,A.rename Sum.inl⟩

def input (key : Nat) (A : TyTerm Empty) : Input 1 :=
  ⟨[operation key A],[],.lam (.handler .all 0 (.request 0 (.lit .unit))
    (.var 0) (.app (.var 1) (.var 2)))⟩

theorem interpret (key : Nat) (A : TyTerm Empty) :
    CommonEffectDeclarationInterpretation.interpret Empty.elim (operation key A) =
      sig key (A.eval Common.model Empty.elim) := by
  unfold CommonEffectDeclarationInterpretation.interpret operation sig unit
  simp only [TyTerm.eval_rename]
  rfl

theorem authored (key : Nat) (A : TyTerm Empty) (out : Computation) :
    Declarative (input key A) out ↔ Comp.le Common.model (minimum key (A.eval Common.model Empty.elim)) out := by
  change Typing [CommonEffectDeclarationInterpretation.interpret Empty.elim (operation key A)] [] lambda out ↔ _
  rw [interpret]
  exact semantic_minimum _ _ _

theorem numeric_key_erases_parameter (key : Nat) (A B : Ty) :
    (requested key A).2 = (requested key B).2 := rfl

theorem collision_not_admissible (key : Nat) (A B : TyTerm Empty) :
    ¬ (⟨[operation key A,operation key B],[],.lit .unit⟩ : Input 1).Admissible := by
  intro h
  exact (List.nodup_cons.mp h.2).1 List.mem_cons_self

end Yulang.I143.C687.FixedSend
