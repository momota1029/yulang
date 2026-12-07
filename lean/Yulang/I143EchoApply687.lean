import Yulang.I143DeferredReceipt687

/-! Original authored echo: the arm applies the declared continuation
to its own payload, using true's existing Bool literal constructor. -/
namespace Yulang.I143.C687.EchoApply
open Yulang.I142.C677 (Input Declarative infer)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing Binding BindingTyping)
open Core.PresenceGeneration (Comp)
open C680.FreeAxisFamily (row residual_empty)
open C679.LetEta (comp_refl pure)
open Common (Ty Subtype rowLe rowEmpty)

def key : Nat := 31
def declaration : Declaration Empty :=
  ⟨1,key,[],.var (.inr 0),.var (.inr 0)⟩

def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim declaration
def bool : Ty := .base .bool
def effect : Common.Row := row key
def minimum : Computation := (bool,effect)

def input : Input 1 :=
  ⟨[declaration],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.var 0))⟩

def missingFunction : Input 1 :=
  ⟨[declaration],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) (.app (.lit .unit) (.var 0))⟩
def wrongArgument : Input 1 :=
  ⟨[declaration],[],.handler .all 0 (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.lit .bool))⟩

theorem close_admissible : input.Admissible :=
  ⟨rfl,by simp [input,declaration]⟩

theorem requested_bound (out : Computation)
    (h : Typing [sig] ([] : List (Binding 1)) (.request 0 (.lit .bool)) out) :
    Comp.le Common.model minimum out := by
  obtain ⟨s,found,locals,er,typed,sub,incl⟩ := (Typing.request_iff _ _ _ _ _).mp h
  obtain rfl := (Option.some.inj found).symm
  have low : Common.Subtype bool (locals ⟨0,by decide⟩) := by
    cases typed with
    | lit found => exact found.1
  exact ⟨Common.subtype_trans low sub,fun p seen => incl p (Or.inr (Or.inl seen))⟩

theorem requested : Typing [sig] ([] : List (Binding 1)) (.request 0 (.lit .bool)) minimum := by
  refine .request (signature := sig) (locals := fun _ => bool) (payloadRow := rowEmpty)
    rfl (.lit (comp_refl _)) (Common.subtype_refl _) ?_
  intro p h
  exact h.elim False.elim (fun h => h.elim id False.elim)

def cont (arg : Ty) (action : Computation) : Computation :=
  pure (Comp.arrow Common.model (pure arg) action)

def arm (arg : Ty) (action : Computation) : List (Binding 1) :=
  [.mono (pure arg),.mono (cont arg action)]

theorem arm_bound (arg : Ty) (action out : Computation)
    (h : Typing [sig] (arm arg action) (.app (.var 1) (.var 0)) out) : Comp.le Common.model action out := by
  cases h with
  | app f x r =>
    have hF := (C679.PurePairLet.mono_var (i := 1) rfl).mp f
    have pieces := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp hF.1
    exact ⟨Common.subtype_trans pieces.2.2.1 r.1,fun p h => r.2 p (Or.inr (pieces.2.2.2 p h))⟩

theorem arm_typed (arg : Ty) (action : Computation) :
    Typing [sig] (arm arg action) (.app (.var 1) (.var 0)) action := by
  refine .app (a := pure arg) (b := action) (ef := rowEmpty)
    (.var rfl (.mono (comp_refl _))) (.var rfl (.mono (comp_refl _))) ?_
  exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem declarative_exact (out : Computation) : Declarative input out ↔ Comp.le Common.model minimum out := by
  constructor
  · intro h
    change Typing [sig] ([] : List (Binding 1)) (.handler .all 0 (.request 0 (.lit .bool))
      (.var 0) (.app (.var 1) (.var 0))) out at h
    obtain ⟨s,found,_,action,returned,aTyped,_,arms⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    obtain rfl := (Option.some.inj found).symm
    obtain ⟨op,typed,lo,rows⟩ := arms (fun _ => bool)
    have base := requested_bound action aTyped
    have sub := arm_bound bool action op typed
    exact ⟨Common.subtype_trans base.1 (Common.subtype_trans sub.1
      ((CommonEffectUniversalArms.union_le_iff _ _ _).mp lo).2),
      fun p h => rows p (Or.inr (Or.inr (sub.2 p (base.2 p h))))⟩
  · intro h
    change Typing [sig] ([] : List (Binding 1)) (.handler .all 0 (.request 0 (.lit .bool))
      (.var 0) (.app (.var 1) (.var 0))) out
    refine .handler (signature := sig) (input := minimum) (returned := pure bool)
      (operated := fun _ => minimum) rfl rfl requested
      (.var rfl (.mono (comp_refl _))) ?_ ?_ ?_
    · intro ls
      exact arm_typed (ls ⟨0,by decide⟩) minimum
    · intro _
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨h.1,h.1⟩
    · intro _ p inc
      rcases inc with residual | normal | actual
      · exact False.elim (residual_empty key p residual)
      · exact False.elim normal
      · exact h.2 p actual

theorem minimum_typed : Declarative input minimum :=
  (declarative_exact minimum).mpr (comp_refl _)

theorem receipt (cert : DeferredReceipt.checked input = true) (c : Computation) :
    Declarative input c ↔
      ∃ a ∈ (Yulang.I143.C678.resume input).alternatives,
        ∃ (rr : a.RParameters) (vv : a.VParameters), Common.CompEquivalent (a.instantiate rr vv) c := by
  refine ⟨DeferredReceipt.checked_readback input cert c,?_⟩
  rintro ⟨a,seen,rr,vv,no⟩
  have run := Yulang.I143.C678.resume_sound input close_admissible a seen rr vv
  have ge := (declarative_exact _).mp run
  exact (declarative_exact c).mpr
    ⟨Common.subtype_trans ge.1 no.1.1,Common.rowLe_trans ge.2 no.2.1⟩

end Yulang.I143.C687.EchoApply
