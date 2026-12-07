import Yulang.I143ResolvedCoreResume678
import Yulang.I143PairVariance678

namespace Yulang.I143.C678.MixedShape

open Yulang.I142.C677 (Input Declarative)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing BindingTyping SemanticSignature)

private def echo : Declaration Empty :=
  ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩

/-- The same mixed-pair counterexample as the frozen C678 audit. -/
def input : Input 1 := ⟨[echo], [], .handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.pair (.var 0) (.var 1))⟩

private def signature := CommonEffectDeclarationInterpretation.interpret Empty.elim echo
private def echoRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def b : Common.Ty := .base .bool
private def requested : Computation := (b, echoRow)

def least : Computation :=
  (.union b (Common.pair .top (Common.arrow .bottom Common.rowEmpty b echoRow)), Common.rowEmpty)

private theorem refl (c : Computation) : Comp.le Common.model c c :=
  ⟨Common.subtype_refl _, Common.rowLe_refl _⟩

private theorem action_bound (action : Computation)
    (h : Typing [signature] ([] : List (CommonEffectRecursiveSource.Binding 1))
        (.request 0 (.lit .bool)) action) :
    Comp.le Common.model requested action := by
  obtain ⟨s, found, locals, row, hLit, hSub, hRow⟩ :=
    (Typing.request_iff _ _ _ _ _).mp h
  have hs : s = signature := Option.some.inj found |>.symm
  subst s
  have hBool : Common.Subtype b (signature.input locals) := by
    cases hLit with
    | lit h => exact h.1
  change Common.Subtype b (locals ⟨0, by decide⟩) at hBool
  change Common.Subtype (locals ⟨0, by decide⟩) action.1 at hSub
  exact ⟨Common.subtype_trans hBool hSub, fun o ho => hRow o (.inr (.inl ho))⟩

private theorem typed_mono_var
    {Γ : List (CommonEffectRecursiveSource.Binding 1)} {n : Nat} {c d : Computation}
    (hn : Γ[n]? = some (.mono c)) (h : Typing [signature] Γ (.var n) d) :
    Comp.le Common.model c d := by
  cases h with
  | var found bind =>
    rw [hn] at found
    have same := Option.some.inj found
    subst same
    cases bind with
    | mono sub => exact sub

/-- Exact shape: no immediate echo effect remains when the continuation
is returned, but its latent source effect remains in the continuation arrow. -/
theorem declarative_iff_least (out : Computation) :
    Declarative input out ↔ Comp.le Common.model least out := by
  change Typing [signature] [] (.handler .all 0 (.request 0 (.lit .bool)) (.var 0)
    (.pair (.var 0) (.var 1))) out ↔ _
  constructor
  · intro h
    obtain ⟨s, found, _, action, ret, haction, hret, harms⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    have hs : s = signature := Option.some.inj found |>.symm
    subst s
    have hreq := action_bound _ haction
    have hretTy : Common.Subtype action.1 ret.1 := (typed_mono_var (c := Comp.pure Common.model action.1) rfl hret).1
    refine ⟨(CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨?_, ?_⟩,
      Common.rowEmpty_le _⟩
    · obtain ⟨_,_,hb,_⟩ := harms (fun _ => b)
      exact Common.subtype_trans hreq.1
        (Common.subtype_trans hretTy ((CommonEffectUniversalArms.union_le_iff _ _ _).mp hb).1)
    · apply (PairVariance.payload_continuation_upper_iff Common.rowEmpty echoRow b out.1).mp
      intro a
      obtain ⟨operated, ht, hb, _⟩ := harms (fun _ => a)
      have armUpper := ((CommonEffectUniversalArms.union_le_iff _ _ _).mp hb).2
      cases ht with
      | pair hx hy hp =>
        have hleft : Common.Subtype a _ := (typed_mono_var (c := Comp.pure Common.model a) rfl hx).1
        have hmid := (typed_mono_var
          (c := Comp.pure Common.model (Comp.arrow Common.model (Comp.pure Common.model a) action))
          rfl hy).1
        have harrow : Common.Subtype (Common.arrow a Common.rowEmpty b echoRow)
            (Comp.arrow Common.model (Comp.pure Common.model a) action) :=
          (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
            ⟨Common.subtype_refl _, Common.rowLe_refl _, hreq.1, hreq.2⟩
        have hright := Common.subtype_trans harrow hmid
        have hab := (Common.common_pair_iff _ _ _ _).mpr ⟨hleft,hright⟩
        exact Common.subtype_trans hab (Common.subtype_trans hp.1 armUpper)
  · intro h
    let k (locals : Fin signature.locals → Common.Ty) :=
      Comp.arrow Common.model (Comp.pure Common.model (signature.output locals)) requested
    let op (locals : Fin signature.locals → Common.Ty) :=
      Comp.pure Common.model (Common.pair (signature.input locals) (k locals))
    refine .handler (signature := signature) (input := requested)
      (returned := Comp.pure Common.model b) (operated := op) rfl rfl ?_ ?_ ?_ ?_ ?_
    · refine .request (signature := signature) (locals := fun _ => b)
        (payloadRow := Common.rowEmpty) rfl (.lit (refl _)) (Common.subtype_refl _) ?_
      intro o ho
      exact ho.elim False.elim (fun ho' => ho'.elim id False.elim)
    · exact .var rfl (.mono (refl _))
    · intro locals
      refine .pair (a := Comp.pure Common.model (signature.input locals))
        (b := Comp.pure Common.model (k locals)) (.var rfl (.mono (refl _)))
        (.var rfl (.mono (refl _))) ?_
      exact ⟨Common.subtype_refl _, fun _ ho => ho.elim False.elim False.elim⟩
    · intro locals
      have ⟨left,right⟩ := (CommonEffectUniversalArms.union_le_iff _ _ _).mp h.1
      exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr ⟨left,
        (PairVariance.payload_continuation_upper_iff _ _ _ _).mpr right (signature.input locals)⟩
    · intro locals o ho
      rcases ho with residual | empty | empty
      · obtain ⟨source, member, same⟩ := residual.1
        have raw : source = Directed.raw 31 := by
          simpa [CommonSignedRows.commonAlgebra, CommonSignedRows.embedRow] using member
        subst source
        rw [← same] at residual
        exact False.elim (residual.2 ((CommonSignedRows.encode_capturable_iff _ _).mpr
          ⟨List.mem_cons_self, fun _ => rfl⟩))
      · exact empty.elim
      · exact empty.elim

/-- This canonical computation is an actual source typing, not an
alternative manufactured outside the inference entry. -/
theorem least_declared : Declarative input least :=
  (declarative_iff_least _).mpr (refl _)

/-- For this one source, the real pending output has the same model set as
the upward closure of the canonical computation. The premise only identifies
the residual being observed; it is not an infer-completeness assumption. -/
theorem pending_models_iff
    (f : CommonEffectFormula.Formula 1 (Option Empty))
    (pending : resume input = .deferred f) (out : Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔
      Comp.le Common.model least out :=
  (resumedDeferred_exact input f pending out).trans (declarative_iff_least out)

end Yulang.I143.C678.MixedShape
