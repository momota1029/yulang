import Yulang.GeneralDeclarativeI65I74G21ReadCompleteness550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarationPatterns (Pattern)
open Yulang.G21OriginalKind535

def checkPayloadAtWrittenPosition21 (s : State) (U : G21SlotSupply)
    (key : Nat) (children : List Pattern) (l r : Endpoint Nat) (c : G21Cell) (st : Site) : Bool :=
  match children[st.ordinal]?, atPosition key st.ordinal l, atPosition key st.ordinal r,
      c.payloads[st.ordinal]? with
  | some raw,some x,some y,some wire => U.test s (c.physical.ordinal,st.ordinal) raw st x y wire
  | _,_,_,_ => false

theorem local_payload_test_uses_only_the_written_pattern_and_the_two_actual_child_endpoints
    (s : State) (U : G21SlotSupply) (key : Nat) (children : List Pattern)
    (l r : Endpoint Nat) (c : G21Cell) (st : Site) :
    checkPayloadAtWrittenPosition21 s U key children l r c st = true ↔
    ∃ raw x y wire, children[st.ordinal]? = some raw ∧
      atPosition key st.ordinal l = some x ∧ atPosition key st.ordinal r = some y ∧
      c.payloads[st.ordinal]? = some wire ∧ U.written s (c.physical.ordinal,st.ordinal) raw st x y wire := by
  unfold checkPayloadAtWrittenPosition21
  split
  next raw x y wire a b d e =>
    constructor
    · intro yes
      exact ⟨raw,x,y,wire,a,b,d,e,(U.exact _ _ _ _ _ _ _).mp yes⟩
    · rintro ⟨raw',x',y',wire',aa,bb,dd,ee,got⟩
      cases Option.some.inj (a.symm.trans aa)
      cases Option.some.inj (b.symm.trans bb)
      cases Option.some.inj (d.symm.trans dd)
      cases Option.some.inj (e.symm.trans ee)
      exact (U.exact _ _ _ _ _ _ _).mpr got
  next absent =>
    constructor
    · intro h; cases h
    · rintro ⟨raw,x,y,wire,a,b,d,e,_⟩
      exact False.elim (absent raw x y wire a b d e)

def checkOrderedDeclaredPosition21 (s : State) (U : G21SlotSupply)
    (key : Nat) (children : List Pattern) (l r : Endpoint Nat) (c : G21Cell) (st : Site) : Bool :=
  checkSite s.current.environment s.modes key children.length l r st &&
    checkPayloadAtWrittenPosition21 s U key children l r c st

theorem a_position_certificate_is_exact_for_kind_formal_and_original_lowering
    (s : State) (U : G21SlotSupply) (key : Nat) (children : List Pattern)
    (l r : Endpoint Nat) (c : G21Cell) (st : Site)
    (arityL : actualArity key children.length l = true) (arityR : actualArity key children.length r = true) :
    checkOrderedDeclaredPosition21 s U key children l r c st = true ↔
    ∃ raw x y wire, Nonempty (ModeEvidence s.current.environment s.modes key children.length st) ∧
      children[st.ordinal]? = some raw ∧
      atPosition key st.ordinal l = some x ∧ atPosition key st.ordinal r = some y ∧
      physicalKind x = st.parameter.kind ∧ physicalKind y = st.parameter.kind ∧
      c.payloads[st.ordinal]? = some wire ∧ U.written s (c.physical.ordinal,st.ordinal) raw st x y wire := by
  constructor
  · intro yes
    obtain ⟨site,payload⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨mode,_,_,a,b,al,bl,ak,bk⟩ := site_check_exact.mp site
    obtain ⟨pat,x,y,w,written,lread,rread,inTape,ok⟩ :=
      (local_payload_test_uses_only_the_written_pattern_and_the_two_actual_child_endpoints s U key children l r c st).mp payload
    have eqx := Option.some.inj (al.symm.trans lread)
    have eqy := Option.some.inj (bl.symm.trans rread)
    cases eqx
    cases eqy
    exact ⟨pat,a,b,w,mode,written,al,bl,ak,bk,inTape,ok⟩
  · rintro ⟨pat,a,b,w,mode,written,al,bl,ak,bk,inTape,ok⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨site_check_exact.mpr ⟨mode,arityL,arityR,a,b,al,bl,ak,bk⟩,
        (local_payload_test_uses_only_the_written_pattern_and_the_two_actual_child_endpoints s U key children l r c st).mpr
          ⟨pat,a,b,w,written,al,bl,inTape,ok⟩⟩

end Yulang.I107FixedGoals550
