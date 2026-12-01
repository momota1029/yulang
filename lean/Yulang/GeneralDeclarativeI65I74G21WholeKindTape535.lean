import Yulang.GeneralDeclarativeI65I74G21AuthoredKindInput535

namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Request visible)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)

theorem exact_original_kind_tape_readback {s q w tape}
    (ok : checkOriginalKindTape s q w tape = true) :
    ∃ (a : OriginalKindInput s q w) (key : Nat) (children : List Pattern),
      readOriginalKindInput s q w = some a ∧ a.written = .app key children ∧
      checkTape s.current.environment s.modes key children.length a.left.endpoint a.right.endpoint tape = true := by
  unfold checkOriginalKindTape at ok
  cases origin : readOriginalKindInput s q w with
  | none => simp [origin] at ok
  | some a =>
    cases written : a.written with
    | app key children => exact ⟨a,key,children,rfl,written,by simpa only [origin,written] using ok⟩
    | _ => simp [origin,written] at ok

structure InputKindCell where
  ordinal : Nat
  lower : Nat
  upper : Nat
  kinds : List Site

def InputKindCell.wire (candidate : Nat) (c : InputKindCell) : OriginalKindWire :=
  ⟨candidate,c.ordinal,c.lower,c.upper⟩

/-- Verify a supplied candidate's ordered physical source tape. This
does not elect that candidate or interpret a missing tape as a miss. -/
def checkCandidateKindTape (s : State) (q : Request) (candidate : Nat)
    (rows : List InputKindCell) : Bool :=
  match (visible s q)[candidate]? with
  | some d =>
    decide (d.head.length = q.demand.arguments.length) &&
    decide (rows.map InputKindCell.ordinal = List.range q.demand.arguments.length) &&
    rows.all (fun c => checkOriginalKindTape s q (c.wire candidate) c.kinds)
  | none => false

theorem candidate_tape_retains_all_actual_argument_ordinals {s q candidate rows} :
    checkCandidateKindTape s q candidate rows = true ↔
    ∃ d : Declaration, (visible s q)[candidate]? = some d ∧
    d.head.length = q.demand.arguments.length ∧
    rows.map InputKindCell.ordinal = List.range q.demand.arguments.length ∧
    ∀ c ∈ rows, checkOriginalKindTape s q (c.wire candidate) c.kinds = true := by
  cases found : (visible s q)[candidate]? <;>
    simp [checkCandidateKindTape,found,List.all_eq_true,and_assoc]

theorem candidate_tape_uses_same_visible_declaration_at_each_actual_input
    {s q candidate rows} (verified : checkCandidateKindTape s q candidate rows = true) :
    ∃ d : Declaration, (visible s q)[candidate]? = some d ∧ rows.length = d.head.length ∧
    ∀ c ∈ rows, ∃ a : OriginalKindInput s q (c.wire candidate),
      a.decl = d ∧ d.head[c.ordinal]? = some a.written := by
  obtain ⟨d,h,length,order,each⟩ := candidate_tape_retains_all_actual_argument_ordinals.mp verified
  refine ⟨d,h,?_,?_⟩
  · have hlen := congrArg List.length order
    simpa [length] using hlen
  · intro c member
    obtain ⟨a,_,_,_,_,_⟩ := exact_original_kind_tape_readback (each c member)
    have ha : (visible s q)[candidate]? = some a.decl := a.candidateAt
    have ds := Option.some.inj (ha.symm.trans h)
    exact ⟨a,ds,by simpa only [ds, InputKindCell.wire] using a.headAt⟩

end Yulang.G21OriginalKind535
