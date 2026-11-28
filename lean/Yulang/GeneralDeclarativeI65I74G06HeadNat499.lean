import Yulang.GeneralDeclarativeI65I74G06OrdinaryHead499
import Yulang.GeneralDeclarativeI65I74G06RecursiveNatClause499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeAssembly320 (Head)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)

private theorem bindSome499 {α β : Type} (a : α) (run : α → Option β) :
    (some a >>= run) = run a := rfl

def encodeG06Equation499 : G06EquationWire499 → List Nat
  | .particular row => [0,row]
  | .structural body => 1 :: encodeG06Read499 body

def parseG06Equation499 : Nat → List Nat → Option (G06EquationWire499 × List Nat)
  | 0,_ => none
  | _+1,0::row::rest => some (.particular row,rest)
  | f+1,1::rest => do
      let (body,suffix) ← parseG06Read499 f rest
      pure (.structural body,suffix)
  | _,_ => none

theorem g06_equation_head_token_round_trip499 (w : G06EquationWire499)
    (suffix : List Nat) (fuel : Nat) (enough : (encodeG06Equation499 w).length ≤ fuel) :
    parseG06Equation499 fuel (encodeG06Equation499 w ++ suffix) = some (w,suffix) := by
  cases w with
  | particular n =>
    cases fuel with
    | zero => simp [encodeG06Equation499] at enough
    | succ _ => rfl
  | structural b =>
    cases fuel with
    | zero => simp [encodeG06Equation499] at enough
    | succ f =>
      have smaller : (encodeG06Read499 b).length ≤ f := by
        simp only [encodeG06Equation499,List.length_cons] at enough
        omega
      simp only [encodeG06Equation499,List.cons_append,parseG06Equation499]
      rw [g06_recursive_read_prefix_parser_round_trip499 b suffix f smaller]
      rfl

def encodeG06Center499 : G06CenterWire499 → List Nat
  | .direct actual => 0 :: encodeG06Equation499 actual
  | .endpoints low high => 1 :: (encodeG06Equation499 low ++ encodeG06Equation499 high)

def parseG06Center499 : Nat → List Nat → Option (G06CenterWire499 × List Nat)
  | 0,_ => none
  | f+1,0::more => do
    let (w,rest) ← parseG06Equation499 f more
    pure (.direct w,rest)
  | f+1,1::more => do
    let (l,rest) ← parseG06Equation499 f more
    let (r,after) ← parseG06Equation499 f rest
    pure (.endpoints l r,after)
  | _,_ => none

theorem g06_center_head_token_round_trip499 (w : G06CenterWire499)
    (suffix : List Nat) (fuel : Nat) (enough : (encodeG06Center499 w).length ≤ fuel) :
    parseG06Center499 fuel (encodeG06Center499 w ++ suffix) = some (w,suffix) := by
  cases w with
  | direct d =>
    cases fuel with
    | zero => simp [encodeG06Center499] at enough
    | succ f =>
      simp only [encodeG06Center499,List.length_cons] at enough
      simp only [encodeG06Center499,List.cons_append,parseG06Center499]
      rw [g06_equation_head_token_round_trip499 d suffix f (by omega)]
      rfl
  | endpoints l r =>
    cases fuel with
    | zero => simp [encodeG06Center499] at enough
    | succ f =>
      simp only [encodeG06Center499,List.length_cons,List.length_append] at enough
      simp only [encodeG06Center499,List.cons_append,List.append_assoc,parseG06Center499]
      rw [g06_equation_head_token_round_trip499 l _ f (by omega)]
      simp only [bindSome499]
      rw [g06_equation_head_token_round_trip499 r suffix f (by omega)]
      rfl

def encodeG06HeadList499 : List G06CenterWire499 → List Nat
  | [] => [0]
  | h::t => 1 :: (encodeG06Center499 h ++ encodeG06HeadList499 t)

def parseG06HeadList499 : Nat → List Nat → Option (List G06CenterWire499 × List Nat)
  | 0,_ => none
  | _+1,0::more => some ([],more)
  | f+1,1::more => do
      let (head,rest) ← parseG06Center499 f more
      let (tail,after) ← parseG06HeadList499 f rest
      pure (head::tail,after)
  | _,_ => none

theorem g06_head_list_token_round_trip499 (w : List G06CenterWire499)
    (suffix : List Nat) (fuel : Nat) (enough : (encodeG06HeadList499 w).length ≤ fuel) :
    parseG06HeadList499 fuel (encodeG06HeadList499 w ++ suffix) = some (w,suffix) := by
  induction w generalizing fuel suffix with
  | nil =>
    cases fuel with
    | zero => simp [encodeG06HeadList499] at enough
    | succ _ => rfl
  | cons h t ih =>
    cases fuel with
    | zero => simp [encodeG06HeadList499] at enough
    | succ f =>
      simp only [encodeG06HeadList499,List.length_cons,List.length_append] at enough
      simp only [encodeG06HeadList499,List.cons_append,List.append_assoc,parseG06HeadList499]
      rw [g06_center_head_token_round_trip499 h _ f (by omega)]
      simp only [bindSome499]
      rw [ih suffix f (by omega)]
      rfl

def checkG06OriginalHeadNat499 {p : FullProblem} (a : G06OriginalSite498 p) (data : List Nat) : Bool :=
  match parseG06HeadList499 data.length data with
  | some (heads,[]) => checkG06OriginalOrdinaryHeadList499 a heads
  | _ => false

def G06OriginalOrdinaryHeadSpan499 {p : FullProblem} (a : G06OriginalSite498 p) : Prop :=
  let cur := p.old.state.core.current
  All₂ (Head cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.input)
    p.old.root.demand.arguments a.frame.decl.head

theorem original_g06_ordinary_head_has_exact_nat_span499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ data, checkG06OriginalHeadNat499 a data = true) ↔ G06OriginalOrdinaryHeadSpan499 a := by
  let cur := p.old.state.core.current
  have typed := g06_arbitrary_ordinary_head_list_iff_finite_ordered_wire499 cur.ordinary
    (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot)
    a.frame.input p.old.root.demand.arguments a.frame.decl.head
  constructor
  · rintro ⟨data,yes⟩
    cases read : parseG06HeadList499 data.length data with
    | none => simp [checkG06OriginalHeadNat499,read] at yes
    | some res =>
      obtain ⟨w,rest⟩ := res
      cases rest with
      | nil => exact typed.mp ⟨w,by simpa [checkG06OriginalHeadNat499,read,checkG06OriginalOrdinaryHeadList499,cur] using yes⟩
      | cons _ _ => simp [checkG06OriginalHeadNat499,read] at yes
  · intro actual
    obtain ⟨w,yes⟩ := typed.mpr actual
    have r := g06_head_list_token_round_trip499 w [] (encodeG06HeadList499 w).length (Nat.le_refl _)
    simp only [List.append_nil] at r
    exact ⟨encodeG06HeadList499 w,by simpa [checkG06OriginalHeadNat499,r,checkG06OriginalOrdinaryHeadList499,cur] using yes⟩

def checkG06OrdinaryCorrelationNat499 {p : FullProblem} : G06ReadCorrelation498 p :=
  checkG06SourcePacket499 checkG06OriginalHeadNat499 checkG06OriginalWhereNat499

theorem g06_nat_correlation_replays_the_real_where_clause_and_all_ordinary_heads499
    {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ data, checkG06OrdinaryCorrelationNat499 a data = true) ↔
      (a.frame.names.input a.binder = a.frame.input a.binder) ∧
      G06OriginalOrdinaryHeadSpan499 a ∧ G06OriginalWhereSpan499 a := by
  constructor
  · rintro ⟨data,yes⟩
    cases read : splitG06SourcePacket499 data with
    | none => simp [checkG06OrdinaryCorrelationNat499,checkG06SourcePacket499,read] at yes
    | some res =>
      obtain ⟨head,whereData⟩ := res
      simp only [checkG06OrdinaryCorrelationNat499,checkG06SourcePacket499,read,Bool.and_eq_true] at yes
      exact ⟨(original_g06_binder_check_keeps_all_three_capture_names499 a).mp yes.1,
        (original_g06_ordinary_head_has_exact_nat_span499 a).mp ⟨head,yes.2.1⟩,
        (original_g06_where_nat_wire_exact499 a).mp ⟨whereData,yes.2.2⟩⟩
  · rintro ⟨binder,head,whereData⟩
    obtain ⟨h,hpass⟩ := (original_g06_ordinary_head_has_exact_nat_span499 a).mpr head
    obtain ⟨w,wpass⟩ := (original_g06_where_nat_wire_exact499 a).mpr whereData
    have bpass := (original_g06_binder_check_keeps_all_three_capture_names499 a).mpr binder
    exact ⟨encodeG06SourcePacket499 h w,by simp
      [checkG06OrdinaryCorrelationNat499,checkG06SourcePacket499,original_g06_packet_replays_exactly_both_subtokens499,bpass,hpass,wpass]⟩

theorem checked_g06_nat_ordinary_correlation_uses_the_same_original_frame499
    {p : FullProblem} (a : G06OriginalSite498 p) (data : List Nat)
    (yes : checkG06OrdinaryCorrelationNat499 a data = true) : G06CorrelatedRead498 a := by
  obtain ⟨binder,head,whereSpan⟩ :=
    (g06_nat_correlation_replays_the_real_where_clause_and_all_ordinary_heads499 a).mp ⟨data,yes⟩
  exact ⟨binder,GeneralDeclarativeNormalized320.ordered_map head
    (fun _ _ _ _ h => GeneralDeclarativeI65.DeepHead.ordinary h),whereSpan⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
