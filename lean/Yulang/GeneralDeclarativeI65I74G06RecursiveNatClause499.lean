import Yulang.GeneralDeclarativeI65I74G06RecursiveCodec499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessBound349 (Range)
open GeneralDeclarativeDemand320 (WhereArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

private theorem prefixSomeBind {A B : Type} (x : A) (f : A → Option B) :
    (some x >>= f) = f x := rfl

def encodeG06Ranges499 : List Range → List Nat
  | [] => [0]
  | r::rest => [1] ++ encodeG06Bound499 r.lowerToCenter ++
        encodeG06Bound499 r.centerToUpper ++ encodeG06Ranges499 rest

def parseG06Ranges499 : Nat → List Nat → Option (List Range × List Nat)
  | 0,_ => none
  | _+1,0::rest => some ([],rest)
  | f+1,1::rest => do
    let (a,remainderA) ← parseG06Bound499 f rest
    let (b,remainderB) ← parseG06Bound499 f remainderA
    let (rs,remainder) ← parseG06Ranges499 f remainderB
    pure (⟨a,b⟩::rs,remainder)
  | _,_ => none

theorem g06_range_list_prefix_round_trip499 (rs : List Range) (suffix : List Nat)
    (fuel : Nat) (enough : (encodeG06Ranges499 rs).length ≤ fuel) :
    parseG06Ranges499 fuel (encodeG06Ranges499 rs ++ suffix) = some (rs,suffix) := by
  induction rs generalizing suffix fuel with
  | nil =>
    cases fuel with
    | zero => simp [encodeG06Ranges499] at enough
    | succ _ => rfl
  | cons r rs ih =>
    cases r with
    | mk a b =>
      cases fuel with
      | zero => simp [encodeG06Ranges499] at enough
      | succ f =>
        simp only [encodeG06Ranges499,List.length_append,List.length_cons,List.length_nil] at enough
        simp only [encodeG06Ranges499,List.cons_append,List.nil_append,List.append_assoc,parseG06Ranges499]
        rw [g06_bound_prefix_parser_round_trip499 a _ f (by omega)]
        simp only [prefixSomeBind]
        rw [g06_bound_prefix_parser_round_trip499 b _ f (by omega)]
        simp only [prefixSomeBind]
        rw [ih suffix f (by omega)]
        rfl

def encodeG06WhereArg499 (w : G06WhereWire499) : List Nat :=
  encodeG06Ranges499 w.track ++ encodeG06Read499 w.lower ++
    encodeG06Read499 w.center ++ encodeG06Read499 w.upper

def parseG06WhereArg499 (fuel : Nat) (data : List Nat) : Option (G06WhereWire499 × List Nat) := do
  let (paths,afterTrack) ← parseG06Ranges499 fuel data
  let (lo,afterLow) ← parseG06Read499 fuel afterTrack
  let (ce,afterCenter) ← parseG06Read499 fuel afterLow
  let (hi,after) ← parseG06Read499 fuel afterCenter
  pure (⟨paths,lo,ce,hi⟩,after)

theorem g06_where_arg_prefix_round_trip499 (w : G06WhereWire499) (suffix : List Nat)
    (fuel : Nat) (enough : (encodeG06WhereArg499 w).length ≤ fuel) :
    parseG06WhereArg499 fuel (encodeG06WhereArg499 w ++ suffix) = some (w,suffix) := by
  simp only [encodeG06WhereArg499,List.length_append] at enough
  simp only [encodeG06WhereArg499,List.append_assoc,parseG06WhereArg499]
  rw [g06_range_list_prefix_round_trip499 w.track _ fuel (by omega)]
  simp only [prefixSomeBind]
  rw [g06_recursive_read_prefix_parser_round_trip499 w.lower _ fuel (by omega)]
  simp only [prefixSomeBind]
  rw [g06_recursive_read_prefix_parser_round_trip499 w.center _ fuel (by omega)]
  simp only [prefixSomeBind]
  rw [g06_recursive_read_prefix_parser_round_trip499 w.upper suffix fuel (by omega)]
  cases w
  rfl

def encodeG06WhereList499 : List G06WhereWire499 → List Nat
  | [] => [0]
  | w::ws => [1] ++ encodeG06WhereArg499 w ++ encodeG06WhereList499 ws

def parseG06WhereList499 : Nat → List Nat → Option (List G06WhereWire499 × List Nat)
  | 0,_ => none
  | _+1,0::rest => some ([],rest)
  | f+1,1::rest => do
    let (w,afterW) ← parseG06WhereArg499 f rest
    let (ws,after) ← parseG06WhereList499 f afterW
    pure (w::ws,after)
  | _,_ => none

theorem g06_where_list_prefix_round_trip499 (ws : List G06WhereWire499) (suffix : List Nat)
    (fuel : Nat) (enough : (encodeG06WhereList499 ws).length ≤ fuel) :
    parseG06WhereList499 fuel (encodeG06WhereList499 ws ++ suffix) = some (ws,suffix) := by
  induction ws generalizing suffix fuel with
  | nil =>
    cases fuel with
    | zero => simp [encodeG06WhereList499] at enough
    | succ _ => rfl
  | cons w ws ih =>
    cases fuel with
    | zero => simp [encodeG06WhereList499] at enough
    | succ f =>
      simp only [encodeG06WhereList499,List.length_append,List.length_cons,List.length_nil] at enough
      simp only [encodeG06WhereList499,List.cons_append,List.nil_append,List.append_assoc,parseG06WhereList499]
      rw [g06_where_arg_prefix_round_trip499 w _ f (by omega)]
      simp only [prefixSomeBind]
      rw [ih suffix f (by omega)]
      rfl

def decodeG06WhereList499 (data : List Nat) : Option (List G06WhereWire499) :=
  match parseG06WhereList499 data.length data with
  | some (ws,[]) => some ws
  | _ => none

theorem decoded_g06_where_list_consumes_the_entire_packet499
    (data : List Nat) (ws : List G06WhereWire499) :
    decodeG06WhereList499 data = some ws ↔ parseG06WhereList499 data.length data = some (ws,[]) := by
  unfold decodeG06WhereList499
  cases parseG06WhereList499 data.length data with
  | none => simp
  | some pair =>
    rcases pair with ⟨w,rest⟩
    cases rest <;> simp

theorem g06_where_nat_wire_round_trip499 (ws : List G06WhereWire499) :
    decodeG06WhereList499 (encodeG06WhereList499 ws) = some ws := by
  apply (decoded_g06_where_list_consumes_the_entire_packet499 _ _).mpr
  simpa only [List.append_nil] using
    g06_where_list_prefix_round_trip499 ws [] (encodeG06WhereList499 ws).length (Nat.le_refl _)

/-- The Nat wire is only an encoding of actual ordinary evidence. It does
not decode the authored frame, infer a head, or elect a child. -/
def checkG06OriginalWhereNat499 {p : FullProblem} (a : G06OriginalSite498 p)
    (data : List Nat) : Bool :=
  match decodeG06WhereList499 data with
  | some ws => checkG06OriginalRecursiveClause499 a ws
  | none => false

theorem original_g06_where_nat_wire_exact499 {p : FullProblem} (a : G06OriginalSite498 p) :
    (∃ data, checkG06OriginalWhereNat499 a data = true) ↔
      All₂ (WhereArg p.old.state.core.current.ordinary
        (authoredRegistry p.old.state.core.current).constructors
        (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
        a.child.demand.arguments a.clause.arguments := by
  rw [← original_recursive_clause_has_exact_g06_where_read499 a]
  constructor
  · rintro ⟨data,ok⟩
    unfold checkG06OriginalWhereNat499 at ok
    cases parse : decodeG06WhereList499 data with
    | none => simp [parse] at ok
    | some ws => exact ⟨ws,by simpa only [parse] using ok⟩
  · rintro ⟨ws,ok⟩
    exact ⟨encodeG06WhereList499 ws, by
      simpa only [checkG06OriginalWhereNat499,g06_where_nat_wire_round_trip499] using ok⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
