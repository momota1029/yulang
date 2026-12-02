import Yulang.GeneralDeclarativeI65I74SurfaceGroupedLinkEvidence593
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
/-! A key is not itself authentication. Exact checked rows distinguish
origin, order and values even when a join succeeds structurally. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 SurfaceA1Goal570.Positive

def seedPrefixSites : List Address :=
  [(10,.methodRole),(10,.receiverSource),(6,.implRole)]

def seedWhereSites : List Address :=
  [(6,.whereRole),(6,.whereBinder),(3,.implRole),(3,.rigidHead)]

def seedTape : Tape := Emit574.emittedTape seedFile 10
def keepTape : Tape := Emit574.emittedTape captureFile 10

theorem even_equal_rows_are_not_joined_across_distinct_call_indices
    (f : File) (q r : Nat) (t : Tape) (xs : List (List Address)) (neq : q ≠ r) :
    join (record f q t xs) (record f r t xs) = none := by
  apply join_rejects_wrong_key
  intro eq
  exact neq (congrArg FileCallKey.callIndex eq)

theorem even_equal_rows_are_not_joined_across_distinct_original_file_texts
    {f g : File} (q : Nat) (t u : Tape) (xs ys : List (List Address)) (neq : f.text ≠ g.text) :
    join (record f q t xs) (record g q u ys) = none := by
  apply join_rejects_wrong_key
  intro eq
  exact neq (congrArg FileCallKey.actualText eq)

theorem equal_text_alone_does_not_replace_the_written_statement_table
    {f g : File} (q : Nat) (t u : Tape) (xs ys : List (List Address))
    (neq : f.statements ≠ g.statements) :
    join (record f q t xs) (record g q u ys) = none := by
  apply join_rejects_wrong_key
  intro eq
  exact neq (congrArg FileCallKey.statements eq)

def commonWhereSites : List Address := [(6,.whereRole),(6,.whereBinder)]

theorem cross_file_actual_where_rows_match_but_the_join_fails :
    fiberView seedTape commonWhereSites = [((6,.whereRole),[2]),((6,.whereBinder),[6])] ∧
    fiberView keepTape commonWhereSites = fiberView seedTape commonWhereSites ∧
    join (record seedFile 10 seedTape [commonWhereSites])
      (record captureFile 10 keepTape [commonWhereSites]) = none := by
  refine ⟨by decide,by decide,?_⟩
  exact even_equal_rows_are_not_joined_across_distinct_original_file_texts 10 seedTape keepTape
    [commonWhereSites] [commonWhereSites] (by decide)

def seedForgedWhere : Pieces :=
  ⟨originalKey seedFile 10,
    [[((6,.whereRole),[2]),((6,.whereBinder),[5]),((3,.implRole),[2]),((3,.rigidHead),[0])]]⟩

def seedForgedComposition : Pieces :=
  ⟨originalKey seedFile 10,[fiberView seedTape seedPrefixSites] ++ seedForgedWhere.groups⟩

theorem matching_key_does_not_authenticate_an_actual_wrong_binder_target :
    join (record seedFile 10 seedTape [seedPrefixSites]) seedForgedWhere =
      some seedForgedComposition ∧
    check seedFile 10 seedTape [seedPrefixSites,seedWhereSites] seedForgedComposition = false := by
  refine ⟨by simp [join,record,seedForgedWhere,seedForgedComposition],?_⟩
  have good : fiberView seedTape seedWhereSites =
      [((6,.whereRole),[2]),((6,.whereBinder),[6]),((3,.implRole),[2]),((3,.rigidHead),[0])] := by
    decide
  simp [check,seedForgedComposition,seedForgedWhere,good]

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
