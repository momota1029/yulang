import Yulang.GeneralDeclarativeI65I74OriginalOriginSpans497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWhere319 (Capture)
open Checker408 (Problem)

def RawWhereSpan494.originIndices497 (a : RawWhereSpan494) : Nat × Nat × Nat :=
  (a.origins.lower,a.origins.center,a.origins.upper)

def readOriginalSpanAtRoot497 (os : List Origin) (root : Capture)
    (positions : Nat × Nat × Nat) : Option RawWhereSpan494 := do
  let l ← readOpenOriginPoint497 os root.lower positions.1
  let c ← readOpenOriginPoint497 os root.center positions.2.1
  let u ← readOpenOriginPoint497 os root.upper positions.2.2
  if sameOriginSpanLabel497 l c u then some (assembleOriginSpan497 root l c u) else none

def readOriginalSpanAt497 (p : Problem) (positions : Nat × Nat × Nat) : Option RawWhereSpan494 :=
  match p.root.demand.arguments with
  | [root] => readOriginalSpanAtRoot497 p.state.core.origins root positions
  | _ => none

private theorem directed_assemble_reads_exact_indices497 {os : List Origin} {root : Capture}
    {positions : Nat × Nat × Nat} {l c u : OpenOriginPoint497}
    (atL : readOpenOriginPoint497 os root.lower positions.1 = some l)
    (atC : readOpenOriginPoint497 os root.center positions.2.1 = some c)
    (atU : readOpenOriginPoint497 os root.upper positions.2.2 = some u) :
    (assembleOriginSpan497 root l c u).originIndices497 = positions := by
  rcases positions with ⟨i,j,k⟩
  change (l.index,c.index,u.index) = (i,j,k)
  rw [(read_open_origin_point_exact497 ..).mp atL |>.1,
    (read_open_origin_point_exact497 ..).mp atC |>.1,(read_open_origin_point_exact497 ..).mp atU |>.1]

theorem original_span_indexed_read_is_exact497 (p : Problem) (positions : Nat × Nat × Nat)
    (a : RawWhereSpan494) :
    readOriginalSpanAt497 p positions = some a ↔
      a.originIndices497 = positions ∧ OriginalSpanOrigins497 p a := by
  constructor
  · intro read
    unfold readOriginalSpanAt497 at read
    split at read
    · rename_i root args
      have witness : ∃ l, readOpenOriginPoint497 p.state.core.origins root.lower positions.1 = some l ∧
          ∃ c, readOpenOriginPoint497 p.state.core.origins root.center positions.2.1 = some c ∧
          ∃ u, readOpenOriginPoint497 p.state.core.origins root.upper positions.2.2 = some u ∧
          (if sameOriginSpanLabel497 l c u then some (assembleOriginSpan497 root l c u) else none) = some a := by
        simpa only [readOriginalSpanAtRoot497,bind,Option.bind_eq_some_iff] using read
      obtain ⟨l,lr,c,cr,u,ur,joins⟩ := witness
      by_cases labels : sameOriginSpanLabel497 l c u = true
      · have eq : assembleOriginSpan497 root l c u = a := by simpa [labels] using joins
        subst a
        obtain ⟨low,actual,high⟩ := assembled_origin_span_recovers_each_mode497 root l c u
          (of_decide_eq_true labels)
        refine ⟨directed_assemble_reads_exact_indices497 lr cr ur,args,fun mode => ?_⟩
        cases mode
        · rw [low]; exact (read_open_origin_point_exact497 ..).mp lr |>.2
        · rw [high]; exact (read_open_origin_point_exact497 ..).mp ur |>.2
        · rw [actual]; exact (read_open_origin_point_exact497 ..).mp cr |>.2
      · simp [labels] at joins
    · contradiction
  · rintro ⟨rfl,args,all⟩
    have low := (read_open_origin_point_exact497 p.state.core.origins a.root.lower
      a.origins.lower (a.point497 .lower)).mpr ⟨rfl,all .lower⟩
    have actual := (read_open_origin_point_exact497 p.state.core.origins a.root.center
      a.origins.center (a.point497 .actual)).mpr ⟨rfl,all .actual⟩
    have high := (read_open_origin_point_exact497 p.state.core.origins a.root.upper
      a.origins.upper (a.point497 .upper)).mpr ⟨rfl,all .upper⟩
    have labels : sameOriginSpanLabel497 (a.point497 .lower) (a.point497 .actual) (a.point497 .upper) = true :=
      decide_eq_true ⟨rfl,rfl⟩
    simp [readOriginalSpanAt497,args,readOriginalSpanAtRoot497,RawWhereSpan494.originIndices497,
      low,actual,high,labels,assembling_a_spans_own_points_is_identity497]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
