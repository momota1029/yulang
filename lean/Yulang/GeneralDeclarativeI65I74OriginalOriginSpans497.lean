import Yulang.GeneralDeclarativeI65I74OriginalOriginPoint497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open Checker408 (Problem)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)

def RawWhereSpan494.point497 (a : RawWhereSpan494) (mode : Mode) : OpenOriginPoint497 :=
  ⟨byMode a.origins mode,a.label,byMode a.field mode,byMode a.tail mode⟩

def assembleOriginSpan497 (root : Capture) (l c u : OpenOriginPoint497) : RawWhereSpan494 :=
  ⟨root,l.label,⟨l.field,c.field,u.field⟩,⟨l.tail,c.tail,u.tail⟩,⟨l.index,c.index,u.index⟩⟩

def sameOriginSpanLabel497 (l c u : OpenOriginPoint497) : Bool :=
  decide (c.label = l.label ∧ u.label = l.label)

def rawOriginalOriginSpans497 (p : Problem) : List RawWhereSpan494 :=
  match p.root.demand.arguments with
  | [root] =>
    let os := p.state.core.origins
    let lowers := originalOriginPoints497 os root.lower
    let middles := originalOriginPoints497 os root.center
    let uppers := originalOriginPoints497 os root.upper
    lowers.flatMap fun l => middles.flatMap fun c => uppers.filterMap fun u =>
      if sameOriginSpanLabel497 l c u then some (assembleOriginSpan497 root l c u) else none
  | _ => []

def OriginalSpanOrigins497 (p : Problem) (a : RawWhereSpan494) : Prop :=
  p.root.demand.arguments = [a.root] ∧
  ∀ mode, OriginalOriginPoint497 p.state.core.origins (byMode a.root mode) (a.point497 mode)

theorem assembled_origin_span_recovers_each_mode497 (root : Capture)
    (l c u : OpenOriginPoint497) (labels : c.label = l.label ∧ u.label = l.label) :
    (assembleOriginSpan497 root l c u).point497 .lower = l ∧
    (assembleOriginSpan497 root l c u).point497 .actual = c ∧
    (assembleOriginSpan497 root l c u).point497 .upper = u := by
  rcases l with ⟨i,ln,lf,lt⟩
  rcases c with ⟨j,cn,cf,ct⟩
  rcases u with ⟨k,un,uf,ut⟩
  obtain ⟨rfl,rfl⟩ := labels
  exact ⟨rfl,rfl,rfl⟩

theorem assembling_a_spans_own_points_is_identity497 (a : RawWhereSpan494) :
    assembleOriginSpan497 a.root (a.point497 .lower) (a.point497 .actual) (a.point497 .upper) = a := by
  rcases a with ⟨r,l,⟨f,c,u⟩,⟨t,v,w⟩,⟨i,j,k⟩⟩
  rfl

theorem raw_original_span_enumeration_has_exact_original_coordinates497
    (p : Problem) (a : RawWhereSpan494) :
    a ∈ rawOriginalOriginSpans497 p ↔ OriginalSpanOrigins497 p a := by
  constructor
  · intro ran
    unfold rawOriginalOriginSpans497 at ran
    split at ran
    · rename_i root rootArgs
      have r : ∃ l ∈ originalOriginPoints497 p.state.core.origins root.lower,
          ∃ c ∈ originalOriginPoints497 p.state.core.origins root.center,
          ∃ u ∈ originalOriginPoints497 p.state.core.origins root.upper,
            (if sameOriginSpanLabel497 l c u then some (assembleOriginSpan497 root l c u) else none) = some a := by
        simpa only [List.mem_flatMap,List.mem_filterMap] using ran
      obtain ⟨l,ll,c,cc,u,uu,yes⟩ := r
      by_cases h : sameOriginSpanLabel497 l c u = true
      · have eq : assembleOriginSpan497 root l c u = a := by simpa [h] using yes
        subst a
        obtain ⟨isL,isC,isU⟩ := assembled_origin_span_recovers_each_mode497 root l c u
          (of_decide_eq_true h)
        refine ⟨rootArgs,fun mode => ?_⟩
        cases mode
        · rw [isL]; exact (original_origin_points_are_exhaustive497 ..).mp ll
        · rw [isU]; exact (original_origin_points_are_exhaustive497 ..).mp uu
        · rw [isC]; exact (original_origin_points_are_exhaustive497 ..).mp cc
      · simp [h] at yes
    · cases ran
  · rintro ⟨arg,all⟩
    simp only [rawOriginalOriginSpans497,arg,List.mem_flatMap,List.mem_filterMap]
    refine ⟨a.point497 .lower,(original_origin_points_are_exhaustive497 ..).mpr (all .lower),
      a.point497 .actual,(original_origin_points_are_exhaustive497 ..).mpr (all .actual),
      a.point497 .upper,(original_origin_points_are_exhaustive497 ..).mpr (all .upper),?_⟩
    have yes : sameOriginSpanLabel497 (a.point497 .lower) (a.point497 .actual) (a.point497 .upper) = true :=
      decide_eq_true ⟨rfl,rfl⟩
    simp [yes,assembling_a_spans_own_points_is_identity497]

def originalWhereSpans497 (p : Problem) : List RawWhereSpan494 :=
  (rawOriginalOriginSpans497 p).filter (checkOriginalWhereSpan496 p)

theorem original_where_span_reader_is_exact497 (p : Problem) (a : RawWhereSpan494) :
    a ∈ originalWhereSpans497 p ↔ OriginalWhereSpan496 p a := by
  simp only [originalWhereSpans497,List.mem_filter,raw_original_span_enumeration_has_exact_original_coordinates497,
    check_original_where_span_exact496]
  refine ⟨And.right,fun exact => ⟨⟨exact.1,?_⟩,exact⟩⟩
  intro mode
  exact (exact.2.2.2.2 mode).1

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
