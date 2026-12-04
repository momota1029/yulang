import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereReturnSlots632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

def actualPairedCaptures632 (a b : Pat) (x y : InputSite) : List Captured :=
  captured a x.shape x.position x.bytes [] ++ captured b y.shape y.position y.bytes []

private theorem actual_pair_names_distinct632 (a b : Pat) (x y : InputSite)
    (one : (a.vars ++ b.vars).Nodup) :
    ((actualPairedCaptures632 a b x y).map Captured.name).Nodup := by
  unfold actualPairedCaptures632
  rw [List.map_append]
  exact List.Nodup.sublist ((captured_names_sublist a x.shape x.position x.bytes []).append
    (captured_names_sublist b y.shape y.position y.bytes [])) one

/-- Compute where returns using the actual captured input occurrences,
but only for a whole paired head that has no definite mismatch. -/
theorem paired_seat_captures_and_where632 {f : Source2} {d : Impl2} {r : Role2}
    {owner ri : Nat} {a b : Pat} (x y : InputSite) {s : Seat2}
    (head : MultiHeadWritten f owner d ri r) (heads : d.heads = [a,b])
    (seen : matchingSeat f [x,y] owner = some s) :
    s.captures = (if eligible s.visits then actualPairedCaptures632 a b x y else []) ∧
    s.whereReturns = (if eligible s.visits then reachedWhere f owner d s.captures else []) := by
  have role := (multiRole_lookup_iff _ _ _ _).mpr head.2.1
  let ps := (headSites f owner d).zip [x,y]
  let vs := ps.map (fun (p,t) => comparePosition p t)
  let cap := if eligible vs then actualPairedCaptures632 a b x y else []
  have h : matchingSeat f [x,y] owner =
      some ⟨owner,ri,vs,cap,if eligible vs then reachedWhere f owner d cap else []⟩ := by
    unfold matchingSeat
    simp only [head.1,Option.bind_eq_bind,Option.bind_some,role,head.2.2.1,head.2.2.2,
      heads,bne_self_eq_false,Bool.false_eq_true,Bool.or_self,ite_false,List.length_cons,List.length_nil]
    simp [ps,vs,cap,actualPairedCaptures632,headSites,heads,List.zipIdx]
  have eq := Option.some.inj (seen.symm.trans h)
  subst s
  exact ⟨rfl,rfl⟩

private theorem cyclic_in_pair_iff632 (a b : Pat) (x y : InputSite) (name : String) :
    (∃ c ∈ actualPairedCaptures632 a b x y,c.name = name ∧ ∃ n,c.shape = .cycle n) ↔
      CycleCaptured a x.shape name ∨ CycleCaptured b y.shape name := by
  constructor
  · rintro ⟨c,hc,cn,n,cv⟩
    rcases List.mem_append.mp hc with left | right
    · exact Or.inl ((capture_cyclic_value_iff _ _ _ _ _ _).mp ⟨c,left,cn,n,cv⟩)
    · exact Or.inr ((capture_cyclic_value_iff _ _ _ _ _ _).mp ⟨c,right,cn,n,cv⟩)
  · intro h
    rcases h with left | right
    · obtain ⟨c,hc,e,n,nn⟩ := (capture_cyclic_value_iff a x.shape x.position x.bytes [] _).mpr left
      exact ⟨c,List.mem_append_left _ hc,e,n,nn⟩
    · obtain ⟨c,hc,e,n,nn⟩ := (capture_cyclic_value_iff b y.shape y.position y.bytes [] _).mpr right
      exact ⟨c,List.mem_append_right _ hc,e,n,nn⟩

private theorem nonempty_where_iff632 (f : Source2) (owner : Nat) (d : Impl2)
    (a b : Pat) (x y : InputSite) (uniqueNames : (a.vars ++ b.vars).Nodup) :
    reachedWhere f owner d (actualPairedCaptures632 a b x y) ≠ [] ↔
    ∃ (w : Where2) (k j : Nat) (name : String), d.wheres[k]? = some w ∧ w.args[j]? = some (.var name) ∧
      (CycleCaptured a x.shape name ∨ CycleCaptured b y.shape name) := by
  let caps := actualPairedCaptures632 a b x y
  have names := actual_pair_names_distinct632 a b x y uniqueNames
  constructor
  · intro hne
    cases eq : reachedWhere f owner d caps with
    | nil => exact False.elim (hne eq)
    | cons ret more =>
      have seen : ret ∈ reachedWhere f owner d caps := by rw [eq]; exact List.mem_cons_self
      obtain ⟨k,w,j,binder,c,n,atW,atJ,hc,hname,hshape,_⟩ :=
        (reached_where_written_slot632 f owner d caps names ret).mp seen
      exact ⟨w,k,j,binder,atW,atJ,(cyclic_in_pair_iff632 a b x y binder).mp ⟨c,hc,hname,n,hshape⟩⟩
  · rintro ⟨w,k,j,binder,atW,atJ,h⟩
    obtain ⟨c,hc,hname,n,hshape⟩ := (cyclic_in_pair_iff632 a b x y binder).mpr h
    let ret : WhereReturn := ⟨owner,k,j,whereSite2 f owner d k w,n⟩
    have mem := (reached_where_written_slot632 f owner d caps names ret).mpr
      ⟨k,w,j,binder,c,n,atW,atJ,hc,hname,hshape,rfl⟩
    intro e
    rw [e] at mem
    exact List.not_mem_nil mem

/-- In the no-repeated-head-variable ordinary fragment, the actual
paired scan reaches a where input exactly in the independent
PairWhereReaches situation. A failed other head position cannot donate
a where return and a named output cannot act as an ordinary input. -/
theorem paired_where_k2_exact632 {f : Source2} {d : Impl2} {r : Role2}
    {owner ri : Nat} {a b : Pat} (x y : InputSite)
    (head : MultiHeadWritten f owner d ri r) (heads : d.heads = [a,b])
    (uniqueNames : (a.vars ++ b.vars).Nodup) :
    (∃ s,matchingSeat f [x,y] owner = some s ∧ s.whereReturns ≠ []) ↔
      PairWhereReaches f x.shape y.shape owner := by
  constructor
  · rintro ⟨s,ran,ne⟩
    have h := paired_seat_captures_and_where632 x y head heads ran
    have eligibleS : eligible s.visits = true := by
      by_cases e : eligible s.visits = true
      · exact e
      · simp [e] at h
        exact False.elim (ne h.2)
    have pm := (paired_candidate_iff f x y owner).mp ⟨s,ran,eligibleS⟩
    have hh : reachedWhere f owner d (actualPairedCaptures632 a b x y) ≠ [] := by
      have hs : s.whereReturns = reachedWhere f owner d (actualPairedCaptures632 a b x y) := by
        have cap : s.captures = actualPairedCaptures632 a b x y := by simpa [eligibleS] using h.1
        simpa [eligibleS,cap] using h.2
      exact fun empty => ne (hs.trans empty)
    obtain ⟨w,k,j,binder,hw,hp,cyc⟩ := (nonempty_where_iff632 f owner d a b x y uniqueNames).mp hh
    exact ⟨pm,d,a,b,w,k,j,binder,head.1,heads,hw,hp,cyc⟩
  · rintro ⟨pm,d',a',b',w,k,j,binder,row,ps,hw,hp,cyc⟩
    have dEq := Row2.impl.inj (Option.some.inj (head.1.symm.trans row))
    subst d'
    have eq : [a,b] = [a',b'] := heads.symm.trans ps
    simp only [List.cons.injEq,and_true] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨s,run,eligibleS⟩ := (paired_candidate_iff f x y owner).mpr pm
    have h := paired_seat_captures_and_where632 x y head heads run
    have ne := (nonempty_where_iff632 f owner d a b x y uniqueNames).mpr ⟨w,k,j,binder,hw,hp,cyc⟩
    have cap : s.captures = actualPairedCaptures632 a b x y := by simpa [eligibleS] using h.1
    have ret : s.whereReturns = reachedWhere f owner d (actualPairedCaptures632 a b x y) := by
      simpa [eligibleS,cap] using h.2
    exact ⟨s,run,by rw [ret]; exact ne⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
