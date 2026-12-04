import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepair
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairElection633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

private theorem find_actual_owner633 {f : Source2} {x y : InputSite} {s : Seat2}
    (h : matchingSeat f [x,y] s.owner = some s) (ok : eligible s.visits = true) :
    (actualPairTape632 f x y).find? (fun t => t.owner == s.owner && eligible t.visits) = some s := by
  generalize hn : (actualPairTape632 f x y).find?
    (fun t => t.owner == s.owner && eligible t.visits) = result
  cases result with
  | none =>
    have no := List.find?_eq_none.mp hn s (seat_tape_contains633 h)
    simp [ok] at no
  | some t =>
    have hit := (List.find?_eq_some_iff_append.mp hn).1
    have eq : t.owner = s.owner := by
      simp only [Bool.and_eq_true,beq_iff_eq] at hit
      exact hit.1
    have mem : t ∈ actualPairTape632 f x y := List.mem_of_find?_eq_some hn
    have seen := seat_tape_row633 mem
    rw [eq,h] at seen
    exact congrArg some (Option.some.inj seen).symm

private theorem one_where_slot633 {d : Impl2} {w : Where2} (h : d.wheres = [w])
    {k : Nat} {u : Where2} (r : d.wheres[k]? = some u) : k = 0 ∧ u = w := by
  rw [h] at r
  cases k <;> simp_all

private theorem reached_single_clause633 {f : Source2} {d : Impl2} {r : Role2}
    {i ri : Nat} {a b : Pat} {x y : InputSite} {s : Seat2} {w : Where2}
    (head : MultiHeadWritten f i d ri r) (heads : d.heads = [a,b])
    (one : (a.vars ++ b.vars).Nodup) (clause : d.wheres = [w])
    (seat : matchingSeat f [x,y] i = some s) (hit : s.whereReturns ≠ []) :
    s.whereReturns.any (fun ret => ret.ordinal == 0) = true := by
  have h := paired_seat_captures_and_where632 x y head heads seat
  have ok : eligible s.visits = true := by
    cases he : eligible s.visits
    · exact False.elim (hit (by simpa [he] using h.2))
    · rfl
  have cap : s.captures = actualPairedCaptures632 a b x y := by
    simpa [ok] using h.1
  have names : (s.captures.map Captured.name).Nodup := by
    rw [cap,actualPairedCaptures632,List.map_append]
    exact List.Nodup.sublist ((captured_names_sublist a x.shape x.position x.bytes []).append
      (captured_names_sublist b y.shape y.position y.bytes [])) one
  have e : s.whereReturns = reachedWhere f i d s.captures := by simpa [ok] using h.2
  cases he : s.whereReturns with
  | nil => exact False.elim (hit he)
  | cons u us =>
    have mem : u ∈ reachedWhere f i d s.captures := by rw [← e,he]; exact List.mem_cons_self
    obtain ⟨k,v,_,_,_,_,hw,_,_,_,_,rfl⟩ := (reached_where_written_slot632 f i d s.captures names u).mp mem
    have hk := (one_where_slot633 clause hw).1
    simp [hk]

/-- For the one where clause admitted by the frozen projected-output
branch, a real reached reservation exists exactly for its original
written holder and an actual ordinary where return. The witness on the
right is independent of the reservation and written at that ordinal. -/
theorem reached_reservation_exact633 {f : Source2} {p : ProjectionAt}
    {x y : InputSite} {s : Seat2} {d : Impl2} {r : Role2} {ri : Nat} {w : Where2}
    (head : MultiHeadWritten f p.owner d ri r)
    (seat : matchingSeat f [x,y] p.owner = some s) (eligibleS : eligible s.visits = true)
    (clause : d.wheres = [w]) (holderRow : Nat) :
    (RawProjectedHolder f p d 0 w holderRow ∧
      s.whereReturns.any (fun ret => ret.ordinal == 0) = true) →
    reserveReachedWithUniqueMemberI124 f p (actualPairTape632 f x y) =
      some ⟨p.owner,0,p.outputOrdinal,p.output,holderRow,p.member,w.args,8*f.size+p.owner,
        rhsSite2 f p.owner d p.outputOrdinal p.output (.project p.binder p.member),
        whereSite2 f p.owner d 0 w⟩ := by
  rintro ⟨written,reached⟩
  obtain ⟨_,_,_,_,_,_,_,own,_,_,_⟩ := computed_seat_has_written_head seat
  have find : (actualPairTape632 f x y).find?
      (fun s => s.owner == p.owner && eligible s.visits) = some s := by
    simpa [own] using find_actual_owner633 (by rw [own]; exact seat) eligibleS
  have read := (unique_projected_holder_exact632 f p d 0 w holderRow).mpr written
  have zi : d.wheres.zipIdx = [(w,0)] := by rw [clause]; rfl
  have reachedOrd : ∃ r ∈ s.whereReturns,r.ordinal = 0 := by simpa using reached
  simp [reserveReachedWithUniqueMemberI124,find,head.1,zi,read,unique,reachedOrd,own]

/-- The authored projection owner contributes the sole clause's actual
return. No premise mentions a generated equation or final wire. -/
theorem raw_projected_phase_builds_reservation633 {f : Source2} {p : ProjectionAt}
    {x y : InputSite} {d : Impl2} {w : Where2} {ri : Nat}
    (whereWritten : PairWhereReaches f x.shape y.shape p.owner)
    (row : f.rows[p.owner]? = some (.impl d))
    (clause : d.wheres = [w]) (holder : RawProjectedHolder f p d 0 w ri)
    (nd : (d.heads.flatMap Pat.vars).Nodup) :
    ∃ reserve,reserveReachedWithUniqueMemberI124 f p (actualPairTape632 f x y) = some reserve := by
  obtain ⟨d',j,r,a,b,_,_,wh,heads,_,_,_,_⟩ := whereWritten.1
  have same := Row2.impl.inj (Option.some.inj (wh.1.symm.trans row))
  subst d'
  have names : (a.vars ++ b.vars).Nodup := by simpa [heads] using nd
  obtain ⟨s,run,hit⟩ := (paired_where_k2_exact632 x y wh heads names).mpr whereWritten
  have cap := paired_seat_captures_and_where632 x y wh heads run
  have ok : eligible s.visits = true := by
    cases h : eligible s.visits
    · exact False.elim (hit (by simpa [h] using cap.2))
    · rfl
  exact ⟨_, reached_reservation_exact633 wh run ok clause ri
    ⟨holder,reached_single_clause633 wh heads names clause run hit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
