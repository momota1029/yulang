import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairGuards633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairReservation633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def noActiveWhere633 (f : Source2) (tape : List Seat2) : Bool :=
  tape.all fun s =>
    match f.rows[s.owner]? with
    | some (.impl d) => !eligible s.visits || d.wheres.isEmpty
    | _ => false

theorem no_active_where_exact633 (f : Source2) (x y : InputSite) :
    noActiveWhere633 f (actualPairTape632 f x y) = true ↔
      ∀ j d,PairMatch f x.shape y.shape j → f.rows[j]? = some (.impl d) → d.wheres = [] := by
  rw [noActiveWhere633,List.all_eq_true]
  constructor
  · intro h j d matchD row
    obtain ⟨s,ran,ok⟩ := (paired_candidate_iff f x y j).mpr matchD
    obtain ⟨_,_,_,_,_,_,_,own,_,_,_⟩ := computed_seat_has_written_head ran
    have e := h s (seat_tape_contains633 ran)
    simpa [own,row,ok] using e
  · intro h s inTape
    have run := seat_tape_row633 inTape
    obtain ⟨d,_,_,_,_,head,_,_,_,_,_⟩ := computed_seat_has_written_head run
    cases hv : eligible s.visits
    · simp [head.1,hv]
    · have q := (paired_candidate_iff f x y s.owner).mp ⟨s,run,hv⟩
      simp [head.1,hv,h _ _ q head.1]

/-- At a written projected output the independent body classification
forces the unique one-clause case; the produced reservation is not a premise. -/
theorem projected_body_single_clause633 {f : Source2} {p : ProjectionAt}
    {d : Impl2} {r : Role2} (pd : ProjectionWritten f.shadow p)
    (row : f.rows[p.owner]? = some (.impl d))
    (body : MultiBodyWritten f d r) : ∃ w,d.wheres = [w] := by
  obtain ⟨old,oldRow,isOut⟩ := pd.1
  have exactRow : f.shadow.decls[p.owner]? = some (.impl
      ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩) := by
    simp [Source2.shadow,List.getElem?_map,row]
  have eq := Decl629.impl.inj (Option.some.inj (oldRow.symm.trans exactRow))
  subst old
  rcases body.2 with ⟨e,_⟩ | ⟨n,a,i,t,k,df,e,_⟩ | ⟨n,b,m,e,_,h⟩
  · simp [e] at isOut
  · cases hi : p.outputOrdinal <;> simp [e,hi] at isOut
  · cases hw : d.wheres with
    | nil => simp [hw] at h
    | cons w ws =>
      cases ws with
      | nil => exact ⟨w,rfl⟩
      | cons j js => simp [hw] at h

/-- The final gate factored out of the unchanged approved run. -/
def repairedFinal633 (f : Source2) (p : ProjectionAt) (b : GroundRelease)
    (tape : List Seat2) (o : Result) : Option (Option Reserved2) :=
  if p.owner == b.base.root then
    if b.projection.isSome && noActiveWhere633 f tape then some none else none
  else if o == .rejectedK2 then (reserveReachedWithUniqueMemberI124 f p tape).map some else none

private theorem factor_repaired_final633 {A : Type} (f : Source2) (p : ProjectionAt)
    (b : GroundRelease) (ts : List Seat2) (o : Result) (cont : Option Reserved2 → Option A) :
    (if p.owner == b.base.root then
      if b.projection.isSome && ts.all (fun s =>
        match f.rows[s.owner]? with
        | some (Row2.impl d) => !eligible s.visits || d.wheres.isEmpty
        | _ => false) then (some none).bind cont else (none : Option (Option Reserved2)).bind cont
    else if o == .rejectedK2 then ((reserveReachedWithUniqueMemberI124 f p ts).map some).bind cont
      else (none : Option (Option Reserved2)).bind cont) =
    (repairedFinal633 f p b ts o).bind cont := by
  unfold repairedFinal633 noActiveWhere633
  split
  · split <;> rfl
  · split <;> rfl

theorem repaired_run_factored633 (f : Source2) (q : Nat) :
    runMultiStageTwoRepairI124 f q = (do
      if q != f.consumerRow || !validGroundSeparation f then none else
        let use ← unique ([0,1].filterMap (writtenUse f))
        if !I121.checkRecUse (recView f.shadow) then none else
          let p ← projectionAt f.shadow
          let b ← produce f.shadow p
          let ar ← read f.shadow b
          let oldG ← fresh f.shadow ar
          let a := {ar with grant := {ar.grant with useSite := use}}
          let g := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
          let xs ← inputsOf f g
          let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
          let o ← inspectResult xs ts
          if !validMultiArities f then none else
            let md ← ts.mapM (meta2WithUniqueMembersI124 f)
            let reserve ← repairedFinal633 f p b ts o
            some (⟨f.producerRow,q,b.base.root,o⟩,
              ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)) := by
  unfold runMultiStageTwoRepairI124
  split
  · rfl
  · congr 1
    funext use
    split
    · rfl
    · congr 1
      funext p
      congr 1
      funext b
      congr 1
      funext ar
      congr 1
      funext oldG
      dsimp only
      congr 1
      funext xs
      congr 1
      funext o
      split
      · rfl
      · congr 1
        funext md
        exact factor_repaired_final633 (A := NewReport × MultiWire) f p b
          ((List.range f.rows.length).filterMap (matchingSeat f xs)) o (fun reserve =>
            some (⟨f.producerRow,q,b.base.root,o⟩,
              ⟨b,{ar with grant := {ar.grant with useSite := use}},
                {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite},xs,
                (List.range f.rows.length).filterMap (matchingSeat f xs),
                md,reserve,inequalities (positionEqualities f)⟩))

/-- Forward proof of the final projection gate. In the consumer phase the
named holder is reconstructed at the actual cyclic where occurrence. -/
theorem raw_phase_builds_final633 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {b : GroundRelease} {left right : InputSite} {o : Result}
    (root : b.base.root = x.root)
    (projection : b.projection = none ↔ p.owner ≠ x.root)
    (pd : ProjectionWritten f.shadow p)
    (decl : ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) →
      ∃ k r,MultiHeadWritten f j d k r ∧ d.heads.length = 2 ∧
      (d.heads.flatMap Pat.vars).Nodup ∧ MultiBodyWritten f d r ∧
        ∀ w ∈ d.wheres,RawWhereWritten f d w)
    (outcome : inspectResult [left,right] (actualPairTape632 f left right) = some o)
    (phase : RawProjectionPhase f p x left.shape right.shape) :
    ∃ v,repairedFinal633 f p b (actualPairTape632 f left right) o = some v := by
  rcases phase with ⟨own,empty⟩ | ⟨away,reaches,d,k,w,ri,row,hold,_⟩
  · have present : b.projection.isSome = true := by
      cases hp : b.projection with
      | none => exact False.elim (projection.mp hp own)
      | some q => rfl
    exact ⟨none,by simp [repairedFinal633,root,own,present,
      (no_active_where_exact633 f left right).mpr empty]⟩
  · have hw : RawCycleAtPosition f left.shape right.shape :=
      Or.inr ⟨p.owner,Or.inr reaches⟩
    have reject := (paired_k2_before_election_exact632 f left right
      (fun j d h => by obtain ⟨_,_,_,_,n,_,_⟩ := decl j d h; exact n)).mpr hw
    have isK2 := Option.some.inj (outcome.symm.trans reject)
    obtain ⟨_,r,_,_,n,body,_⟩ := decl p.owner d row
    obtain ⟨u,single⟩ := projected_body_single_clause633 pd row body
    have wk : k = 0 ∧ w = u := by
      have hh := hold.1
      rw [single] at hh
      cases k <;> simp_all
    obtain ⟨rfl,rfl⟩ := wk
    obtain ⟨res,run⟩ := raw_projected_phase_builds_reservation633 reaches row single hold n
    exact ⟨some res,by simp [repairedFinal633,root,away,isK2,run]⟩

/-- A successful final reservation recovers the independent projection
phase. The physical ordinal is not allowed to stand in for a written
holder or a reached ordinary child. -/
theorem final_recovers_raw_phase633 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {b : GroundRelease} {left right : InputSite} {o : Result} {res : Option Reserved2}
    (root : b.base.root = x.root)
    (pd : ProjectionWritten f.shadow p)
    (decl : ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) →
      ∃ k r,MultiHeadWritten f j d k r ∧ d.heads.length = 2 ∧
      (d.heads.flatMap Pat.vars).Nodup ∧ MultiBodyWritten f d r ∧
        ∀ w ∈ d.wheres,RawWhereWritten f d w)
    (fin : repairedFinal633 f p b (actualPairTape632 f left right) o = some res) :
    RawProjectionPhase f p x left.shape right.shape := by
  by_cases own : p.owner = x.root
  · have cc : noActiveWhere633 f (actualPairTape632 f left right) = true := by
      cases eq : noActiveWhere633 f (actualPairTape632 f left right) <;>
        simp_all [repairedFinal633]
    exact Or.inl ⟨own,(no_active_where_exact633 f left right).mp cc⟩
  · have k2 : o = .rejectedK2 := by
      by_cases eq : o = .rejectedK2
      · exact eq
      · simp [repairedFinal633,root,own,eq] at fin
    obtain ⟨rv,ran⟩ : ∃ rv,reserveReachedWithUniqueMemberI124 f p (actualPairTape632 f left right) = some rv := by
      cases eq : reserveReachedWithUniqueMemberI124 f p (actualPairTape632 f left right) with
      | none => simp [repairedFinal633,root,own,k2,eq] at fin
      | some rv => exact ⟨rv,rfl⟩
    unfold reserveReachedWithUniqueMemberI124 at ran
    obtain ⟨s,find,ran⟩ := Option.bind_eq_some_iff.mp ran
    have condition := (List.find?_eq_some_iff_append.mp find).1
    have sOwn : s.owner = p.owner := by
      simp only [Bool.and_eq_true,beq_iff_eq] at condition
      exact condition.1
    have actual : matchingSeat f [left,right] p.owner = some s := by
      rw [← sOwn]
      exact seat_tape_row633 (List.mem_of_find?_eq_some find)
    obtain ⟨d,ri,r,a,h,head,heads,_,_,_,_⟩ := computed_seat_has_written_head actual
    have atS : f.rows[s.owner]? = some (.impl d) := by rw [sOwn]; exact head.1
    have ndBody := decl p.owner d head.1
    obtain ⟨_,r',_,_,nd,body,_⟩ := ndBody
    have names : (a.vars ++ h.vars).Nodup := by simpa [heads] using nd
    obtain ⟨w,clause⟩ := projected_body_single_clause633 pd head.1 body
    have zipped : d.wheres.zipIdx = [(w,0)] := by rw [clause]; rfl
    cases he : readUniqueProjectedHolder632 f p d 0 with
    | none => simp [atS,zipped,he,unique] at ran
    | some pair =>
      obtain ⟨u,i⟩ := pair
      have holder := (unique_projected_holder_exact632 f p d 0 u i).mp he
      have idem : w = u := Option.some.inj (by simpa [clause] using holder.1)
      subst u
      have any : s.whereReturns.any (fun ret => ret.ordinal == 0) = true := by
        cases bv : s.whereReturns.any (fun ret => ret.ordinal == 0)
        · have no : ¬ ∃ ret ∈ s.whereReturns,ret.ordinal = 0 := by
            simpa using bv
          simp [atS,zipped,he,unique,no] at ran
        · rfl
      have reached : s.whereReturns ≠ [] := by
        intro emp
        simp [emp] at any
      have wr := (paired_where_k2_exact632 left right head heads names).mp ⟨s,actual,reached⟩
      refine Or.inr ⟨own,wr,d,0,w,i,head.1,holder,?_⟩
      intro k v j hh
      have atW := hh.1
      rw [clause] at atW
      cases k <;> simp_all

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
