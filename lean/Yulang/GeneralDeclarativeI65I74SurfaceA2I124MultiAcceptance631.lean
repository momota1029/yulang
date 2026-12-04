import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiPorts631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiHeads631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- An accepted extended file is exactly the written byte respelling
of the reconstructed original. This lemma does not assume source lexing. -/
theorem decoded_multi_bytes_exact {bytes : ByteArray} {f : Source2}
    (h : decode2 bytes = some f) : bytes = f.emit.toUTF8 := by
  unfold decode2 at h
  obtain ⟨txt,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have byteEq : txt.toUTF8 = bytes := by
    unfold String.fromUTF8? at ht
    split at ht
    · cases ht; rfl
    · contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · rename_i spelling
          have eq := Option.some.inj h
          subst f
          exact byteEq.symm.trans (congrArg String.toUTF8 (beq_iff_eq.mp spelling).symm)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- Factor the exact run's last optional reservation out of the nested
conditional without changing the executable checker. -/
def multiFinalReservation (f : Source2) (p : ProjectionAt) (b : GroundRelease)
    (tape : List Seat2) (o : Result) : Option (Option Reserved2) :=
  if p.owner == b.base.root then
    if b.projection.isSome && tape.all (fun s =>
      match f.rows[s.owner]? with
      | some (Row2.impl d) => !eligible s.visits || d.wheres.isEmpty
      | _ => false) then some none else none
  else if o == .rejectedK2 then (reserveReached2 f p tape).map some else none

private theorem factor_multi_final {A : Type} (f : Source2) (p : ProjectionAt)
    (b : GroundRelease) (ts : List Seat2) (o : Result) (cont : Option Reserved2 → Option A) :
    (if p.owner == b.base.root then
      if b.projection.isSome && ts.all (fun s =>
        match f.rows[s.owner]? with
        | some (Row2.impl d) => !eligible s.visits || d.wheres.isEmpty
        | _ => false) then (some none).bind cont else (none : Option (Option Reserved2)).bind cont
    else if o == .rejectedK2 then ((reserveReached2 f p ts).map some).bind cont
      else (none : Option (Option Reserved2)).bind cont) =
    (multiFinalReservation f p b ts o).bind cont := by
  unfold multiFinalReservation
  split
  · split <;> rfl
  · split <;> rfl

private theorem multi_run_factored (f : Source2) (q : Nat) :
    runMulti f q = (do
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
            let md ← ts.mapM (meta2 f)
            let reserve ← multiFinalReservation f p b ts o
            some (⟨f.producerRow,q,b.base.root,o⟩,
              ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)) := by
  unfold runMulti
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
        exact factor_multi_final (A := NewReport × MultiWire) f p b
          ((List.range f.rows.length).filterMap (matchingSeat f xs)) o (fun reserve =>
            some (⟨f.producerRow,q,b.base.root,o⟩,
              ⟨b,{ar with grant := {ar.grant with useSite := use}},
                {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite},xs,
                (List.range f.rows.length).filterMap (matchingSeat f xs),
                md,reserve,inequalities (positionEqualities f)⟩))

/-- Recover the exact original port sites and separate ordinary endpoints
from every accepted multi-position wire. -/
theorem runMulti_recovers_actual_ports {f : Source2} {q : Nat} {c : NewReport} {w : MultiWire}
    (h : runMulti f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ left right,WrittenShape f f.consumer.first left ∧
      WrittenShape f f.consumer.second right ∧ MultiPositionsWritten f left right w := by
  rw [multi_run_factored] at h
  have good : q = f.consumerRow := by
    by_cases eq : q = f.consumerRow
    · exact eq
    · simp [eq] at h
  have sep : validGroundSeparation f = true := by
    by_cases v : validGroundSeparation f = true
    · exact v
    · have vf : validGroundSeparation f = false := by cases hv : validGroundSeparation f <;> simp_all
      simp [good,vf] at h
  simp only [good,sep,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false] at h
  obtain ⟨use,_,h⟩ := Option.bind_eq_some_iff.mp h
  have rc : I121.checkRecUse (recView f.shadow) = true := by
    cases rr : I121.checkRecUse (recView f.shadow) <;> simp_all
  simp only [rc,Bool.not_true,Bool.false_eq_true,ite_false] at h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ar,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨oldG,og,h⟩ := Option.bind_eq_some_iff.mp h
  let g : I121.FreshGraph := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
  have ge : g.actualItem = returned f.recRow := freshly_solved_actual_item f ar oldG og
  obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o,_,h⟩ := Option.bind_eq_some_iff.mp h
  have va : validMultiArities f = true := by
    cases rr : validMultiArities f <;> simp_all
  simp only [va,Bool.not_true,Bool.false_eq_true,ite_false] at h
  obtain ⟨md,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨reserve,_,h⟩ := Option.bind_eq_some_iff.mp h
  have wh := (Prod.mk.inj (Option.some.inj h)).2
  subst w
  have hx' : inputsOf f g = some xs := hx
  obtain ⟨left,right,wl,wr,xe⟩ := input_ports_iff ge |>.mp hx'
  subst xs
  let x := port f 0 left
  let y := port f 1 right
  refine ⟨good,left,right,wl,wr,⟨⟨x,y,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl⟩⟩
  intro s hs v hv
  change s ∈ (List.range f.rows.length).filterMap (matchingSeat f [x,y]) at hs
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp hs
  obtain ⟨_,_,_,_,_,_,_,_,_,rows⟩ := computed_seat_has_written_head hit
  have here : (v.position,v.argSite,v.endpoint) ∈ s.visits.map
      (fun y => (y.position,y.argSite,y.endpoint)) := List.mem_map.mpr ⟨v,hv,rfl⟩
  rw [rows.2] at here
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at here
  exact here

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
