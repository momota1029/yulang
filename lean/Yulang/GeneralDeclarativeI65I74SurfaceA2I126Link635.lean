import Yulang.GeneralDeclarativeI65I74SurfaceA2I126RawProof635
import Yulang.GeneralDeclarativeI65I74SurfaceA2I126PhysicalModels635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxHeartbeats 1800000

private theorem find_physical_seat635 {f : Source2} {a b : InputSite} {j : Nat} {s : Seat2} :
    (actualPairTape632 f a b).find? (fun (t : Seat2) => t.owner == j) = some s ↔
    matchingSeat f [a,b] j = some s := by
  constructor
  · intro h
    have own : s.owner = j := by
      simpa using (List.find?_eq_some_iff_append.mp h).1
    exact own ▸ seat_tape_row633 (List.mem_of_find?_eq_some h)
  · intro ran
    obtain ⟨_,_,_,_,_,_,_,own,_,_,_⟩ := computed_seat_has_written_head ran
    cases h : (actualPairTape632 f a b).find? (fun (t : Seat2) => t.owner == j) with
    | none =>
      have notFound := List.find?_eq_none.mp h s (seat_tape_contains633 ran)
      simp [own] at notFound
    | some t =>
      have ot : t.owner = j := by simpa using (List.find?_eq_some_iff_append.mp h).1
      have rt : matchingSeat f [a,b] j = some t :=
        ot ▸ seat_tape_row633 (List.mem_of_find?_eq_some h)
      exact rt.symm.trans ran

private theorem head_list635 {f : Source2} {j : Nat} {d : Impl2} {hl hr : HeadSite}
    (found : physicalDemands635 f j d = some (hl,hr)) : headSites f j d = [hl,hr] := by
  unfold physicalDemands635 at found
  split at found
  · rename_i a b eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact eq
  · contradiction

private theorem physical_pair_exists635 (f : Source2) (j : Nat) (d : Impl2)
    {l r : Pat} (two : d.heads = [l,r]) :
    ∃ a b, physicalDemands635 f j d = some (a,b) := by
  simp [physicalDemands635,headSites,two,List.zipIdx]

private theorem exact_head_addresses635 {f : Source2} {j rr : Nat} {d : Impl2} {role : Role2}
    {a b : InputSite} {hl hr : HeadSite} {s : Seat2}
    (head : MultiHeadWritten f j d rr role)
    (sites : physicalDemands635 f j d = some (hl,hr))
    (ran : matchingSeat f [a,b] j = some s) :
    s.roleRow = rr ∧ s.visits = [comparePosition hl a,comparePosition hr b] := by
  have rol := (multiRole_lookup_iff f d.role rr role).mpr head.2.1
  have len : d.heads.length = 2 := by
    have h := congrArg List.length (head_list635 sites)
    simpa [headSites] using h
  simp only [matchingSeat,head.1,rol,head.2.2.1,head.2.2.2,len,head_list635 sites,
    Option.bind_eq_bind,Option.bind_some,bne_self_eq_false,Bool.false_eq_true,ite_false,
    List.length_cons,List.length_nil,OfNat.ofNat] at ran
  cases Option.some.inj ran
  exact ⟨rfl,rfl⟩

theorem physical_recovery_exact635 {f : Source2} {l r : Shape} {w : Wire635}
    (inputs : w.inputs = [port f 0 l,port f 1 r])
    (tape : w.visits = actualPairTape632 f (port f 0 l) (port f 1 r))
    (j : Nat) (p : PhysicalPair635) :
    recoverPhysical635 f w j = some p ↔ AuthPhysical635 f l r j p := by
  let x := port f 0 l
  let y := port f 1 r
  constructor
  · intro found
    rw [recoverPhysical635,inputs,tape] at found
    change (do
      let s ← (actualPairTape632 f x y).find? (fun (t : Seat2) => t.owner == j)
      if !eligible s.visits then none else
        let .impl d ← f.rows[j]? | none
        let (hl,hr) ← physicalDemands635 f j d
        if s.visits == [comparePosition hl x,comparePosition hr y] then
          some (⟨j,s.roleRow,x,y,hl,hr⟩ : PhysicalPair635) else none) = some p at found
    obtain ⟨s,seat,found⟩ := Option.bind_eq_some_iff.mp found
    have ran := find_physical_seat635.mp seat
    have ok : eligible s.visits = true := by
      cases e : eligible s.visits <;> simp_all
    obtain ⟨d,ri,rw,a,b,head,heads,_,rel,tests,_⟩ := computed_seat_has_written_head ran
    have hits := (eligible_two_tests s _ _ tests).mp ok
    obtain ⟨hl,hr,sites⟩ := physical_pair_exists635 f j d heads
    have verified := exact_head_addresses635 head sites ran
    simp [head.1,sites,verified.2,rel] at found
    exact ⟨d,ri,rw,a,b,visit a l,visit b r,head,heads,
      executable_visit_written a l,executable_visit_written b r,hits.1,hits.2,
      hl,hr,sites,found.2.symm⟩
  · rintro ⟨d,ri,rw,a,b,ta,tb,head,heads,wa,wb,na,nb,hl,hr,sites,rfl⟩
    obtain ⟨s,ran,_,rel,tests,_⟩ := paired_visits_for_written_head x y head heads
    have tests' : s.visits.map VisitReceipt.test = [ta,tb] := by
      simpa [x,y,port,written_visit_exact wa,written_visit_exact wb] using tests
    have ok := (eligible_two_tests s ta tb tests').mpr ⟨na,nb⟩
    have verified := exact_head_addresses635 head sites ran
    have find := find_physical_seat635.mpr ran
    rw [recoverPhysical635,inputs,tape]
    change (do
      let s ← (actualPairTape632 f x y).find? (fun (t : Seat2) => t.owner == j)
      if !eligible s.visits then none else
        let .impl d ← f.rows[j]? | none
        let (hl,hr) ← physicalDemands635 f j d
        if s.visits == [comparePosition hl x,comparePosition hr y] then
          some (⟨j,s.roleRow,x,y,hl,hr⟩ : PhysicalPair635) else none) = _
    have physOK : eligible [comparePosition hl x,comparePosition hr y] = true := verified.2 ▸ ok
    simp [find,head.1,sites,verified.2,rel,physOK,x,y]

private theorem written_shape_unique635 {f : Source2} {a : WrittenArg} {x y : Shape}
    (h : WrittenShape f a x) (g : WrittenShape f a y) : x = y := by
  cases h <;> cases g <;> rfl

theorem physical_recovery_from_bytes635 {bytes : ByteArray} {q : Nat} {c : Report635}
    {w : Wire635} (checked : check635 bytes q c w = true)
    {f : Source2} {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (raw : RawAuthored635 f p x l r) (j : Nat)
    (pair : PhysicalPair635) :
    recoverPhysical635 f w j = some pair ↔ AuthPhysical635 f l r j pair := by
  have sing := written_decoder635 can raw
  have ok : (decodeTrial bytes >>= fun f => run635 f q) = some (c,w) :=
    of_decide_eq_true checked
  have ran : run635 f q = some (c,w) := by simpa [sing] using ok
  obtain ⟨_,p',x',l',r',auth,_,inputs,tape⟩ := replay_recovers_written635 ran
  have e1 : l' = l := written_shape_unique635 auth.2.2.2.2.2.1 raw.2.2.2.2.2.1
  have e2 : r' = r := written_shape_unique635 auth.2.2.2.2.2.2.1 raw.2.2.2.2.2.2.1
  subst l'
  subst r'
  exact physical_recovery_exact635 inputs tape j pair

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
