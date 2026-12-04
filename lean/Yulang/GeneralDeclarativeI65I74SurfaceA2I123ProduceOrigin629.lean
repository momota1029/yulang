import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Produce629

set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

private theorem false_bool {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

theorem actual_producer_has_origin {f : Source} {p : ProjectionAt} {b : GroundRelease}
    (h : produce f p = some b) :
    ∃ x, ProducerWritten f p x ∧ ExactRelease f x b := by
  have original := h
  unfold produce at h
  cases hsrc : f.producer.receiver with
  | bound => simp only [hsrc] at h; contradiction
  | singleton seed tag =>
    simp only [hsrc] at h
    obtain ⟨⟨j,t⟩,en,h⟩ := Option.bind_eq_some_iff.mp h
    by_cases et : tag = t
    · simp only [et,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
      obtain ⟨i,win,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨row,hd,h⟩ := Option.bind_eq_some_iff.mp h
      cases row <;> try contradiction
      case impl d =>
        cases head : d.head <;> simp only [head] at h
        case named => contradiction
        case listVar a =>
          obtain ⟨⟨ri,r⟩,hr,h⟩ := Option.bind_eq_some_iff.mp h
          cases cs : d.scopes with
          | nil => simp [cs] at h
          | cons w rest =>
            cases rest with
            | nil => simp [cs] at h
            | cons z rest =>
              cases rest with
              | cons _ _ => simp [cs] at h
              | nil =>
                simp only [cs] at h
                obtain ⟨⟨m,wr⟩,wm,h⟩ := Option.bind_eq_some_iff.mp h
                obtain ⟨⟨n,zr⟩,zn,h⟩ := Option.bind_eq_some_iff.mp h
                cases outputs : d.outputs with
                | nil => simp [outputs] at h
                | cons x tail =>
                  obtain ⟨o,x⟩ := x
                  cases x with
                  | project _ _ => simp [outputs] at h
                  | ordinary rhs =>
                    simp only [outputs] at h
                    cases body : d.body with
                    | none => simp [body] at h
                    | some pair =>
                      obtain ⟨method,expr⟩ := pair
                      cases expr with
                      | string => simp [body] at h
                      | ctor nm tg =>
                        simp only [body] at h
                        have tests : w.binder = a ∧ z.binder = a ∧ r.returns = o ∧
                            r.method = method ∧ r.defaultBody = none := by
                          by_cases bad : (w.binder != a || z.binder != a || r.returns != o ||
                              r.method != method || r.defaultBody.isSome) = true
                          · simp only [bad,ite_true] at h
                            contradiction
                          · simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,and_assoc] using false_bool bad
                        obtain ⟨wb,zb,ro,rm,rd⟩ := tests
                        simp only [wb,zb,ro,rm,rd,bne_self_eq_false,Option.isSome_none,
                          Bool.or_self,Bool.false_eq_true,ite_false] at h
                        obtain ⟨lc,lcRun,h⟩ := Option.bind_eq_some_iff.mp h
                        obtain ⟨rc,rcRun,h⟩ := Option.bind_eq_some_iff.mp h
                        let wl : Clause := ⟨a,w.role,m,wr⟩
                        let wz : Clause := ⟨a,z.role,n,zr⟩
                        let env := assign wl lc.ty.nominal ++ assign wz rc.ty.nominal
                        have checks : valueOf env wr = some lc.ty.nominal ∧
                            valueOf env zr = some rc.ty.nominal ∧ valueOf env rhs = some nm := by
                          by_cases bad : (valueOf env wr != some lc.ty.nominal ||
                              valueOf env zr != some rc.ty.nominal || valueOf env rhs != some nm) = true
                          · simp only [env,wl,wz] at bad
                            simp only [bad,ite_true] at h
                            contradiction
                          · simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,and_assoc] using false_bool bad
                        have e1 := checks.1
                        have e2 := checks.2.1
                        have e3 := checks.2.2
                        dsimp only [env,wl,wz] at e1 e2 e3
                        simp only [e1,e2,e3,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,ite_false] at h
                        obtain ⟨⟨idx,ot⟩,out,h⟩ := Option.bind_eq_some_iff.mp h
                        by_cases tagEq : tg = ot
                        · simp only [tagEq,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
                          obtain ⟨lo,lh,lex⟩ := actual_child_has_authored_origin lcRun
                          obtain ⟨rr,rh,rex⟩ := actual_child_has_authored_origin rcRun
                          have lFields := Prod.mk.inj (Option.some.inj (lh.1.symm.trans wm))
                          have rFields := Prod.mk.inj (Option.some.inj (rh.1.symm.trans zn))
                          have ll := lex.2.2.2.2.1
                          have rl := rex.2.2.2.2.1
                          have lSlot := lex.2.2.2.1
                          have rSlot := rex.2.2.2.1
                          have lHold := lex.2.1
                          have rHold := rex.2.1
                          let x (q : Option Reservation) : ProducerOrigin :=
                            ⟨seed,t,j,i,d,ri,r,a,w,z,lo,rr,o,rhs,nm,ot,idx,q⟩
                          have envOk : ∃ e, Reads e lo.expectation lo.ty.nominal ∧
                              Reads e rr.expectation rr.ty.nominal ∧ Reads e rhs nm ∧
                                (∀ v,e v ≠ none → lo.expectation = .outVar v ∨ rr.expectation = .outVar v) := by
                            rw [lFields.2,rFields.2,←ll,←rl]
                            exact (authored_two_children_output_iff_produced wl wz lc.ty.nominal
                              rc.ty.nominal rhs nm).mpr checks
                          have source (q : Option Reservation) (pj : ProducerProjectionWritten f p (x q)) :
                              ProducerWritten f p (x q) := by
                            refine ⟨?_,(enum_lookup_iff f seed t j).mp en,
                              (selected_iff f (.root f.producer.method) i).mp win,hd,head,
                              (role_lookup_iff f d.role ri r).mp hr,cs,wb,zb,ro,rd,?_,lh,rh,envOk,
                              (enum_lookup_iff f nm ot idx).mp out,pj⟩
                            · simpa [x,et] using hsrc
                            · simpa [x,rm,tagEq] using body
                          have finishes (q : Option Reservation)
                              (pj : ProducerProjectionWritten f p (x q)) :
                              ∃ x, ProducerWritten f p x ∧ ExactRelease f x b := by
                            have orig := source q pj
                            obtain ⟨other,run,ex⟩ := authored_producer_replays orig
                            have eq := Option.some.inj (original.symm.trans run)
                            exact ⟨x q,orig,eq ▸ ex⟩
                          by_cases owner : p.owner = i
                          · simp only [owner,beq_self_eq_true,ite_true] at h
                            cases tail with
                            | nil => simp at h
                            | cons py rest =>
                              obtain ⟨po,ty⟩ := py
                              cases rest with
                              | cons _ _ => simp at h
                              | nil =>
                                cases ty with
                                | ordinary _ => simp at h
                                | project pb pm =>
                                  simp only at h
                                  let gate := ((po,pb,pm,p.outputOrdinal) !=
                                    (p.output,p.binder,p.member,1) || po == o ||
                                    r.types != [(o, none),(po,none)])
                                  have ok : gate = false := by
                                    by_cases fail : gate = true
                                    · dsimp only [gate] at fail
                                      simp only [fail,ite_true,Option.bind_none] at h
                                      contradiction
                                    · exact false_bool fail
                                  have fields : (po,pb,pm,p.outputOrdinal) =
                                    (p.output,p.binder,p.member,1) ∧ po ≠ o ∧
                                    r.types = [(o,none),(po,none)] := by
                                    simpa only [gate,Bool.or_eq_false_iff,bne_eq_false_iff_eq,
                                      beq_eq_false_iff_ne,and_assoc] using ok
                                  dsimp only [gate] at ok
                                  simp only [ok,Bool.false_eq_true,ite_false] at h
                                  obtain ⟨q,qrun,h⟩ := Option.bind_eq_some_iff.mp h
                                  have qex := (reservation_iff f p d q).mp qrun
                                  have many := fields.1
                                  simp only [Prod.mk.injEq] at many
                                  obtain ⟨oe,be,me,ord⟩ := many
                                  have aux (which : (q.whereOrdinal = 0 ∧ lo.slot = p.member ∧
                                      q.holder = lo.holder) ∨ (q.whereOrdinal = 1 ∧
                                        rr.slot = p.member ∧ q.holder = rr.holder)) :
                                      ProducerProjectionWritten f p (x (some q)) := by
                                    refine ⟨owner,ord,?_,?_,?_,qex,which⟩
                                    · simpa [oe] using fields.2.1
                                    · simpa [oe,be,me] using outputs
                                    · simpa [oe] using fields.2.2
                                  cases ordq : q.whereOrdinal with
                                  | zero =>
                                    have qz : q.whereOrdinal = 0 := ordq
                                    simp only [ordq,Option.bind_eq_bind,Option.bind_some] at h
                                    have good : lc.slot = p.member ∧ lc.holder = q.holder := by
                                      by_cases bad : (lc.slot != p.member || lc.holder != q.holder) = true
                                      · simp only [bad,ite_true,Option.bind_none] at h
                                        contradiction
                                      · simpa only [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using false_bool bad
                                    exact finishes (some q) (aux (Or.inl ⟨qz,
                                      lSlot.symm.trans good.1,good.2.symm.trans lHold⟩))
                                  | succ k =>
                                    cases k with
                                    | zero =>
                                      have qo : q.whereOrdinal = 1 := ordq
                                      simp only [ordq,Option.bind_eq_bind,Option.bind_some] at h
                                      have good : rc.slot = p.member ∧ rc.holder = q.holder := by
                                        by_cases bad : (rc.slot != p.member || rc.holder != q.holder) = true
                                        · simp only [bad,ite_true,Option.bind_none] at h
                                          contradiction
                                        · simpa only [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using false_bool bad
                                      exact finishes (some q) (aux (Or.inr ⟨qo,
                                        rSlot.symm.trans good.1,good.2.symm.trans rHold⟩))
                                    | succ k => simp [ordq] at h
                          · have no : (p.owner == i) = false := beq_false_of_ne owner
                            simp only [no,Bool.false_eq_true,ite_false] at h
                            by_cases good : (tail.isEmpty && r.types == [(o,none)]) = true
                            · have ⟨et,rt⟩ : tail = [] ∧ r.types = [(o,none)] := by simpa using good
                              exact finishes none ⟨owner,by simpa [et] using outputs,rt⟩
                            · have hn := false_bool good
                              simp [hn] at h
                        · simp [tagEq] at h
    · simp [et] at h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
