import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Metadata631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
set_option linter.unusedSimpArgs false
open SurfaceA1Goal570 (receiverType itemType returned)

def hits (f : Source) : List Seat := (tape f (.root f.consumer.method)).filter Seat.hit

theorem hits_have_head (f : Source) (s : Seat) (h : s ∈ hits f) :
    HeadHit f (.root f.consumer.method) s.owner := by
  have h' := List.mem_filter.mp h
  exact (headHit_iff f _ _).mpr ⟨s,(tape_exact f _).2.1 s h'.1,h'.2,rfl⟩

theorem head_has_hit (f : Source) (i : Nat) (h : HeadHit f (.root f.consumer.method) i) :
    ∃ s,s ∈ hits f ∧ s.owner = i := by
  obtain ⟨s,hs,hit,owner⟩ := (headHit_iff f _ _).mp h
  exact ⟨s,List.mem_filter.mpr ⟨(tape_exact f _).2.2 s hs,hit⟩,owner⟩

theorem hits_strict (f : Source) : (hits f).Pairwise (fun a b => a.owner < b.owner) :=
  (tape_exact f _).1.sublist (List.filter_sublist)

theorem root_in_capture_has_no_return (f : Source) (i : Issuer) (d : Impl629)
    (s round : Nat) : I121.returnAt (exactGraph f round) i (writtenRoot f s d) = none := by
  have nr : (4 * f.decls.length == 4 * (f.decls.length + 2) + 2) = false :=
    beq_false_of_ne (by omega)
  have nl : (4 * (f.decls.length + 1 + 1) + 2 == 4 * f.decls.length) = false :=
    beq_false_of_ne (by omega)
  simp [I121.returnAt,exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge,
    writtenRoot,List.find?,recView,Source.recRow,Source.consumerRow,
    I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,receiverType,returned,nr,nl]

theorem written_where_has_return (f : Source) (i : Issuer) (s k round : Nat) (a : Site) (r : String) :
    ∃ ret, I121.returnAt (exactGraph f round) i (writtenItem f s k a r) = some ret := by
  have nr : (4 * f.decls.length == 4 * (f.decls.length + 2) + 2) = false :=
    beq_false_of_ne (by omega)
  have nl : (4 * (f.decls.length + 1 + 1) + 2 == 4 * f.decls.length) = false :=
    beq_false_of_ne (by omega)
  simp [I121.returnAt,exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge,
    writtenItem,List.find?,recView,Source.recRow,Source.consumerRow,
    I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,receiverType,returned,nr,nl]

theorem points_has_return_iff {f : Source} {p : ProjectionAt} {s : Seat}
    (round : Nat) (i : Issuer) (hit : HeadHit f (.root f.consumer.method) s.owner)
    (adm : AdmittedAt f p s.owner) :
    (∃ pt ret,pt ∈ inputPoints f (exactGraph f round) s ∧
      I121.returnAt (exactGraph f round) i pt = some ret) ↔ Reaches f p s.owner := by
  obtain ⟨d,ri,r,decl,role,_,shape⟩ := adm
  have rootNone := root_in_capture_has_no_return f i d s.owner round
  rcases shape with safe | reach
  · have no := safe_ne_reached (p := p) decl safe
    obtain ⟨d',hd,_,_,a,_,_,head⟩ := hit
    have eq := Decl629.impl.inj (Option.some.inj (hd.symm.trans decl))
    subst d'
    constructor
    · rintro ⟨pt,ret,hm,ev⟩
      have hpt : pt = writtenRoot f s.owner d := by
        simpa [inputPoints,decl,head,safe.1] using hm
      subst pt
      rw [rootNone] at ev
      contradiction
    · exact fun yes => False.elim (no yes)
  · have yes : Reaches f p s.owner := ⟨hit,d,ri,r,decl,role,reach⟩
    refine ⟨fun _ => yes,fun _ => ?_⟩
    obtain ⟨_,_,_,_,w,_,sc,bind,holder⟩ := reach
    let pt := writtenItem f s.owner 0 (scopeSite f s.owner d 0 w) w.role
    obtain ⟨ret,hr⟩ := written_where_has_return f i s.owner 0 round (scopeSite f s.owner d 0 w) w.role
    exact ⟨pt,ret,by simp [pt,inputPoints,decl,holder.1,sc,bind,List.zipIdx,
      exactGraph,writtenItem,I121.expectedGraph,recView,Source.recRow,Source.consumerRow,
      I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow],hr⟩

theorem early_return_exists_iff {f : Source} {p : ProjectionAt} (r : Nat) (i : Issuer)
    (cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j) :
    (early f (exactGraph f r) i).returns ≠ [] ↔ ∃ j,Reaches f p j := by
  let E := early f (exactGraph f r) i
  have shape : E.returns =
      ((hits f).flatMap (inputPoints f (exactGraph f r))).filterMap
        (I121.returnAt (exactGraph f r) i) := rfl
  change E.returns ≠ [] ↔ _
  constructor
  · intro h
    cases hr : E.returns with
    | nil => exact False.elim (h hr)
    | cons v vs =>
      have hv : v ∈ E.returns := by simp [hr]
      rw [shape] at hv
      obtain ⟨pt,ptm,ev⟩ := List.mem_filterMap.mp hv
      obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp ptm
      have hit := hits_have_head f s hs
      exact ⟨s.owner,(points_has_return_iff r i hit (cover _ hit)).mp ⟨pt,v,hm,ev⟩⟩
  · rintro ⟨j,reach⟩ hn
    obtain ⟨s,hs,owner⟩ := head_has_hit f j reach.1
    have hit := hits_have_head f s hs
    have yes : Reaches f p s.owner := owner ▸ reach
    obtain ⟨pt,v,hm,ev⟩ := (points_has_return_iff r i hit (cover _ hit)).mpr yes
    have hv : v ∈ E.returns := by
      rw [shape]
      exact List.mem_filterMap.mpr ⟨pt,List.mem_flatMap.mpr ⟨s,hs,hm⟩,ev⟩
    rw [hn] at hv
    exact List.not_mem_nil hv

theorem hits_single_iff {f : Source} {k : Nat} :
    (∃ s,hits f = [s] ∧ s.owner = k) ↔ SoleHead f (.root f.consumer.method) k := by
  constructor
  · rintro ⟨s,eq,owner⟩
    have hm : s ∈ hits f := by simp [eq]
    refine ⟨owner ▸ hits_have_head f s hm,?_⟩
    intro j hj
    obtain ⟨u,hu,hown⟩ := head_has_hit f j hj
    have eq' : u = s := by simpa [eq] using hu
    simpa [eq',owner] using hown.symm
  · rintro ⟨hit,all⟩
    obtain ⟨s,hs,owner⟩ := head_has_hit f k hit
    have cmp := (soleHead_iff f _ _).mp ⟨hit,all⟩
    have sel := (selected_iff f (.root f.consumer.method) k).mpr cmp
    cases hs' : hits f with
    | nil => simp [hs'] at hs
    | cons u us =>
      cases us with
      | nil =>
        have eq : s = u := by simpa [hs'] using hs
        exact ⟨u,rfl,(congrArg Seat.owner eq).symm.trans owner⟩
      | cons v vs =>
        change (match hits f with | [j] => some j.owner | _ => none) = some k at sel
        rw [hs'] at sel
        contradiction

/-- The ordinary decision exactly matches the independent authored outcome,
including a genuine ambiguity when no reached where produces a return. -/
theorem earlyDecision_iff {f : Source} {p : ProjectionAt} (r : Nat) (i : Issuer)
    (cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j)
    (c : Result) :
    earlyDecision (early f (exactGraph f r) i) = some c ↔ ResultWritten f p c := by
  let e := early f (exactGraph f r) i
  have hh : e.candidates.filter Seat.hit = hits f := rfl
  have ret := early_return_exists_iff r i cover
  change e.returns ≠ [] ↔ _ at ret
  change earlyDecision e = some c ↔ _
  by_cases eny : e.returns = []
  · have no : ∀ j, ¬ Reaches f p j := fun j h => (ret.mpr ⟨j,h⟩) eny
    simp only [earlyDecision,eny,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false,hh]
    cases hi : hits f with
    | nil =>
      have none (j : Nat) : ¬ HeadHit f (.root f.consumer.method) j := by
        intro hj
        obtain ⟨s,hs,_⟩ := head_has_hit f j hj
        simp [hi] at hs
      cases c <;> simp_all [ResultWritten,SoleHead]
    | cons a as =>
      cases as with
      | nil =>
        have only : SoleHead f (.root f.consumer.method) a.owner :=
          (hits_single_iff (f := f) (k := a.owner)).mp ⟨a,hi,rfl⟩
        have hsolo (j : Nat) : SoleHead f (.root f.consumer.method) j ↔ a.owner = j := by
          constructor
          · intro hs
            obtain ⟨v,ev,eq⟩ := (hits_single_iff (f := f)).mpr hs
            have hv := List.cons.inj (hi.symm.trans ev)
            exact hv.1 ▸ eq
          · rintro rfl
            exact only
        cases c with
        | rejectedK2 => simp [ResultWritten,no]
        | kept j => simp [ResultWritten,no,hsolo]
        | ambiguous =>
          constructor
          · intro bad
            have x : Result.kept a.owner = .ambiguous := Option.some.inj bad
            contradiction
          · rintro ⟨_,u,v,une,hu,hv⟩
            exact False.elim (une ((only.2 _ hu).trans (only.2 _ hv).symm))
      | cons b bs =>
        have ma : a ∈ hits f := by simp [hi]
        have mb : b ∈ hits f := by simp [hi]
        have hlt : a.owner < b.owner := by
          have h := hits_strict f
          rw [hi,List.pairwise_cons] at h
          exact h.1 _ (by simp)
        cases c with
        | rejectedK2 => simp [ResultWritten,no]
        | ambiguous =>
          exact ⟨fun _ => ⟨no,a.owner,b.owner,(show a.owner ≠ b.owner by omega),hits_have_head f _ ma,
            hits_have_head f _ mb⟩,fun _ => rfl⟩
        | kept j =>
          constructor
          · intro bad
            have x : Result.ambiguous = .kept j := Option.some.inj bad
            contradiction
          · rintro ⟨_,one⟩
            exact False.elim (((show a.owner ≠ b.owner by omega))
              ((one.2 _ (hits_have_head f _ ma)).trans (one.2 _ (hits_have_head f _ mb)).symm))
  · have yes := ret.mp eny
    have nb : e.returns.isEmpty = false := by cases he : e.returns <;> simp_all
    simp only [earlyDecision,nb,Bool.not_false,ite_true]
    cases c with
    | rejectedK2 => simp [ResultWritten,yes]
    | kept j => simp [ResultWritten,show ¬ ∀ j, ¬ Reaches f p j from fun h =>
        let ⟨k,hk⟩ := yes; h k hk]
    | ambiguous => simp [ResultWritten,show ¬ ∀ j, ¬ Reaches f p j from fun h =>
        let ⟨k,hk⟩ := yes; h k hk]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
