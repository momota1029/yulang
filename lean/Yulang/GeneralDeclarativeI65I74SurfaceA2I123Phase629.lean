import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Demand629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

def writtenReturns (f : Source) (i : Issuer) (ds : List (Seat × Inspection)) : List I121.Return :=
  (ds.flatMap fun z => z.2.points).filterMap (I121.writtenReturn (recView f) i)

private theorem filtered_inspections {f : Source} {p : ProjectionAt}
    (i : Issuer) (z : Seat × Inspection) (h : DemandWritten f p z.1 z.2) :
    (z.2.points.filterMap (I121.writtenReturn (recView f) i)).isEmpty =
       z.2.reservation.isNone := by
  obtain ⟨d,ri,r,a,_,_,_,_,shape⟩ := h
  rcases shape with ⟨_,_,_,zr,eq⟩ | ⟨w,q,_,_,_,_,_,_,_,zr,eq⟩
  · simp [eq,zr,I121.writtenReturn,writtenRoot]
  · simp [eq,zr,I121.writtenReturn,writtenRoot,writtenItem]

private theorem empty_append {A : Type} (l r : List A) :
    (l++r).isEmpty = (l.isEmpty && r.isEmpty) := by cases l <;> rfl

theorem written_returns_empty_iff (f : Source) (p : ProjectionAt) (i : Issuer)
    (ds : List (Seat × Inspection)) (h : ∀ z ∈ ds,DemandWritten f p z.1 z.2) :
    (writtenReturns f i ds).isEmpty =
      ((ds.map Prod.snd).filterMap Inspection.reservation).isEmpty := by
  induction ds with
  | nil => rfl
  | cons z zs ih =>
    have q := filtered_inspections i z (h z List.mem_cons_self)
    have tl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [writtenReturns,List.flatMap_cons,List.filterMap_append,empty_append,
      List.map_cons,List.filterMap_cons]
    rw [q,show ((List.filterMap (I121.writtenReturn (recView f) i)
        (List.flatMap (fun z => z.snd.points) zs))).isEmpty =
          ((List.map Prod.snd zs).filterMap Inspection.reservation).isEmpty from tl]
    cases e : z.2.reservation <;> rfl

private theorem only_none {A B : Type} (l : List A) (fn : A → Option B)
    (h : ∀ z ∈ l,fn z = none) : l.filterMap fn = [] :=
  List.filterMap_eq_nil_iff.mpr h

private theorem unique_concrete_reservation (z : Seat × Inspection) (q : Reservation)
    (ds : List (Seat × Inspection)) (sort : ds.Pairwise (fun a b => a.1.owner < b.1.owner))
    (inD : z ∈ ds) (owned : z.2.reservation = some q)
    (only : ∀ v ∈ ds,v.2.reservation ≠ none → v = z) :
    ((ds.map Prod.snd).filterMap Inspection.reservation) = [q] := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    have pair := List.pairwise_cons.mp sort
    cases hx : x.2.reservation with
    | none =>
      have neq : z ≠ x := by intro h; rw [h,hx] at owned; contradiction
      have mem := (List.mem_cons.mp inD).resolve_left neq
      simpa [hx] using ih pair.2 mem (fun v hv => only v (List.mem_cons_of_mem _ hv))
    | some r =>
      have eq : x = z := only x List.mem_cons_self (by simp [hx])
      subst x
      have no : ∀ a ∈ xs,a.2.reservation = none := by
        intro a ha
        apply Classical.byContradiction
        intro hn
        have eq := only a (List.mem_cons_of_mem _ ha) hn
        subst a
        exact (Nat.lt_irrefl _ (pair.1 _ ha))
      have e : (xs.map Prod.snd).filterMap Inspection.reservation = [] := by
        apply only_none
        intro a ha
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
        exact no _ hk
      simp [owned,e]

def phaseRun (f : Source) (b : GroundRelease) (vs : List Inspection)
    (rs : List I121.Return) : Option (I121.Outcome × Option Reservation) :=
  if rs.isEmpty then do
    if b.projection.isNone then none else
      let k ← selected (tape f (.root f.consumer.method))
      some (.kept k,none)
  else do
    if b.projection.isSome then none else
      let res ← unique (vs.filterMap Inspection.reservation)
      some (.rejectedK2,some res)

theorem authored_phase_order (f : Source) (x : SourceEvidence) (b : GroundRelease)
    (h : DemandsWritten f x.projection x.demands) (pr : b.projection = x.producer.projected)
    (c : I121.Outcome) (phase : PhaseWritten f x c) (i : Issuer) :
    phaseRun f b (x.demands.map Prod.snd) (writtenReturns f i x.demands) =
      some (c,x.blocked) := by
  have test := written_returns_empty_iff f x.projection i x.demands (fun z m => (h.2.1 z m).2.2)
  cases c with
  | kept k =>
    obtain ⟨⟨r,yes⟩,none,wins,blk⟩ := phase
    have sel := (selected_iff f (.root f.consumer.method) k).mpr wins
    have emp : ((x.demands.map Prod.snd).filterMap Inspection.reservation) = [] := by
      apply only_none
      intro v hv
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp hv
      exact none z m
    simp [phaseRun,test,emp,pr,yes,sel,blk]
  | rejectedK2 =>
    obtain ⟨none,r,z,inz,path,one,blk⟩ := phase
    have v := unique_concrete_reservation z r x.demands h.1 inz path one
    simp [phaseRun,test,v,pr,none,unique,blk]

theorem actual_phase_recovers_source (f : Source) (x : SourceEvidence) (b : GroundRelease)
    (h : DemandsWritten f x.projection x.demands) (pr : b.projection = x.producer.projected)
    (c : I121.Outcome) (i : Issuer)
    (run : phaseRun f b (x.demands.map Prod.snd) (writtenReturns f i x.demands) =
      some (c,x.blocked)) :
    PhaseWritten f x c := by
  have test := written_returns_empty_iff f x.projection i x.demands (fun z m => (h.2.1 z m).2.2)
  unfold phaseRun at run
  cases wp : x.producer.projected with
  | none =>
    by_cases zero : (writtenReturns f i x.demands).isEmpty = true
    · simp [pr,wp,zero] at run
    · simp only [pr,wp,zero,ite_false,Option.isSome_none,Bool.false_eq_true] at run
      obtain ⟨r,hq,out⟩ := Option.bind_eq_some_iff.mp run
      have eq := Option.some.inj out
      obtain ⟨ec,eb⟩ := Prod.mk.inj eq
      subst c
      have one : ((x.demands.map Prod.snd).filterMap Inspection.reservation) = [r] := by
        cases h : ((x.demands.map Prod.snd).filterMap Inspection.reservation) with
        | nil => simp [h,unique] at hq
        | cons a tl =>
          cases tl with
          | nil => have er : a = r := by simpa [h,unique] using hq
                   simp [er]
          | cons _ _ => simp [h,unique] at hq
      rw [List.filterMap_map] at one
      obtain ⟨front,z,after,ds,hf,hz,ha⟩ := List.filterMap_eq_cons_iff.mp one
      have mem : z ∈ x.demands := by simp [ds]
      refine ⟨wp,r,z,mem,hz,?_,eb.symm⟩
      intro v hv hn
      rw [ds,List.mem_append,List.mem_cons] at hv
      rcases hv with ha' | hv' | hv'
      · exact False.elim (hn (hf v ha'))
      · exact hv'
      · have tailNone := List.filterMap_eq_nil_iff.mp ha v hv'
        exact False.elim (hn tailNone)
  | some r =>
    by_cases zero : (writtenReturns f i x.demands).isEmpty = true
    · simp only [pr,wp,zero,ite_true,Option.isNone_some,Bool.false_eq_true,ite_false] at run
      obtain ⟨k,hk,out⟩ := Option.bind_eq_some_iff.mp run
      have eq := Option.some.inj out
      obtain ⟨ec,eb⟩ := Prod.mk.inj eq
      subst c
      have all : ((x.demands.map Prod.snd).filterMap Inspection.reservation).isEmpty = true :=
        test.symm.trans zero
      have ni := List.filterMap_eq_nil_iff.mp (List.isEmpty_iff.mp all)
      refine ⟨⟨r,wp⟩,?_,(selected_iff f (.root f.consumer.method) k).mp hk,eb.symm⟩
      intro z hm
      exact ni z.2 (List.mem_map.mpr ⟨z,hm,rfl⟩)
    · simp [pr,wp,zero] at run

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
