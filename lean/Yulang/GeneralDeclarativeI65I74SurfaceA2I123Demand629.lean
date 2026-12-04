import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Defaults629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Projection629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Graph629

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open SurfaceA1Goal570 (receiverType itemType returned)

theorem demand_read_iff (f : Source) (p : ProjectionAt) (s : Seat) (v : Inspection) (round : Nat) :
    inspect f p (exactGraph f round) s = some v ↔ DemandWritten f p s v := by
  constructor
  · intro h
    unfold inspect at h
    obtain ⟨row,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases row <;> try contradiction
    case impl d =>
      cases head : d.head <;> simp only [head] at h
      case named n => contradiction
      case listVar a =>
        obtain ⟨⟨ri,r⟩,role,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨body,hb,h⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨d,ri,r,a,hr,head,(role_lookup_iff f d.role ri r).mp role,?_⟩
        let ok := d.scopes.isEmpty && d.outputs.isEmpty && r.types.isEmpty
        cases test : ok
        · have not : (d.scopes.isEmpty && d.outputs.isEmpty && r.types.isEmpty) = false := test
          simp only [not,Bool.false_eq_true,ite_false] at h
          cases scope : d.scopes with
          | nil => simp [scope] at h
          | cons w tail =>
            cases tail with
            | cons z rest => simp [scope] at h
            | nil =>
              cases out : d.outputs with
              | nil => simp [scope,out] at h
              | cons pr es =>
                obtain ⟨o,rhs⟩ := pr
                cases es with
                | cons _ _ => simp [scope,out] at h
                | nil =>
                  cases rhs with
                  | ordinary _ => simp [scope,out] at h
                  | project pv pm =>
                    simp only [scope,out] at h
                    by_cases eq : p = ⟨s.owner,0,o,pv,pm⟩
                    · by_cases binder : w.binder = a
                      · by_cases types : r.types = [(o,none)]
                        · simp only [eq,binder,types,bne_self_eq_false,Bool.or_self,
                            Bool.false_eq_true,ite_false] at h
                          obtain ⟨q,hq,hqv⟩ := Option.bind_eq_some_iff.mp h
                          have hv := Option.some.inj hqv
                          subst v
                          have res : reserve f p d = some q := by simpa only [eq] using hq
                          exact ⟨(effective_body_iff f s.owner ri r d body).mp hb,
                            Or.inr ⟨w,q,rfl,binder,by simpa [eq] using out,
                              by simpa [eq] using types,congrArg ProjectionAt.owner eq,
                              congrArg ProjectionAt.outputOrdinal eq,
                              (reservation_iff f p d q).mp res,rfl,by
                                simp [writtenRoot,writtenItem,exactGraph,I121.expectedGraph,
                                  recView,Source.recRow,Source.consumerRow,I121.Document.recRow,
                                  I121.Document.consumerRow,I121.Document.producerRow]⟩⟩
                        · simp [eq,binder,types] at h
                      · simp [eq,binder] at h
                    · simp [eq] at h
        · have yes : (d.scopes.isEmpty && d.outputs.isEmpty && r.types.isEmpty) = true := test
          have lists : d.scopes = [] ∧ d.outputs = [] ∧ r.types = [] := by simpa [and_assoc] using yes
          simp only [yes,ite_true,Option.some.injEq] at h
          subst v
          exact ⟨(effective_body_iff f s.owner ri r d body).mp hb,
            Or.inl ⟨lists.1,lists.2.1,lists.2.2,rfl,rfl⟩⟩
  · rintro ⟨d,ri,r,a,row,head,role,body,shape⟩
    have rf := (role_lookup_iff f d.role ri r).mpr role
    have bd := (effective_body_iff f s.owner ri r d v.body).mpr body
    cases v with
    | mk points bod reserved =>
      dsimp only at bd
      rcases shape with ⟨ss,oo,tt,z,h⟩ | ⟨w,q,ss,wb,oo,tt,own,ord,res,z,h⟩
      · dsimp only at z h
        subst points reserved
        simp [inspect,row,head,rf,bd,ss,oo,tt,writtenRoot]
      · dsimp only at z h
        subst points reserved
        have eq : p = ⟨s.owner,0,p.output,p.binder,p.member⟩ := by
          cases p
          simp_all
        have rv := (reservation_iff f p d q).mpr res
        unfold inspect
        simp [row,head,rf,bd,ss,oo,tt,wb,←eq,rv,writtenRoot,writtenItem,
          exactGraph,I121.expectedGraph,recView,Source.recRow,Source.consumerRow,
          I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow]

private theorem strict_seats_ext (as bs : List Seat)
    (a : as.Pairwise (fun x y => x.owner < y.owner))
    (b : bs.Pairwise (fun x y => x.owner < y.owner))
    (mem : ∀ s, s ∈ as ↔ s ∈ bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons s ss => have o := (mem s).mpr (List.mem_cons_self); contradiction
  | cons s ss ih =>
    cases bs with
    | nil => have o := (mem s).mp (List.mem_cons_self); contradiction
    | cons t ts =>
      have a' := List.pairwise_cons.mp a
      have b' := List.pairwise_cons.mp b
      have st : s ∈ t::ts := (mem s).mp List.mem_cons_self
      have ts' : t ∈ s::ss := (mem t).mpr List.mem_cons_self
      have eq : s = t := by
        apply Classical.byContradiction
        intro ne
        have h := b'.1 _ (Or.resolve_left (List.mem_cons.mp st) ne)
        have k := a'.1 _ (Or.resolve_left (List.mem_cons.mp ts') (Ne.symm ne))
        omega
      subst t
      congr 1
      refine ih _ a'.2 b'.2 fun u => ⟨?_,?_⟩
      · intro hu
        have ne : u ≠ s := by intro h; subst u; exact (Nat.lt_irrefl _ (a'.1 _ hu))
        exact Or.resolve_left (List.mem_cons.mp ((mem u).mp (List.mem_cons_of_mem _ hu))) ne
      · intro hu
        have ne : u ≠ s := by intro h; subst u; exact (Nat.lt_irrefl _ (b'.1 _ hu))
        exact Or.resolve_left (List.mem_cons.mp ((mem u).mpr (List.mem_cons_of_mem _ hu))) ne

private theorem authored_seats_are_all_hits {f : Source} {p : ProjectionAt}
    {ds : List (Seat × Inspection)} (h : DemandsWritten f p ds) :
    ds.map Prod.fst = (tape f (.root f.consumer.method)).filter Seat.hit := by
  have t := tape_exact f (.root f.consumer.method)
  refine strict_seats_ext _ _ ?_ (t.1.filter _) fun s => ?_
  · simpa only [List.pairwise_map] using h.1
  · rw [List.mem_filter]
    constructor
    · intro mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact ⟨t.2.2 _ (h.2.1 a ha).1,(h.2.1 a ha).2.1⟩
    · rintro ⟨d,hit⟩
      obtain ⟨v,mem⟩ := h.2.2 s (t.2.1 _ d) hit
      exact List.mem_map.mpr ⟨(s,v),mem,rfl⟩

private theorem map_reads (f : Source) (p : ProjectionAt) (round : Nat)
    (xs : List (Seat × Inspection))
    (h : ∀ a ∈ xs, DemandWritten f p a.1 a.2) :
    (xs.map Prod.fst).mapM (inspect f p (exactGraph f round)) = some (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := (demand_read_iff f p x.1 x.2 round).mpr (h x List.mem_cons_self)
    have tl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [List.mapM_cons,hd,tl]

theorem written_demands_replay (f : Source) (p : ProjectionAt) (round : Nat)
    (ds : List (Seat × Inspection)) (h : DemandsWritten f p ds) :
    ((tape f (.root f.consumer.method)).filter Seat.hit).mapM
        (inspect f p (exactGraph f round)) = some (ds.map Prod.snd) := by
  rw [← authored_seats_are_all_hits h]
  exact map_reads f p round ds (fun a ha => (h.2.1 a ha).2.2)

private theorem zip_demands {f : Source} {p : ProjectionAt} {round : Nat}
    {ss : List Seat} {vs : List Inspection}
    (run : ss.mapM (inspect f p (exactGraph f round)) = some vs) :
    ∃ ls : List (Seat × Inspection), ls.map Prod.fst = ss ∧ ls.map Prod.snd = vs ∧
       ∀ z ∈ ls,DemandWritten f p z.1 z.2 := by
  induction ss generalizing vs with
  | nil =>
    simp [List.mapM_nil] at run
    subst vs
    exact ⟨[],rfl,rfl,by simp⟩
  | cons s ss ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨v,hv,zs,hzs,h⟩ := run
    have eq : v::zs = vs := Option.some.inj h
    subst vs
    obtain ⟨ls,a,b,d⟩ := ih hzs
    refine ⟨(s,v)::ls,by simp [a],by simp [b],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact (demand_read_iff f p s v round).mp hv
    · exact d _ mem

theorem executed_demands_are_authored {f : Source} {p : ProjectionAt} {round : Nat}
    {vs : List Inspection}
    (run : ((tape f (.root f.consumer.method)).filter Seat.hit).mapM
       (inspect f p (exactGraph f round)) = some vs) :
    ∃ ds, DemandsWritten f p ds ∧ ds.map Prod.snd = vs := by
  obtain ⟨ds,a,b,d⟩ := zip_demands run
  have t := tape_exact f (.root f.consumer.method)
  have ordered := t.1.filter Seat.hit
  rw [←a,List.pairwise_map] at ordered
  refine ⟨ds,⟨ordered,?_,?_⟩,b⟩
  · intro z hz
    have mem : z.1 ∈ ds.map Prod.fst := List.mem_map.mpr ⟨z,hz,rfl⟩
    rw [a,List.mem_filter] at mem
    exact ⟨t.2.1 _ mem.1,mem.2,d z hz⟩
  · intro s hs hh
    have mem : s ∈ (tape f (.root f.consumer.method)).filter Seat.hit :=
      List.mem_filter.mpr ⟨t.2.2 _ hs,hh⟩
    rw [←a,List.mem_map] at mem
    obtain ⟨⟨i,v⟩,hm,hz⟩ := mem
    obtain rfl := hz
    exact ⟨v,hm⟩

private theorem root_item_distinct (f : Source) :
    receiverType f.consumerRow ≠ returned (recView f).recRow := by
  simpa [recView,Source.recRow,Source.consumerRow,I121.Document.recRow,
    I121.Document.consumerRow,I121.Document.producerRow] using I121.normalized_root_ne_actual_item (recView f)

private theorem filter_map_on_members {A B : Type} (xs : List A) (g h : A → Option B)
    (eq : ∀ a ∈ xs, g a = h a) : xs.filterMap g = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,eq a List.mem_cons_self,
      ih (fun b hb => eq b (List.mem_cons_of_mem _ hb))]

theorem actual_returns_match_written (f : Source) (p : ProjectionAt) (i : Issuer)
    (ds : List (Seat × Inspection)) (h : DemandsWritten f p ds) :
    ((ds.map Prod.snd).flatMap Inspection.points).filterMap
        (I121.returnAt (exactGraph f 1) i) =
    (ds.flatMap (fun z => z.2.points)).filterMap (I121.writtenReturn (recView f) i) := by
  rw [List.flatMap_map]
  apply filter_map_on_members
  intro pt hp
  obtain ⟨z,hm,member⟩ := List.mem_flatMap.mp hp
  obtain ⟨d,ri,r,a,_,_,_,_,shape⟩ := (h.2.1 z hm).2.2
  have ne := root_item_distinct f
  have nr : (4 * f.decls.length == 4 * (f.decls.length + 2) + 2) = false :=
    beq_false_of_ne (by omega)
  have nl : (4 * (f.decls.length + 1 + 1) + 2 == 4 * f.decls.length) = false :=
    beq_false_of_ne (by omega)
  rcases shape with ⟨_,_,_,_,only⟩ | ⟨w,q,_,_,_,_,_,_,_,_,both⟩
  · rw [only,List.mem_singleton] at member
    subst pt
    simp [I121.returnAt,I121.writtenReturn,exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge,
      writtenRoot,List.find?,beq_false_of_ne (Ne.symm ne),recView,Source.recRow,Source.consumerRow,
      I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,receiverType,returned,nr,nl]
  · rw [both] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · simp [I121.returnAt,I121.writtenReturn,exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge,
        writtenRoot,List.find?,beq_false_of_ne (Ne.symm ne),recView,Source.recRow,Source.consumerRow,
        I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,receiverType,returned,nr,nl]
    · simp [I121.returnAt,I121.writtenReturn,exactGraph,I121.expectedGraph,I121.listEdge,I121.returnEdge,
        writtenItem,List.find?,beq_false_of_ne ne,recView,Source.recRow,Source.consumerRow,
        I121.Document.recRow,I121.Document.consumerRow,I121.Document.producerRow,receiverType,returned,nr,nl]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
