import Yulang.GeneralDeclarativeI65I74SurfaceA2I121ProduceProof627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121GraphProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
open SurfaceA1Goal570 (receiverType itemType returned)

theorem authored_demand_seat_replays {f : Document} {s : Seat} {ps : List Point}
    (h : AuthoredDemandAt f s ps) (phase : Nat) :
    readSeat f (expectedGraph f phase) s = some ps := by
  obtain ⟨d,r,v,row,head,role,_,method,ret,⟨body,lit⟩,shape⟩ := h
  have rr := (role_lookup_matches_authored_position623 _ _ _).mpr role
  change f.registry[s.owner]? = some (.impl d) at row
  rcases shape with ⟨children,out,assoc,rfl⟩ |
    ⟨w,o,x,wr,children,out,assoc,binder,exp,wrrow,wa,rfl⟩
  · simp only [readSeat,row,head,rr,lit,method,ret,children,out,assoc,
      Option.bind_eq_bind,Option.bind_some,bne_self_eq_false,Bool.or_self]
    rfl
  · have lookup := (role_lookup_matches_authored_position623 _ _ _).mpr wrrow
    simp only [readSeat,row,head,rr,lit,method,ret,children,out,assoc,lookup,
      binder,exp,wa,Option.bind_eq_bind,Option.bind_some,bne_self_eq_false,Bool.or_self]
    rfl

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

theorem authored_demand_seats_are_all_live_head_hits {f : Document}
    {ds : List (Seat × List Point)} (h : AuthoredDemands f ds) :
    ds.map Prod.fst = (roster f.registry (.root f.consumer.method)).filter Seat.hit := by
  have t := roster_matches_authored_order623 f.registry (.root f.consumer.method)
  refine strict_seats_ext _ _ ?_ (t.1.filter _) fun s => ?_
  · simpa only [List.pairwise_map] using h.1
  · rw [List.mem_filter,t.2]
    constructor
    · intro mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact ⟨(h.2.1 a ha).1,(h.2.1 a ha).2.1⟩
    · rintro ⟨d,hit⟩
      obtain ⟨ps,mem⟩ := h.2.2 s d hit
      exact List.mem_map.mpr ⟨(s,ps),mem,rfl⟩

private theorem mapM_reads_authored_rows (f : Document) (phase : Nat)
    (xs : List (Seat × List Point))
    (h : ∀ a ∈ xs, AuthoredDemandAt f a.1 a.2) :
    (xs.map Prod.fst).mapM (readSeat f (expectedGraph f phase)) = some (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hd := authored_demand_seat_replays (h a List.mem_cons_self) phase
    have tl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [List.mapM_cons,hd,tl]

theorem actual_demands_replay (f : Document) (phase : Nat)
    (ds : List (Seat × List Point)) (h : AuthoredDemands f ds) :
    ((roster f.registry (.root f.consumer.method)).filter Seat.hit).mapM
        (readSeat f (expectedGraph f phase)) = some (ds.map Prod.snd) := by
  rw [← authored_demand_seats_are_all_live_head_hits h]
  exact mapM_reads_authored_rows f phase ds (fun a ha => (h.2.1 a ha).2.2)

theorem demanded_points_have_written_endpoints {f : Document}
    {ds : List (Seat × List Point)} (h : AuthoredDemands f ds) :
    ∀ p ∈ authoredPoints ds,
      (p.place = .root ∧ p.inspected = receiverType f.consumerRow) ∨
      (p.place = .child 0 ∧ p.inspected = returned f.recRow) := by
  intro p hp
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨d,r,v,_,_,_,_,_,_,_,shape⟩ := (h.2.1 a ha).2.2
  rcases shape with ⟨_,_,_,eq⟩ | ⟨w,o,x,wr,_,_,_,_,_,_,_,eq⟩
  · rw [eq] at hp
    cases List.mem_singleton.mp hp
    exact Or.inl ⟨rfl,rfl⟩
  · rw [eq] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

private theorem filter_map_on_members {A B : Type} (xs : List A) (g h : A → Option B)
    (eq : ∀ a ∈ xs, g a = h a) : xs.filterMap g = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons,eq a List.mem_cons_self,
      ih (fun b hb => eq b (List.mem_cons_of_mem _ hb))]

theorem actual_returns_are_exact (f : Document) (i : Issuer)
    (ds : List (Seat × List Point)) (h : AuthoredDemands f ds) :
    (authoredPoints ds).filterMap (returnAt (expectedGraph f 1) i) =
      (authoredPoints ds).filterMap (writtenReturn f i) := by
  apply filter_map_on_members
  intro p hp
  have ne := normalized_root_ne_actual_item f
  rcases demanded_points_have_written_endpoints h p hp with ⟨place,nd⟩ | ⟨place,nd⟩
  · simp [returnAt,writtenReturn,expectedGraph,place,nd,listEdge,returnEdge,List.find?,
      beq_false_of_ne (Ne.symm ne)]
  · simp [returnAt,writtenReturn,expectedGraph,place,nd,listEdge,returnEdge,List.find?,
      beq_false_of_ne ne]

theorem returns_are_nonempty_at_a_written_where {f : Document} {i : Issuer}
    {ds : List (Seat × List Point)}
    (found : ∃ p ∈ authoredPoints ds, p.place = .child 0) :
    ((authoredPoints ds).filterMap (writtenReturn f i)).isEmpty = false := by
  obtain ⟨p,hp,pl⟩ := found
  have mem : (⟨p,f.recRow,1,i,[returnEdge f]⟩ : Return) ∈
      (authoredPoints ds).filterMap (writtenReturn f i) :=
    List.mem_filterMap.mpr ⟨p,hp,by simp [writtenReturn,pl]⟩
  cases h : (authoredPoints ds).filterMap (writtenReturn f i) with
  | nil => simp [h] at mem
  | cons x xs => rfl

theorem returns_are_empty_when_only_outer_roots {f : Document} {i : Issuer}
    {ds : List (Seat × List Point)}
    (only : ∀ p ∈ authoredPoints ds, p.place = .root) :
    (authoredPoints ds).filterMap (writtenReturn f i) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro p hp
  simp [writtenReturn,only p hp]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
