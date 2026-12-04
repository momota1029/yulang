import Yulang.GeneralDeclarativeI65I74SurfaceA2I121DemandProof627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121OriginProof627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

theorem demanded_source_seat_is_recovered {f : Document} {s : Seat} {ps : List Point}
    (decl : DeclaredSeat f.registry (.root f.consumer.method) s) (hit : s.hit = true)
    (phase : Nat) (h : readSeat f (expectedGraph f phase) s = some ps) :
    AuthoredDemandAt f s ps := by
  obtain ⟨d,row,_,⟨r,role,methodName⟩,headHit⟩ := decl
  obtain ⟨v,head⟩ := headHit.mp hit
  have rr := (role_lookup_matches_authored_position623 _ _ _).mpr role
  change f.registry[s.owner]? = some (.impl d) at row
  unfold readSeat at h
  simp only [row,head,rr,Option.bind_eq_bind,Option.bind_some] at h
  cases body : d.body with
  | ctor n t => simp only [body] at h; contradiction
  | string bodyText =>
    simp only [body] at h
    split at h
    · contradiction
    · rename_i reject
      obtain ⟨method,typed⟩ : d.method = r.method ∧ r.returns = "str" := by
        simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq] using not_true_is_false627 reject
      refine ⟨d,r,v,row,head,role,methodName,method,typed,⟨bodyText,body⟩,?_⟩
      split at h
      · rename_i children output assoc
        exact Or.inl ⟨children,output,assoc,(Option.some.inj h).symm⟩
      · rename_i w o x out children output assoc
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨wr,found,done⟩ := h
        split at done
        · contradiction
        · rename_i bad
          obtain ⟨same,binder,rhs,expect⟩ : out = o ∧ w.binder = v ∧
              w.expectation = .outVar x ∧ wr.assoc = some w.outName := by
            simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,and_assoc] using not_true_is_false627 bad
          exact Or.inr ⟨w,o,x,wr,children,output,same ▸ assoc,binder,rhs,
            (role_lookup_matches_authored_position623 _ _ _).mp found,expect,(Option.some.inj done).symm⟩
      · contradiction

private theorem read_seats_make_a_table (f : Document) (phase : Nat) (seats : List Seat)
    (good : ∀ s ∈ seats, DeclaredSeat f.registry (.root f.consumer.method) s ∧ s.hit = true)
    {ps : List (List Point)} (h : seats.mapM (readSeat f (expectedGraph f phase)) = some ps) :
    ∃ ds : List (Seat × List Point),
      ds.map Prod.fst = seats ∧ ds.map Prod.snd = ps ∧
      (∀ a ∈ ds, DeclaredSeat f.registry (.root f.consumer.method) a.1 ∧ a.1.hit = true ∧
        AuthoredDemandAt f a.1 a.2) := by
  induction seats generalizing ps with
  | nil =>
    have eq : ps = [] := (Option.some.inj h).symm
    subst ps
    exact ⟨[],rfl,rfl,by simp⟩
  | cons s ss ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨p,found,ls,read,done⟩ := h
    have eq : p::ls = ps := Option.some.inj done
    subst ps
    obtain ⟨ds,heads,points,check⟩ := ih (fun s h => good s (List.mem_cons_of_mem _ h)) read
    obtain ⟨decl,hit⟩ := good s List.mem_cons_self
    refine ⟨(s,p)::ds,by simp [heads],by simp [points],?_⟩
    intro a mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨decl,hit,demanded_source_seat_is_recovered decl hit phase found⟩
    · exact check a mem

theorem actual_reads_recover_all_authored_demands (f : Document) (phase : Nat) {ps : List (List Point)}
    (h : ((roster f.registry (.root f.consumer.method)).filter Seat.hit).mapM
        (readSeat f (expectedGraph f phase)) = some ps) :
    ∃ ds, AuthoredDemands f ds ∧ ds.map Prod.snd = ps := by
  have tape := roster_matches_authored_order623 f.registry (.root f.consumer.method)
  have good : ∀ s ∈ (roster f.registry (.root f.consumer.method)).filter Seat.hit,
      DeclaredSeat f.registry (.root f.consumer.method) s ∧ s.hit = true := by
    intro s mem
    obtain ⟨seat,hit⟩ := List.mem_filter.mp mem
    exact ⟨(tape.2 s).mp seat,hit⟩
  obtain ⟨ds,heads,points,rows⟩ := read_seats_make_a_table f phase _ good h
  refine ⟨ds,⟨?_,rows,?_⟩,points⟩
  · have sorted := tape.1.filter Seat.hit
    rw [← heads,List.pairwise_map] at sorted
    exact sorted
  · intro s authored hit
    have sm := List.mem_filter.mpr ⟨(tape.2 s).mpr authored,hit⟩
    rw [← heads] at sm
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp sm
    exact ⟨r.2,by cases r; cases eq; exact mem⟩

theorem empty_returns_imply_only_root_positions {f : Document} {i : Issuer}
    {ds : List (Seat × List Point)} (h : AuthoredDemands f ds)
    (empty : ((authoredPoints ds).filterMap (writtenReturn f i)).isEmpty = true) :
    ∀ p ∈ authoredPoints ds, p.place = .root := by
  intro p hp
  rcases demanded_points_have_written_endpoints h p hp with ⟨hr,_⟩ | ⟨hc,_⟩
  · exact hr
  · have contra := returns_are_nonempty_at_a_written_where (f:=f) (i:=i) ⟨p,hp,hc⟩
    rw [empty] at contra
    contradiction

theorem nonempty_returns_imply_a_written_child {f : Document} {i : Issuer}
    {ds : List (Seat × List Point)} (h : AuthoredDemands f ds)
    (ne : ¬((authoredPoints ds).filterMap (writtenReturn f i)).isEmpty = true) :
    ∃ p ∈ authoredPoints ds, p.place = .child 0 := by
  apply Classical.byContradiction
  intro none
  have allRoot : ∀ p ∈ authoredPoints ds, p.place = .root := by
    intro p hp
    rcases demanded_points_have_written_endpoints h p hp with ⟨r,_⟩ | ⟨c,_⟩
    · exact r
    · exact False.elim (none ⟨p,hp,c⟩)
  exact ne (by rw [returns_are_empty_when_only_outer_roots (f:=f) (i:=i) allRoot]; rfl)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
