import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Early631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
set_option linter.unusedSimpArgs false

theorem mapM_option_defined_iff {A B : Type} (xs : List A) (f : A → Option B) :
    (∃ ys,xs.mapM f = some ys) ↔ ∀ a ∈ xs,∃ b,f a = some b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · rintro ⟨ys,h⟩ k hk
      rw [List.mapM_cons] at h
      obtain ⟨b,fb,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs,mt,_⟩ := Option.bind_eq_some_iff.mp h
      rcases List.mem_cons.mp hk with rfl | hm
      · exact ⟨b,fb⟩
      · exact ih.mp ⟨bs,mt⟩ k hm
    · intro h
      obtain ⟨b,fb⟩ := h a List.mem_cons_self
      obtain ⟨bs,mt⟩ := ih.mpr (fun k hk => h k (List.mem_cons_of_mem _ hk))
      exact ⟨b::bs,by simp [List.mapM_cons,fb,mt]⟩

theorem mapM_option_filterMap {A B C : Type} (xs : List A) (f : A → Option B)
    (h : B → Option C) (ys : List B) (eq : xs.mapM f = some ys) :
    ys.filterMap h = xs.filterMap (fun x => f x >>= h) := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [] := Option.some.inj eq.symm
    subst ys
    rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at eq
    obtain ⟨b,fb,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨bs,ft,eq⟩ := Option.bind_eq_some_iff.mp eq
    have yh : b::bs = ys := Option.some.inj eq
    subst ys
    simp [List.filterMap_cons,fb,ih bs ft]

theorem metadataMap_iff_cover {f : Source} {p : ProjectionAt} (r : Nat) :
    (∃ vs,(hits f).mapM (inspectMetadata f p (exactGraph f r)) = some vs) ↔
    ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j := by
  rw [mapM_option_defined_iff]
  constructor
  · intro acts j hj
    obtain ⟨s,hs,own⟩ := head_has_hit f j hj
    have hit := hits_have_head f s hs
    exact own ▸ (metadata_some_iff hit).mp (acts s hs)
  · intro cover s hs
    have hit := hits_have_head f s hs
    exact (metadata_some_iff hit).mpr (cover _ hit)

def metadataReservationAt (f : Source) (p : ProjectionAt) (r : Nat) (s : Seat) :
    Option Reservation := inspectMetadata f p (exactGraph f r) s >>= Inspection.reservation

theorem metadata_reserves_iff {f : Source} {p : ProjectionAt} {s : Seat}
    (r : Nat) (hit : HeadHit f (.root f.consumer.method) s.owner)
    (adm : AdmittedAt f p s.owner) :
    (∃ q,metadataReservationAt f p r s = some q) ↔ Reaches f p s.owner := by
  obtain ⟨v,hv⟩ := admitted_metadata_some (round := r) hit adm
  have dec := (metadata_classifies_reservation hit adm hv).1
  simp [metadataReservationAt,hv]
  constructor
  · rintro ⟨q,hq⟩
    apply Classical.byContradiction
    intro hn
    have nei := dec.mpr hn
    rw [hq] at nei
    contradiction
  · intro h
    cases ev : v.reservation with
    | none => exact False.elim ((dec.mp ev) h)
    | some q => exact ⟨q,rfl⟩

theorem metadata_reserved_owner {f : Source} {p : ProjectionAt} {s : Seat}
    {q : Reservation} (r : Nat) (hit : HeadHit f (.root f.consumer.method) s.owner)
    (adm : AdmittedAt f p s.owner) (h : metadataReservationAt f p r s = some q) :
    q.site.owner = s.owner ∧ q.site.owner = p.owner := by
  obtain ⟨v,hv,rq⟩ := Option.bind_eq_some_iff.mp h
  have own := (metadata_classifies_reservation hit adm hv).2 q rq
  have reach := (metadata_reserves_iff r hit adm).mp ⟨q,h⟩
  obtain ⟨_,_,_,_,_,_,reached⟩ := reach
  exact ⟨own,own.trans reached.1.symm⟩

theorem metadata_reservations_empty_iff {f : Source} {p : ProjectionAt} {r : Nat}
    {ms : List Inspection}
    (h : (hits f).mapM (inspectMetadata f p (exactGraph f r)) = some ms)
    (cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j) :
    ms.filterMap Inspection.reservation = [] ↔ ∀ j, ¬ Reaches f p j := by
  rw [mapM_option_filterMap _ _ _ _ h]
  constructor
  · intro eq j hr
    obtain ⟨s,hs,owner⟩ := head_has_hit f j hr.1
    have ht := hits_have_head f s hs
    have h' : Reaches f p s.owner := owner ▸ hr
    obtain ⟨q,hq⟩ := (metadata_reserves_iff r ht (cover _ ht)).mpr h'
    have mem := List.mem_filterMap.mpr ⟨s,hs,hq⟩
    change q ∈ (hits f).filterMap (fun s => inspectMetadata f p (exactGraph f r) s >>= Inspection.reservation) at mem
    rw [eq] at mem
    exact List.not_mem_nil mem
  · intro no
    cases ev : (hits f).filterMap (fun s => inspectMetadata f p (exactGraph f r) s >>= Inspection.reservation) with
    | nil => rfl
    | cons q tail =>
      have mem : q ∈ (hits f).filterMap (metadataReservationAt f p r) := by
        change q ∈ (hits f).filterMap (fun s => inspectMetadata f p (exactGraph f r) s >>= Inspection.reservation)
        rw [ev]
        simp
      obtain ⟨s,hs,hq⟩ := List.mem_filterMap.mp mem
      have ht := hits_have_head f s hs
      exact False.elim (no _ ((metadata_reserves_iff r ht (cover _ ht)).mp ⟨q,hq⟩))

theorem mapOption_pairwise {A B : Type} (xs : List A) (a : A → Nat) (b : B → Nat)
    (g : A → Option B) (h : xs.Pairwise (fun x y => a x < a y))
    (same : ∀ x ∈ xs,∀ y,g x = some y → b y = a x) :
    (xs.filterMap g).Pairwise (fun x y => b x < b y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp h
    have hm := ih hs.2 (fun y hy z hz => same y (List.mem_cons_of_mem _ hy) z hz)
    rw [List.filterMap_cons]
    cases gx : g x with
    | none => exact hm
    | some z =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,hm⟩
      intro w hw
      obtain ⟨y,hy,hyw⟩ := List.mem_filterMap.mp hw
      rw [same x List.mem_cons_self z gx,same y (List.mem_cons_of_mem _ hy) w hyw]
      exact hs.1 _ hy

theorem one_metadata_reservation {f : Source} {p : ProjectionAt} {r : Nat}
    {ms : List Inspection}
    (h : (hits f).mapM (inspectMetadata f p (exactGraph f r)) = some ms)
    (cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j)
    (reach : ∃ j,Reaches f p j) :
    ∃ q,unique (ms.filterMap Inspection.reservation) = some q := by
  rw [mapM_option_filterMap _ _ _ _ h]
  change ∃ q,unique ((hits f).filterMap (metadataReservationAt f p r)) = some q
  have matchOwner (s : Seat) (hs : s ∈ hits f) (q : Reservation)
      (rs : metadataReservationAt f p r s = some q) :
      q.site.owner = s.owner ∧ q.site.owner = p.owner := by
    have ht := hits_have_head f s hs
    exact metadata_reserved_owner r ht (cover _ ht) rs
  have sp := mapOption_pairwise (hits f) Seat.owner (fun (q : Reservation) => q.site.owner)
    (metadataReservationAt f p r) (hits_strict f)
    (fun s hs q hr => (matchOwner s hs q hr).1)
  obtain ⟨j,hj⟩ := reach
  obtain ⟨s,hs,own⟩ := head_has_hit f j hj.1
  have ht := hits_have_head f s hs
  have reach' : Reaches f p s.owner := own ▸ hj
  obtain ⟨q,hq⟩ := (metadata_reserves_iff r ht (cover _ ht)).mpr reach'
  refine ⟨q,(unique_iff_ordered_key _ (fun z => z.site.owner) (· < ·)
    (fun x => Nat.lt_irrefl x) sp q).mpr ⟨List.mem_filterMap.mpr ⟨s,hs,hq⟩,?_⟩⟩
  intro q' mem
  obtain ⟨s',hs',hq'⟩ := List.mem_filterMap.mp mem
  exact (matchOwner s' hs' q' hq').2.trans (matchOwner s hs q hq).2.symm

theorem projection_absent_iff {f : Source} {p : ProjectionAt} {z : ProducerOrigin} {b : GroundRelease}
    (hz : ProducerWritten f p z) (eb : ExactRelease f z b) :
    b.projection = none ↔ p.owner ≠ z.root := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,place⟩ := hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,be,_⟩ := eb
  rw [be]
  cases eq : z.projected with
  | none =>
    rw [ProducerProjectionWritten,eq] at place
    simp [place.1]
  | some q =>
    rw [ProducerProjectionWritten,eq] at place
    simp [place.1]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
