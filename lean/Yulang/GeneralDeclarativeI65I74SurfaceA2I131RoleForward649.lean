import Yulang.GeneralDeclarativeI65I74SurfaceA2I131CanonicalBlocks649
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Seat649

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

theorem mapped_zip_pair649 {A B : Type} {g : A → Option B} {xs : List A} {ys : List B}
    (h : xs.mapM g = some ys) {v : A × B} (m : v ∈ xs.zip ys) :
    g v.1 = some v.2 := by
  induction xs generalizing ys with
  | nil => simp at m
  | cons a as ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs,es,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [List.zip_cons_cons,List.mem_cons] at m
    rcases m with rfl|m
    · exact e
    · exact ih es m

/-- A run's body list is computed on exactly its actual visit list.
The zip preserves the owning seat even when several roles have the
same spelling or the election is a rejection. -/
theorem role_tape_meta649 {f : Source2} {q : Nat} {r : Report635} {w : Wire635}
    (ran : run635 f q = some (r,w)) :
    w.visits = (List.range f.rows.length).filterMap (matchingSeat f w.inputs) ∧
    w.visits.mapM (meta2WithUniqueMembersI124 f) = some w.bodies := by
  unfold run635 at ran
  split at ran
  · contradiction
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · contradiction
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · contradiction
  obtain ⟨_,hm,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
  exact ⟨rfl,hm⟩

theorem matched_pair_aligned649 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {x y : InputSite} {i : Nat} {s : Seat2} {b : I122.BodyEvidence}
    (seat : matchingSeat f [x,y] i = some s)
    (body : meta2WithUniqueMembersI124 f s = some b) : AlignedSeat648 p (s,b) := by
  obtain ⟨d,ri,r,_,_,head,_,owner,decl,_,_⟩ := computed_seat_has_written_head seat
  have a : f.rows[s.owner]? = some (.impl d) := owner ▸ head.1
  have bRow : f.rows[s.roleRow]? = some (.role r) := by
    rcases head.2.1.1 with h|⟨one,_⟩
    · exact decl ▸ h
    · have two := head.2.2.2
      omega
  exact ⟨role_row_exists_after_partition648 p f frame a,
    role_row_exists_after_partition648 p f frame bRow,
    metadata_inside_partition649 frame a bRow head.2.2.2 body,
    matched_where_windows649 frame seat⟩

theorem role_seats_aligned649 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {q : Nat} {r : Report635} {w : Wire635}
    (ran : run635 f q = some (r,w)) :
    ∀ a ∈ w.visits.zip w.bodies, AlignedSeat648 p a := by
  obtain ⟨_,_,_,_,_,_,_,inputs,_⟩ := replay_recovers_written635 ran
  obtain ⟨vis,met⟩ := role_tape_meta649 ran
  intro a mem
  have hBody := mapped_zip_pair649 met mem
  have hSeat := (List.of_mem_zip (show (a.1,a.2) ∈ _ from mem)).1
  rw [vis,inputs] at hSeat
  obtain ⟨i,_,seen⟩ := List.mem_filterMap.mp hSeat
  exact matched_pair_aligned649 frame seen hBody

theorem capture_role_run649 {bytes : ByteArray} {q : Nat} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (auth : RawAuthored635 f p x l r)
    {c : Report635} {w : Wire635} {a b : WrittenLeaf645}
    (good : checkKnown646 bytes q (.role c) (.role w a b) = true) :
    ∃ old, run635 f q = some (c,old) ∧ w = publicRole646 old a b := by
  have h : runKnown646 bytes q = some (.role c,.role w a b) := of_decide_eq_true good
  unfold runKnown646 at h
  obtain ⟨⟨rc,rw⟩,replay,h⟩ := Option.bind_eq_some_iff.mp h
  cases rw with
  | upper => simp at h
  | noConsumerWire => simp at h
  | role old =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨la,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lb,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl,rfl,rfl⟩ := MethodWire646.role.inj eq
    have ck : checkKnown645 bytes q (.role c) (.role old) = true := decide_eq_true replay
    have allowed := (role_replay_identical645 _ _ _ _ (old_canonical_forms_are_not_upper can)).mp ck
    obtain ⟨_,g,read,_,ran⟩ := accepted_role_replay_only_after_upper_absence allowed
    have idg := Option.some.inj (read.symm.trans (written_decoder635 can auth))
    subst g
    exact ⟨old,ran,rfl⟩

private theorem producer_binding_nonempty649 (a : Call) (h : (Row.call a).lexical = true) :
    0 < a.binding.utf8ByteSize := by
  have hh : identifier a.binding = true := by
    cases a
    simp [Row.lexical,names,Bool.and_eq_true] at h
    exact h.2.1
  cases e : a.binding.utf8ByteSize with
  | zero =>
    have s := String.utf8ByteSize_eq_zero_iff.mp e
    rw [s] at hh
    contradiction
  | succ => omega

/-- The role-route half of forward alignment: all reported seats,
where/body sites, selected row, release leaves and physical ports. -/
theorem role_answer_alignment649 {p : PackedEntry} {f : Source2} {pr : ProjectionAt}
    {x : RawProducer} {l r : Shape} {c : Report635} {w : Wire635} {a b : WrittenLeaf645}
    (src : SourceWritten645 p.emit.toUTF8 p.blocks.length (.second f pr x l r))
    (ans : AnswerWritten646 p.emit.toUTF8 p.blocks.length (.second f pr x l r) (.role c) (.role w a b))
    (check : checkKnown646 p.emit.toUTF8 p.blocks.length (.role c) (.role w a b) = true) :
    KnownAnswerAlignment648 p (.role c) (.role w a b) := by
  obtain ⟨⟨can,_,written⟩,_⟩ := src
  have frame := role_partition_from_authored649 can
  obtain ⟨sel,root,left,right,ports⟩ := inherited_role_identified_parts648 frame can.2.2.2.2.2.2 ans
  obtain ⟨old,ran,h⟩ := capture_role_run649 can written check
  have bind := role_binding_aligned_after_partition648 frame (producer_binding_nonempty649 _ can.2.2.2.2.1) ran
  have seats := role_seats_aligned649 frame ran
  refine ⟨?_,sel,left,right,root,?_,ports⟩
  · simpa [h,publicRole646] using seats
  · simpa [h,publicRole646] using bind

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
