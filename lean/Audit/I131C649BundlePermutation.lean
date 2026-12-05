import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Forward649

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

private theorem filter_one_permutation649 {α : Type} {a : α}
    {files files' : List α} (perm : files.Perm files') (f : α → Bool)
    (single : files.filter f = [a]) :
    files'.filter f = [a] :=
  List.Perm.eq_singleton ((perm.symm.filter f).trans (single ▸ List.Perm.refl (files.filter f)))

private theorem corresponds_transport649 {α β : Type} {R S : α → β → Prop}
    (imp : ∀ x y, R x y → S x y) {a : List α} {b : List β}
    (h : Corresponds R a b) : Corresponds S a b := by
  induction a generalizing b with
  | nil => cases b <;> exact h
  | cons x xs ih =>
    cases b with
    | nil => exact h
    | cons y ys => exact ⟨imp x y h.1,ih h.2⟩

private theorem child_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    {b : Block} {c : DirectChild} (w : ChildWritten f b c) : ChildWritten g b c := by
  obtain ⟨mod,declared,absent,file,all⟩ := w
  refine ⟨mod,declared,?_,filter_one_permutation649 h _ file,all⟩
  rw [← List.Perm.any_eq h]
  exact absent

theorem projection_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    {q : OriginalOccurrence} {p : PackedEntry} (w : EntryProjectionWritten f q p) :
    EntryProjectionWritten g q p := by
  obtain ⟨entry,⟨name,one,parts,children,uses,shape⟩,pack,static⟩ := w
  exact ⟨entry,⟨name,filter_one_permutation649 h _ one,parts,
    corresponds_transport649 (fun _ _ => child_permutation649 h) children,uses,shape⟩,pack,static⟩

private theorem original_window_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    {bytes : ByteArray} {s : FileSite} (w : WindowInOriginal f bytes s) : WindowInOriginal g bytes s := by
  obtain ⟨file,one,tail⟩ := w
  exact ⟨file,filter_one_permutation649 h _ one,tail⟩

private theorem normal_block_window_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    {pack : String} {span : Site} {b : PackedBlock} {base : Nat} {s : FileSite}
    (w : BlockWindowWritten f pack span b base s) :
    BlockWindowWritten g pack span b base s := by
  obtain ⟨lo,ne,hi,loc,lim,exact_⟩ := w
  exact ⟨lo,ne,hi,loc,lim,original_window_permutation649 h exact_⟩

private theorem packed_window_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    {pack : String} {span : Site} {bs : List PackedBlock} {base : Nat} {s : FileSite}
    (w : PackedWindowWritten f pack span bs base s) :
    PackedWindowWritten g pack span bs base s := by
  induction bs generalizing base with
  | nil => exact w
  | cons z zs ih =>
    rcases w with front | ⟨skip,rest⟩
    · exact Or.inl (normal_block_window_permutation649 h front)
    · exact Or.inr ⟨skip,ih rest⟩

private theorem original_site_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    (p : PackedEntry) :
    OriginalSiteWritten f p = OriginalSiteWritten g p := by
  funext span s
  apply propext
  constructor
  · rintro ⟨a,w,row⟩
    exact ⟨a,packed_window_permutation649 h w,row⟩
  · rintro ⟨a,w,row⟩
    exact ⟨a,packed_window_permutation649 h.symm w,row⟩

theorem trace_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    (p : PackedEntry) (r : MethodReport645) (w : MethodWire646) (out : Pilot648) :
    TracedAnswerWritten f p r w out ↔ TracedAnswerWritten g p r w out := by
  have site := original_site_permutation649 h p
  have seat : CarrierSeatWritten f p = CarrierSeatWritten g p := by
    funext x y
    simp only [CarrierSeatWritten,site]
  cases r <;> cases w <;> cases out <;>
    simp only [TracedAnswerWritten,RoleTraceWritten,LeafTraceWritten,
      UpperTraceWritten,CollisionTraceWritten,site,seat]

/-- Reordering the input's file table does not reorder authored mod
directives inside any file. The complete accepted report and trace
are unchanged under this representation permutation. -/
theorem check_pilot_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    (q : OriginalOccurrence) (out : Pilot648) :
    checkPilot648 f q out = true ↔ checkPilot648 g q out = true := by
  have go : ∀ {a b : List OriginalFile}, a.Perm b → checkPilot648 a q out = true →
      checkPilot648 b q out = true := by
    intro a b same good
    have ran : runPilot648 a q = some out := of_decide_eq_true good
    unfold runPilot648 at ran
    obtain ⟨p,prep,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨r,w⟩,checked,trace⟩ := Option.bind_eq_some_iff.mp ran
    have project := projection_permutation649 same ((prepare_entry_exact _ _ _).mp prep)
    exact pilot_reassemble b q p r w out project (decide_eq_true checked)
      ((trace_permutation649 same p r w out).mp ((traced_answer_exact _ _ _ _ _).mp trace))
  exact ⟨go h,go h.symm⟩

theorem run_pilot_permutation649 {f g : List OriginalFile} (h : f.Perm g)
    (q : OriginalOccurrence) : runPilot648 f q = runPilot648 g q := by
  cases old : runPilot648 f q with
  | some out =>
    exact (of_decide_eq_true ((check_pilot_permutation649 h q out).mp (decide_eq_true old))).symm
  | none =>
    cases fresh : runPilot648 g q with
    | none => rfl
    | some out =>
      have other : runPilot648 f q = some out :=
        of_decide_eq_true ((check_pilot_permutation649 h q out).mpr (decide_eq_true fresh))
      rw [old] at other
      contradiction

#print axioms check_pilot_permutation649
#print axioms run_pilot_permutation649

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
