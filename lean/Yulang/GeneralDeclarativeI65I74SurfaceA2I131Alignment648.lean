import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Windows648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

/-- A nonempty byte window entirely inside one canonical projected block.
The block and local coordinates are witnesses, not source inputs. -/
def AtProjectedBlock (p : PackedEntry) (span : Site) : Prop :=
  ∃ (before after : List PackedBlock) (b : PackedBlock) (lo hi : Nat),
    p.blocks = before ++ b :: after ∧ lo < hi ∧ hi ≤ b.text.utf8ByteSize ∧
    span = ⟨packBytePrefix648 before+lo,packBytePrefix648 before+hi⟩

def HasProjectedRow (p : PackedEntry) (i : Nat) : Prop := (p.blocks[i]?).isSome

def AlignedSeat648 (p : PackedEntry) (s : Seat2 × I122.BodyEvidence) : Prop :=
  HasProjectedRow p s.1.owner ∧ HasProjectedRow p s.1.roleRow ∧
  AtProjectedBlock p s.2.origin.site ∧ ∀ a ∈ s.1.whereReturns, AtProjectedBlock p a.bytes

def AlignedLeaf648 (p : PackedEntry) (c : GroundChild) (w : WrittenLeaf645) : Prop :=
  HasProjectedRow p c.seat ∧ HasProjectedRow p c.holder ∧
  AtProjectedBlock p w.ty.site ∧ AtProjectedBlock p w.body.site

def AlignedSelection648 (p : PackedEntry) (r : Report635) : Prop :=
  match r.election with
  | some (.kept k) => HasProjectedRow p k
  | _ => True

/-- The remaining independent-core alignment obligations. These are
not assumptions of the frozen statement, nor part of the caller input. -/
def KnownAnswerAlignment648 (p : PackedEntry) (r : MethodReport645) (w : MethodWire646) : Prop :=
  match r,w with
  | .role r,.role v l rr =>
    (∀ s ∈ v.visits.zip v.bodies, AlignedSeat648 p s) ∧
    AlignedSelection648 p r ∧ AlignedLeaf648 p v.release.left l ∧ AlignedLeaf648 p v.release.right rr ∧
    HasProjectedRow p v.release.base.root ∧ AtProjectedBlock p v.argumentRead.grant.useSite ∧
    ∀ a ∈ v.inputs, AtProjectedBlock p a.bytes
  | .upper _,.upper v o =>
    AtProjectedBlock p v.origin ∧ AtProjectedBlock p o.readUse ∧
    ∀ x ∈ [o.left.ty.site,o.left.body.site,o.right.ty.site,o.right.body.site], AtProjectedBlock p x
  | .upperAmbiguous _ a b,.noConsumerWire => AtProjectedBlock p a ∧ AtProjectedBlock p b
  | _,_ => False

private theorem all_map_some648 (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨b,hb⟩ := h a List.mem_cons_self
    obtain ⟨bs,hbs⟩ := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    exact ⟨b::bs,by simp [hb,hbs]⟩

private theorem aligned_site648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p) {span : Site}
    (align : AtProjectedBlock p span) : ∃ s, relocate files p span = some s := by
  obtain ⟨_,_,_,lo,hi,part,ne,lim,rfl⟩ := align
  exact each_projected_block_subwindow648 well part lo hi ne lim

private theorem aligned_row648 (p : PackedEntry) (i : Nat) (h : HasProjectedRow p i) :
    ∃ s, RowOriginWritten p i s := by
  unfold HasProjectedRow at h
  obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp h
  exact ⟨b.original.origin,b,read,rfl⟩

private theorem aligned_selection648 (p : PackedEntry) (r : Report635)
    (h : AlignedSelection648 p r) : ∃ s, recoverSelection p r = some s := by
  unfold AlignedSelection648 at h
  unfold recoverSelection
  split
  next i eq =>
    rw [eq] at h
    obtain ⟨s,ok⟩ := aligned_row648 p i h
    exact ⟨some s, by simp [(row_at_exact _ _ _).mpr ok]⟩
  · exact ⟨none,rfl⟩

private theorem aligned_seat648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p) {z : Seat2 × I122.BodyEvidence}
    (h : AlignedSeat648 p z) : ∃ o, recoverSeat files p z = some o := by
  obtain ⟨a,b,site,where_⟩ := h
  obtain ⟨sa,aa⟩ := aligned_row648 p z.1.owner a
  obtain ⟨sb,ab⟩ := aligned_row648 p z.1.roleRow b
  obtain ⟨sp,spRead⟩ := aligned_site648 well site
  obtain ⟨ws,rw⟩ := all_map_some648 (fun (w : WhereReturn) => relocate files p w.bytes) z.1.whereReturns
    (fun w hw => aligned_site648 well (where_ w hw))
  refine ⟨⟨sa,sb,sp,ws⟩,(seat_trace_exact _ _ _ _).mpr ⟨aa,ab,
    (original_site_exact _ _ _ _).mp spRead,
    (map_read_exact _ _ (fun (w : WhereReturn) => original_site_exact files p w.bytes) _ _).mp rw⟩⟩

private theorem aligned_leaf648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p) {c : GroundChild} {w : WrittenLeaf645}
    (h : AlignedLeaf648 p c w) : ∃ o, LeafTraceWritten files p c w o := by
  obtain ⟨a,b,t,body⟩ := h
  obtain ⟨sa,ar⟩ := aligned_row648 p c.seat a
  obtain ⟨sb,br⟩ := aligned_row648 p c.holder b
  obtain ⟨x,xRead⟩ := aligned_site648 well t
  obtain ⟨y,yRead⟩ := aligned_site648 well body
  exact ⟨⟨sa,sb,x,y⟩,ar,br,(original_site_exact _ _ _ _).mp xRead,
    (original_site_exact _ _ _ _).mp yRead⟩

/-- All bounded positions can be reassembled into the complete external
claim, including explicit diagnostics and the original dictionary. -/
theorem trace_exists_from_alignment648 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : PackedEntry} (well : EntryProjectionWritten files q p)
    (r : MethodReport645) (w : MethodWire646) (h : KnownAnswerAlignment648 p r w) :
    ∃ out, TracedAnswerWritten files p r w out := by
  cases r <;> cases w <;> try contradiction
  case role.role r v l rr =>
    obtain ⟨seats,selected,left,right,producer,arg,args⟩ := h
    obtain ⟨ss,rs⟩ := all_map_some648 (recoverSeat files p) (v.visits.zip v.bodies)
      (fun x hx => aligned_seat648 well (seats x hx))
    obtain ⟨sel,selEx⟩ := aligned_selection648 p r selected
    obtain ⟨left',leftEx⟩ := aligned_leaf648 well left
    obtain ⟨right',rightEx⟩ := aligned_leaf648 well right
    obtain ⟨root,rt⟩ := aligned_row648 p v.release.base.root producer
    obtain ⟨argument,ar⟩ := aligned_site648 well arg
    obtain ⟨argv,wr⟩ := all_map_some648 (fun a => relocate files p a.bytes) v.inputs
      (fun x hx => aligned_site648 well (args x hx))
    refine ⟨.role r v ⟨p.call,p.visibleImpls,p.bindings,ss,sel,root,left',right',argument,argv⟩,
      rfl,rfl,rfl,rfl,rfl,(map_read_exact _ _ (seat_trace_exact files p) _ _).mp rs,
      (selection_trace_exact _ _ _).mp selEx,leftEx,rightEx,rt,(original_site_exact _ _ _ _).mp ar,
      (map_read_exact _ _ (fun (x : InputSite) => original_site_exact files p x.bytes) _ _).mp wr⟩
  case upper.upper r w o =>
    obtain ⟨m,u,origins⟩ := h
    obtain ⟨sm,rm⟩ := aligned_site648 well m
    obtain ⟨su,ru⟩ := aligned_site648 well u
    obtain ⟨sites,related⟩ := all_map_some648 (relocate files p)
      [o.left.ty.site,o.left.body.site,o.right.ty.site,o.right.body.site]
      (fun x hx => aligned_site648 well (origins x hx))
    exact ⟨.upper (.upper r) (.upper w o) ⟨p.call,[sm],sites,some su⟩,
      rfl,rfl,rfl,⟨sm,rfl,(original_site_exact _ _ _ _).mp rm⟩,
      (map_read_exact _ _ (original_site_exact files p) _ _).mp related,
      ⟨su,rfl,(original_site_exact _ _ _ _).mp ru⟩⟩
  case upperAmbiguous.noConsumerWire n a b =>
    obtain ⟨x,rx⟩ := aligned_site648 well h.1
    obtain ⟨y,ry⟩ := aligned_site648 well h.2
    exact ⟨.upper (.upperAmbiguous n a b) .noConsumerWire ⟨p.call,[x,y],[],none⟩,
      rfl,rfl,rfl,⟨(original_site_exact _ _ _ _).mp rx,
        (original_site_exact _ _ _ _).mp ry,trivial⟩,rfl,rfl⟩

/-- Precise next proof obligation: derive row and span alignment for
the authored scope's old checked answer. No such premise was added to I-131. -/
theorem frozen_follows_from_alignment648
    (align : ∀ files q p src r w,
      EntryProjectionWritten files q p →
      SourceWritten645 p.emit.toUTF8 p.blocks.length src →
      AnswerWritten646 p.emit.toUTF8 p.blocks.length src r w →
      checkKnown646 p.emit.toUTF8 p.blocks.length r w = true →
      KnownAnswerAlignment648 p r w) :
    ScopedKnownDirectVisibilityI131648 := by
  intro files q
  refine ⟨?_,frozen_reverse648 files q⟩
  intro p src well srcOK
  obtain ⟨r,w,ans,check⟩ := scoped_role_forward646 _ _ _ srcOK
  obtain ⟨out,trace⟩ := trace_exists_from_alignment648 well r w (align _ _ _ _ _ _ well srcOK ans check)
  exact ⟨r,w,out,ans,trace,pilot_reassemble _ _ _ _ _ _ well check trace⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
