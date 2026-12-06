import BindingSite669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C667.Mask Dots.I137.C666.DocJudge

def moveRange (delta : Nat) (r : Range) : Range :=
  ⟨delta+r.lo,delta+r.hi⟩

def moveThree (delta : Nat) (t : Three) : Three :=
  ⟨moveRange delta t.receiver,moveRange delta t.field,moveRange delta t.argument⟩

def moveField (delta : Nat) (p : FieldPacket) : FieldPacket :=
  ⟨moveRange delta p.window,p.zones.map (moveRange delta),delta+p.opener,
    delta+p.mark,⟨p.proposal.nameKind,moveThree delta p.proposal.spans⟩⟩

def moveCall (delta : Nat) (c : FullCall) : FullCall :=
  {c with physical := moveField delta c.physical}

theorem move_range_eq (d : Nat) (r s : Range) :
    moveRange d r = moveRange d s ↔ r = s := by
  cases r
  cases s
  simp [moveRange]

theorem original_slice_under_byte_insertion (pre raw : Bytes) (r : Range) :
    originalSlice (pre++raw) (moveRange pre.length r) = originalSlice raw r := by
  simp [originalSlice,moveRange,← List.drop_drop] <;> omega

theorem binding_slice_under_byte_insertion (pre raw : Bytes) (p : FieldPacket) :
    bindingBytes (pre++raw) (moveField pre.length p) = bindingBytes raw p := by
  exact original_slice_under_byte_insertion pre raw ⟨p.window.lo,p.opener⟩

/-- Rebase the already chosen physical packet while leaving every byte of
its suffix exactly as authored. No assumption about ordinal relocation,
header operator equivalence, or recomputing the raw selector is made. -/
theorem full_at_rebase (pre raw : Bytes) (p : FieldPacket) :
    fullAt (pre++raw) (moveField pre.length p) =
      (fullAt raw p).map (moveCall pre.length) := by
  have b := binding_slice_under_byte_insertion pre raw p
  have r : originalSlice (pre++raw) (moveField pre.length p).proposal.spans.receiver =
      originalSlice raw p.proposal.spans.receiver :=
    original_slice_under_byte_insertion pre raw _
  have f : originalSlice (pre++raw) (moveField pre.length p).proposal.spans.field =
      originalSlice raw p.proposal.spans.field :=
    original_slice_under_byte_insertion pre raw _
  have a : originalSlice (pre++raw) (moveField pre.length p).proposal.spans.argument =
      originalSlice raw p.proposal.spans.argument :=
    original_slice_under_byte_insertion pre raw _
  simp only [fullAt,b,r,f,a]
  cases buf : readBindingHead (bindingBytes raw p) with
  | none => rfl
  | some name =>
    cases rr : readWholeReceiver (originalSlice raw p.proposal.spans.receiver) <;>
      cases mm : readMethod (originalSlice raw p.proposal.spans.field) <;>
      cases aa : readExtended (originalSlice raw p.proposal.spans.argument) <;>
      simp [moveCall]

theorem malformed_preserved_by_byte_insertion (pre raw : Bytes) (p : FieldPacket) :
    fullAt (pre++raw) (moveField pre.length p) = none ↔ fullAt raw p = none := by
  rw [full_at_rebase]
  cases fullAt raw p <;> simp

def moveZone (d : Nat) (z : Zone) : Zone := ⟨z.kind,moveRange d z.range⟩

theorem move_zone_add (d base : Nat) (s : TapeStep) (zs : List Zone) :
    (addZone base s zs).map (moveZone d) =
      addZone (d+base) s (zs.map (moveZone d)) := by
  unfold addZone
  cases s.opaqueKind <;> simp [moveZone,moveRange,Nat.add_assoc]

theorem tape_relocation (d : Nat) {stack : List Char} {base : Nat} {src : List Char} {zs : List Zone}
    (trace : Tape stack base src zs) : Tape stack (d+base) src (zs.map (moveZone d)) := by
  induction trace with
  | done base => exact .done (d+base)
  | @next stack base src step rest edge next ih =>
    rw [move_zone_add]
    have e : d+(base+utf8Width step.owned) = (d+base)+utf8Width step.owned := by omega
    rw [e] at ih
    exact .next edge ih

theorem tape_fuel_relocation (d base : Nat) (stack : List Char) (src : List Char)
    (zs : List Zone) (given : tapeFuel (src.length+1) stack base src = some zs) :
    tapeFuel (src.length+1) stack (d+base) src = some (zs.map (moveZone d)) := by
  apply (tape_exact _ _ _ _).mpr
  exact tape_relocation d ((tape_exact _ _ _ _).mp given)

#print axioms move_range_eq
#print axioms original_slice_under_byte_insertion
#print axioms binding_slice_under_byte_insertion
#print axioms full_at_rebase
#print axioms malformed_preserved_by_byte_insertion
#print axioms move_zone_add
#print axioms tape_relocation
#print axioms tape_fuel_relocation


open Dots.I137.C666

theorem boundary_append (pre prior : Bytes)
    (outer : TerminalWindow.Boundary pre) (given : TerminalWindow.Boundary prior) :
    TerminalWindow.Boundary (pre++prior) := by
  rcases given with rfl|⟨w,rfl⟩
  · simpa using outer
  · exact Or.inr ⟨pre++w,by simp [List.append_assoc]⟩

theorem terminal_insert_shape (pre raw prior body : Bytes)
    (new : TerminalWindow.Boundary pre) (old : TerminalWindow.Shape raw prior body) :
    TerminalWindow.Shape (pre++raw) (pre++prior) body :=
  ⟨by simp [old.1,List.append_assoc],boundary_append _ _ new old.2.1,old.2.2⟩

theorem terminal_window_relocation (pre raw : Bytes) (lo hi : Nat)
    (new : TerminalWindow.Boundary pre) (old : TerminalWindow.window raw = some (lo,hi)) :
    TerminalWindow.window (pre++raw) = some (pre.length+lo,pre.length+hi) := by
  obtain ⟨p,b,oldShape,rfl,rfl⟩ := (TerminalWindow.window_has_exact_raw_line _ _ _).mp old
  apply (TerminalWindow.window_has_exact_raw_line _ _ _).mpr
  exact ⟨pre++p,b,terminal_insert_shape _ _ _ _ new oldShape,by simp,by simp [Nat.add_assoc]⟩

/-- Recompute actual opaque masks from the new bytes, not from caller-supplied
positions. The new outside lexical state remains a separate prerequisite:
bytes opening a comment across the boundary are not a valid relocation. -/
theorem recomputed_tape_masks_relocate (pre raw : Bytes) (zs : List Zone)
    (boundary : TerminalWindow.Boundary pre) (clean : IncomingWritten (pre++raw))
    (r : maskTape raw = some zs) :
    maskTape (pre++raw) = some (zs.map (moveZone pre.length)) := by
  obtain ⟨_,p,body,x,shape,d,e,trace⟩ := (mask_tape_exact _ _).mp r
  have rebased := tape_relocation pre.length trace
  apply (mask_tape_exact _ _).mpr
  exact ⟨clean,pre++p,body,x,terminal_insert_shape _ _ _ _ boundary shape,d,e,
    by simpa using rebased⟩

theorem terminal_my_relocated (pre raw : Bytes) (boundary : TerminalWindow.Boundary pre)
    (old : terminalMy raw = true) : terminalMy (pre++raw) = true := by
  obtain ⟨p,c,t,shape,yes⟩ := (terminal_my_exact _).mp old
  exact (terminal_my_exact _).mpr ⟨pre++p,c,t,terminal_insert_shape _ _ _ _ boundary shape,yes⟩

#print axioms boundary_append
#print axioms terminal_insert_shape
#print axioms terminal_window_relocation
#print axioms recomputed_tape_masks_relocate
#print axioms terminal_my_relocated

end Dots.I137.C669
