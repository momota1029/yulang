import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleBytes613

/-! A further receipt for the original source implementation scan. It
pins one actual root entry from the typed seat, including its original
row, ordinal and span. This comparison does not change the executable
C613 byte entry, does not select a child, and leaves K2 untouched. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611

private theorem entry_at_row_recovers_its_source_and_statement
    {f : File} {j : Nat} {a : Entry} (read : I116.authoredEntryAt f j = some a) :
    a.source = j ∧ atStmt f j = some (.impl a.declaration) ∧
      a.ordinal = I116.priorImplCount f j := by
  cases found : f.rows[j]? with
  | none => simp [I116.authoredEntryAt,found] at read
  | some row =>
    cases tag : row.value <;> simp [I116.authoredEntryAt,found,tag] at read
    subst a
    simp [atStmt,found,tag]

private theorem original_entry_source_is_strictly_increasing (f : File) :
    (I116.authoredEntries f).Pairwise (fun a b => a.source < b.source) := by
  unfold I116.authoredEntries
  have ordered : (I116.positions f).Pairwise (· < ·) := List.pairwise_lt_range
  apply List.Pairwise.filterMap (S := fun a b : Entry => a.source < b.source)
    (I116.authoredEntryAt f) _ ordered
  intro i j before a ra b rb
  rw [(entry_at_row_recovers_its_source_and_statement ra).1,(entry_at_row_recovers_its_source_and_statement rb).1]
  exact before

private theorem ordered_entries_with_one_possible_value_are_a_singleton
    {xs : List Entry} {a : Entry}
    (ord : xs.Pairwise (fun x y => x.source < y.source))
    (hit : a ∈ xs) (all : ∀ b ∈ xs, b = a) : xs = [a] := by
  cases xs with
  | nil => simp at hit
  | cons x rest =>
    have same := all x List.mem_cons_self
    subst x
    cases rest with
    | nil => rfl
    | cons y tail =>
      have eq := all y (List.mem_cons_of_mem a List.mem_cons_self)
      subst y
      exact False.elim ((Nat.lt_irrefl _) ((List.pairwise_cons.mp ord).1 _ List.mem_cons_self))

theorem actual_singleton_roster_pins_its_independent_root_entry_and_full_ordinal
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {s : Seat} {r : Role}
    (exactRoster : ExactOriginalRoster b f q c p [s]) (role : atStmt f s.roleOwner = some (.role r)) :
    ∃ a, I116.authoredEntryAt f s.implOwner = some a ∧
      (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) = [a] ∧
      a.source = s.implOwner ∧ a.ordinal = s.ordinal := by
  obtain ⟨r',d,v,readRole,readImpl,roleMeth,implMeth,owner,listHead,originalOrd⟩ :=
    (exactRoster.membership s).mp List.mem_cons_self
  have samer : r' = r := Stmt.role.inj (Option.some.inj (readRole.symm.trans role))
  subst r'
  obtain ⟨loc,found,row⟩ := Option.map_eq_some_iff.mp readImpl
  let a : Entry := ⟨I116.priorImplCount f s.implOwner,s.implOwner,loc.span,d⟩
  have atA : I116.authoredEntryAt f s.implOwner = some a := by
    simp [I116.authoredEntryAt,found,row,a]
  have goodA : I116.appliesToReceiver r.name c.method a = true := by
    simp [I116.appliesToReceiver,a,owner,implMeth,isListHead,listHead]
  have hmem : a ∈ I116.authoredEntries f :=
    List.mem_filterMap.mpr ⟨s.implOwner,List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1,atA⟩
  have all : ∀ z ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method), z = a := by
    intro z mem
    obtain ⟨fromAuthored,good⟩ := List.mem_filter.mp mem
    obtain ⟨j,_,readZ⟩ := List.mem_filterMap.mp fromAuthored
    obtain ⟨_,implZ,_⟩ := entry_at_row_recovers_its_source_and_statement readZ
    simp only [I116.appliesToReceiver,Bool.and_eq_true_iff,beq_iff_eq] at good
    obtain ⟨⟨roleZ,methZ⟩,isListZ⟩ := good
    cases shape : z.declaration.head with
    | named _ => simp [isListHead,shape] at isListZ
    | list v =>
      let other : Seat := ⟨s.roleOwner,j,I116.priorImplCount f j⟩
      have otherWritten : WrittenListSeat f c other :=
        ⟨r,z.declaration,v,role,implZ,roleMeth,methZ,roleZ,shape,rfl⟩
      have eq := List.mem_singleton.mp ((exactRoster.membership other).mpr otherWritten)
      have jEq : j = s.implOwner := congrArg Seat.implOwner eq
      rw [jEq] at readZ
      exact Option.some.inj (readZ.symm.trans atA)
  have ord : ((I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method)).Pairwise
      (fun a b => a.source < b.source) := (original_entry_source_is_strictly_increasing f).filter _
  exact ⟨a,atA,ordered_entries_with_one_possible_value_are_a_singleton ord
    (List.mem_filter.mpr ⟨hmem,goodA⟩) all,rfl,originalOrd.symm⟩

theorem indexed_original_role_pins_the_same_authored_root_impl_entry
    {b : ByteArray} {q : Nat} {e : IndexedEntry} (h : readIndexedEntry b q = some e) :
    ∃ a, I116.authoredEntryAt e.entry.before.origins.file e.entry.root.implOwner = some a ∧
      (I116.authoredEntries e.entry.before.origins.file).filter
        (I116.appliesToReceiver e.role.name e.entry.call.method) = [a] ∧
      a.source = e.entry.root.implOwner ∧ a.ordinal = e.entry.root.ordinal := by
  obtain ⟨entry,role,_⟩ := indexed_entry_reads_a_real_role_and_preserves_the_singleton_source_gate h
  obtain ⟨_,call,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  obtain ⟨_,c,call',exactRoster⟩ := actual_roster_recovers_authored_file_call_and_exactness ready
  have same : c = e.entry.call := Stmt.call.inj (Option.some.inj (call'.symm.trans call))
  subst c
  exact actual_singleton_roster_pins_its_independent_root_entry_and_full_ordinal exactRoster role


/-- Read the implementation's own located statement and reuse its
already certified original ordinal. The implementation row and ordinal
are not supplied at a file checker boundary. -/
def readRootEntryAtSeat (f : File) (s : Seat) : Option Entry := do
  let loc ← f.rows[s.implOwner]?
  let .impl d := loc.value | none
  return ⟨s.ordinal,s.implOwner,loc.span,d⟩

theorem written_implementation_seat_supplies_the_exact_ordinal_without_a_prefix_scan
    {f : File} {c : Call} {s : Seat} (seat : WrittenListSeat f c s) :
    readRootEntryAtSeat f s = I116.authoredEntryAt f s.implOwner := by
  obtain ⟨_,_,_,_,atImpl,_,_,_,_,ordinal⟩ := seat
  obtain ⟨loc,atLoc,tag⟩ := Option.map_eq_some_iff.mp atImpl
  change s.ordinal = I116.priorImplCount f s.implOwner at ordinal
  simp [readRootEntryAtSeat,I116.authoredEntryAt,atLoc,tag,ordinal]

theorem indexed_root_entry_at_the_cached_ordinal_is_the_original_entry
    {b : ByteArray} {q : Nat} {e : IndexedEntry} (h : readIndexedEntry b q = some e) :
    readRootEntryAtSeat e.entry.before.origins.file e.entry.root =
      I116.authoredEntryAt e.entry.before.origins.file e.entry.root.implOwner := by
  obtain ⟨entry,_,_⟩ := indexed_entry_reads_a_real_role_and_preserves_the_singleton_source_gate h
  obtain ⟨_,_,ready⟩ := read_prepared_entry_recovers_its_written_call_and_singleton_roster entry
  obtain ⟨_,_,_,exactRoster⟩ := actual_roster_recovers_authored_file_call_and_exactness ready
  exact written_implementation_seat_supplies_the_exact_ordinal_without_a_prefix_scan
    ((exactRoster.membership e.entry.root).mp List.mem_cons_self)

/-- Local exact candidate for a later route: retrieve the authored root
at its own implementation position and still independently filter the
authored children. This is not installed in the C613 file checker. -/
def pickFromIndexedRoot (e : IndexedEntry) : Option Pick := do
  let f := e.entry.before.origins.file
  let root ← readRootEntryAtSeat f e.entry.root
  match root.declaration.whereClause with
  | none => some ⟨root,none⟩
  | some w =>
    match e.entry.call.operand with
    | .recCall .. => none
    | .variant n _ =>
      let [child] := (I116.authoredEntries f).filter (fun a =>
        a.declaration.role == w.role && a.declaration.head == .named n) | none
      some ⟨root,some child⟩

theorem indexed_root_pick_matches_the_old_authored_pick_including_child_refusal
    {b : ByteArray} {q : Nat} {e : IndexedEntry} (h : readIndexedEntry b q = some e) :
    pickFromIndexedRoot e = I116.sourceHeadPick e.entry.before.origins.file e.entry.call := by
  obtain ⟨a,hit,filterEq,_,_⟩ := indexed_original_role_pins_the_same_authored_root_impl_entry h
  have refEq := (indexed_entry_reads_a_real_role_and_preserves_the_singleton_source_gate h).2.2
  simp [pickFromIndexedRoot,indexed_root_entry_at_the_cached_ordinal_is_the_original_entry h,
    I116.sourceHeadPick,hit,filterEq,refEq] <;> rfl

def outcomeFromIndexedRoot (e : IndexedEntry) : Outcome :=
  match pickFromIndexedRoot e with
  | none => .noPositiveTrace
  | some p => afterPick p

theorem indexed_root_outcome_keeps_post_write_equality_and_refusal
    {b : ByteArray} {q : Nat} {e : IndexedEntry} (h : readIndexedEntry b q = some e) :
    outcomeFromIndexedRoot e = I116.sourceOutcome e.entry.before.origins.file e.entry.call := by
  simp only [outcomeFromIndexedRoot,I116.sourceOutcome,
    indexed_root_pick_matches_the_old_authored_pick_including_child_refusal h] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
