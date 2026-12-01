import Yulang.GeneralDeclarativeI65I74G08AttachPlainFrame518

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarationPatterns (Pattern)

abbrev PlainArgumentPacket518 := LocalPlainWholeReport517 × LocalPlainWholeWitness517

inductive OriginalPlainArgumentTape518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) :
    Nat → List PlainArgumentPacket518 → Type where
  | nil {i} : OriginalPlainArgumentTape518 f rows i []
  | cons {i r w rest} (slot : r.argument = i)
      (plain : PlainLocalAtFrame518 f rows r w)
      (tail : OriginalPlainArgumentTape518 f rows (i+1) rest) :
      OriginalPlainArgumentTape518 f rows i ((r,w)::rest)

def readOriginalPlainArgumentTape518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) :
    (i : Nat) → (packets : List PlainArgumentPacket518) → Option (OriginalPlainArgumentTape518 f rows i packets)
  | _,[] => some .nil
  | i,(r,w)::rest => do
    if slot : r.argument = i then
      let here ← attachPlainLocalAtFrame518 f rows r w
      let tail ← readOriginalPlainArgumentTape518 f rows (i+1) rest
      pure (.cons slot here tail)
    else none

theorem the_original_argument_tape_reads_back_exactly_its_report_and_witness_order518
    {s q f rows packets i} (t : OriginalPlainArgumentTape518 (s:=s) (q:=q) f rows i packets) :
    readOriginalPlainArgumentTape518 f rows i packets = some t := by
  induction t with
  | nil => rfl
  | cons same atFrame tail ih =>
    simp [readOriginalPlainArgumentTape518,same,
      attached_plain_argument_roundtrips_at_its_original_body_and_all_three_slots518 atFrame,ih]

/-- In the C518 all-plain lane, no atFrame report or duplicate slot can
replace a missing argument. Other shapes need a different positive lane. -/
structure PlainWholeHead518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (packets : List PlainArgumentPacket518) where
  supplied : OriginalPlainArgumentTape518 f rows 0 packets
  nonempty : 0 < packets.length
  argumentCount : packets.length = q.demand.arguments.length
  patternCount : packets.length = f.decl.head.length

def readPlainWholeHead518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation)
    (packets : List PlainArgumentPacket518) : Option (PlainWholeHead518 f rows packets) := do
  if h : 0 < packets.length ∧ packets.length = q.demand.arguments.length ∧ packets.length = f.decl.head.length then
    let all ← readOriginalPlainArgumentTape518 f rows 0 packets
    some ⟨all,h.1,h.2.1,h.2.2⟩
  else none

theorem readiness_in_every_original_plain_argument_is_exact_for_the_full_head_reader518
    {s q f rows packets} (h : PlainWholeHead518 (s:=s) (q:=q) f rows packets) :
    readPlainWholeHead518 f rows packets = some h := by
  cases h with
  | mk supplied nonempty arg pat =>
    unfold readPlainWholeHead518
    rw [dite_eq_left (And.intro nonempty (And.intro arg pat))]
    simp [the_original_argument_tape_reads_back_exactly_its_report_and_witness_order518 supplied]

theorem every_argument_of_a_plain_tape_has_its_literal_written_shape518
    {s q f rows packets i} (t : OriginalPlainArgumentTape518 (s:=s) (q:=q) f rows i packets)
    (j : Nat) (range : j < packets.length) :
    ∃ tag tree, f.decl.head[i+j]? = some (authoredPlainTagTree517 tag tree) := by
  induction t generalizing j with
  | nil => simp at range
  | @cons start r w rest atI atFrame tail ih =>
    cases j with
    | zero =>
      have read := atFrame.read.actualGroup
      change atFrame.read.declared.head[r.argument]? = some (authoredPlainTagTree517 r.tag atFrame.read.tree) at read
      rw [atFrame.declared,atI] at read
      exact ⟨r.tag,atFrame.read.tree,by simpa using read⟩
    | succ j =>
      have smaller : j < rest.length := by simpa using range
      obtain ⟨tag,tree,src⟩ := ih j smaller
      exact ⟨tag,tree,by rw [show start+j.succ = start+1+j by omega]; exact src⟩

theorem a_full_plain_head_cannot_be_the_same_written_nominal_miss_or_pending_site518
    {s q f rows packets} (h : PlainWholeHead518 (s:=s) (q:=q) f rows packets)
    (i name : Nat) (args : List Pattern) :
    f.decl.head[i]? ≠ some (.app name args) := by
  intro atApp
  have inHead := (List.getElem?_eq_some_iff.mp atApp).1
  obtain ⟨tag,tree,read⟩ := every_argument_of_a_plain_tape_has_its_literal_written_shape518
    h.supplied i (h.patternCount ▸ inHead)
  rw [Nat.zero_add] at read
  have same := Option.some.inj (read.symm.trans atApp)
  cases tree <;> contradiction

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
