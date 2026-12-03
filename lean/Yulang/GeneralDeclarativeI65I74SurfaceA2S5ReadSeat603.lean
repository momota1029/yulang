import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Compose603

/-! A narrow file-first operation: retrieve the payload of one eligible
physical seat. It does not pick a winner or inspect a where argument.
The evidence binds the typed row, original impl kind, and exact bytes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open S1 S1.File596
open SurfaceA1Goal570 (Span Located key)

def readSeatOriginal (b : ByteArray) (q : Nat) (seat : Seat) : Option S3.TypedRow := do
  let (p,ss) ← rosterOriginal b q
  if seat ∈ ss then p.declarations[seat.ordinal]? else none

structure ReadSeatEvidence (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (s : Seat) (r : S3.TypedRow) : Prop where
  direct : WrittenListSeat f c s
  roleCode : r.declaration.role = key s.roleOwner
  point : r.source = s.implOwner ∧ r.ordinal = s.ordinal
  written : ∃ d : Impl, f.rows[s.implOwner]? = some (⟨r.span,.impl d⟩ : Located Stmt) ∧
    S3.WrittenDeclaration f s.implOwner r.span d r.declaration ∧
    b.extract r.span.startByte r.span.endByte = (Stmt.impl d).spell.toByteArray
  typed : GeneralDeclarations.DeclarationChecked (S3.constructors f) (S3.roleCatalogue f) r.declaration

theorem every_actual_eligible_seat_reads_its_exact_typed_source_payload
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (direct : WrittenListSeat f c s) :
    ∃ row, readSeatOriginal b q s = some row ∧ ReadSeatEvidence b f q c s row := by
  obtain ⟨p,ss,run,exactRoster⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
  have allowed := (exactRoster.membership s).mpr direct
  obtain ⟨rr,d,v,roleAt,implAt,rMeth,dMeth,name,head,rank⟩ := direct
  obtain ⟨loc,locHit,payload⟩ := Option.map_eq_some_iff.mp implAt
  have original : f.rows[s.implOwner]? = some (⟨loc.span,.impl d⟩ : Located Stmt) := by
    cases loc
    simp_all
  obtain ⟨row,hit,src,ord,span,written⟩ :=
    exactRoster.prepared.declarations.forward _ _ _ original
  have rawRank : s.ordinal = I116.priorImplCount f s.implOwner := rank
  have byOrdinal : p.declarations[s.ordinal]? = some row := rawRank.symm ▸ hit
  have roleCode : row.declaration.role = key s.roleOwner := by
    obtain ⟨i,r,h,role,_,_,code,_,_,_,_,_⟩ := written
    have pos := two_written_positions_of_same_role_name_agree auth.2.1
      role.1 roleAt (role.2.trans name)
    exact code.trans (congrArg key pos)
  have originalRow : f.rows[s.implOwner]? = some (⟨row.span,.impl d⟩ : Located Stmt) := by
    rwa [span]
  refine ⟨row,?_,⟨⟨rr,d,v,roleAt,implAt,rMeth,dMeth,name,head,rank⟩,roleCode,
    ⟨src,ord.trans rawRank.symm⟩,⟨d,originalRow,?_,auth.2.2 _ _ originalRow⟩,
    exactRoster.prepared.declarations.checked row (List.mem_of_getElem? byOrdinal)⟩⟩
  · simp [readSeatOriginal,run,allowed,byOrdinal]
  · rwa [span]

theorem original_seat_read_succeeds_iff_real_written_eligibility
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat}
    (auth : AuthoredFile b f) (call : CallAt f q c) :
    (readSeatOriginal b q s).isSome = true ↔ WrittenListSeat f c s := by
  constructor
  · intro someRow
    obtain ⟨p,ss,run,exactRoster⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
    by_cases mem : s ∈ ss
    · exact (exactRoster.membership s).mp mem
    · simp [readSeatOriginal,run,mem] at someRow
  · intro written
    obtain ⟨row,got,_⟩ := every_actual_eligible_seat_reads_its_exact_typed_source_payload auth call written
    simp [got]

theorem any_successful_original_seat_read_has_the_exact_source_payload
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (read : readSeatOriginal b q s = some r) :
    ReadSeatEvidence b f q c s r := by
  have yes : (readSeatOriginal b q s).isSome = true := by simp [read]
  have direct := (original_seat_read_succeeds_iff_real_written_eligibility auth call).mp yes
  obtain ⟨other,hit,evidence⟩ := every_actual_eligible_seat_reads_its_exact_typed_source_payload auth call direct
  exact (Option.some.inj (hit.symm.trans read)) ▸ evidence

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
