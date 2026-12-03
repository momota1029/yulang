import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseBoundary608

/-! Recover an actually childless declaration from the ordinary root
guard. An absent child fit, an ambiguous root and a recursive stop are
not evidence of an absent written clause. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S4 S5 PreHead
open SurfaceA1Goal570 (Located)

structure DirectRootRead where
  seat : Seat
  row : S3.TypedRow
  deriving DecidableEq, Repr

def readDirectRoot (b : ByteArray) (q : Nat) : Option DirectRootRead := do
  let .ordinaryProbe (.noWrittenWhere seat) ← guardOriginalFirstProbe b q | none
  let (p,_) ← rosterOriginal b q
  let row ← p.declarations[seat.ordinal]?
  return ⟨seat,row⟩

structure ExactDirectRoot (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (got : DirectRootRead) : Prop where
  guarded : guardOriginalFirstProbe b q = some (.ordinaryProbe (.noWrittenWhere got.seat))
  pre : PreInspectionSource b f q c p got.seat got.row
  source : ∃ d, f.rows[got.seat.implOwner]? = some (⟨got.row.span,.impl d⟩ : Located Stmt) ∧
    S3.WrittenDeclaration f got.seat.implOwner got.row.span d got.row.declaration ∧
    d.whereClause = none
  noDemand : got.row.declaration.requirements = [] ∧ got.row.declaration.outputBinders = []

def ScopedOriginalChildlessRoot609 : Prop :=
  ∀ b f q c got, AuthoredFile b f → CallAt f q c → readDirectRoot b q = some got →
    ∃ p, rosterOriginal b q = some (p,[got.seat]) ∧ ExactDirectRoot b f q c p got

theorem actual_childless_guard_recovers_the_original_no_where_declaration
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {seat : Seat}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (passed : guardOriginalFirstProbe b q = some (.ordinaryProbe (.noWrittenWhere seat))) :
    ∃ p got, rosterOriginal b q = some (p,[seat]) ∧
      readDirectRoot b q = some got ∧ got.seat = seat ∧ ExactDirectRoot b f q c p got := by
  obtain ⟨p,ss,_,_,h,roster,_,_,_,observed,exact⟩ :=
    original_file_root_gate_precedes_the_ordinary_first_probe b f q c auth call
  have same := Option.some.inj (observed.symm.trans passed)
  subst h
  have fact := exact.2.2.1
  obtain ⟨sameSeats,row,d,pre,atDecl,noWhere⟩ := fact
  subst ss
  obtain ⟨orig,loc,wrote,_⟩ := pre.root.payload.written
  have known : atStmt f seat.implOwner = some (.impl orig) := by simp [atStmt,loc]
  have eq := Stmt.impl.inj (Option.some.inj (known.symm.trans atDecl))
  subst d
  have noDemand := outputless_authored_seat_does_not_acquire_a_where_obligation
    pre.root.payload known noWhere
  let got : DirectRootRead := ⟨seat,row⟩
  refine ⟨p,got,roster,?_,rfl,⟨passed,pre,⟨orig,loc,wrote,noWhere⟩,noDemand⟩⟩
  simp [readDirectRoot,passed,roster,pre.sameTypedRow,got]

theorem unchanged_scoped_original_childless_root_holds : ScopedOriginalChildlessRoot609 := by
  intro b f q c got auth call ran
  cases probe : guardOriginalFirstProbe b q with
  | none => simp [readDirectRoot,probe] at ran
  | some r =>
    cases r with
    | stopsAtRecursiveRoot d o s => simp [readDirectRoot,probe] at ran
    | ordinaryProbe prior =>
      cases prior with
      | noUniqueRoot => simp [readDirectRoot,probe] at ran
      | noChildHead d => simp [readDirectRoot,probe] at ran
      | inspected d o a => simp [readDirectRoot,probe] at ran
      | noWrittenWhere seat =>
        obtain ⟨p,actual,roster,read,owner,exact⟩ :=
          actual_childless_guard_recovers_the_original_no_where_declaration auth call probe
        have same := Option.some.inj (read.symm.trans ran)
        subst actual
        exact ⟨p,owner.symm ▸ roster,exact⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
