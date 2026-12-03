import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectRoot609

/-! No-output keeps the original fit; a direct enum writes only the
actual owner's existing implResult reservation. No settlement or grant. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 PreHead PostOutput
open SurfaceA1Goal570 (Located key labelKey)

inductive DirectAction where
  | noOutput
  | literal (equation : GeneralDeclarations.Equation) (writer : S2.Reservation)
      (address observed : Nat)
  deriving DecidableEq, Repr

structure DirectResult where
  root : DirectRootRead
  callOwner : Nat
  action : DirectAction
  deriving DecidableEq, Repr

def readDirectResult (b : ByteArray) (q : Nat) : Option DirectResult := do
  let original ← readDirectRoot b q
  let (p,_) ← rosterOriginal b q
  match original.row.declaration.associated with
  | [] => return ⟨original,q,.noOutput⟩
  | [eqn] =>
    let .app ctor [] := eqn.rhs | none
    let writer ← S2.readReservation p.scheme.originalPrefix original.seat.implOwner .implResult
    let address := (raw p.scheme).equations.length
    let graph := appendLiteral p.scheme writer.id ctor
    let row ← graph.equations[address]?
    let newValue ← readNullary (overwriteLiteral p.leastModel row.left ctor row.left).1
    return ⟨original,q,.literal eqn writer address newValue⟩
  | _ => none

def ExactDirectAction (f : File) (q : Nat) (p : Prepared) (got : DirectRootRead)
    (d : Impl) : DirectAction → Prop
  | .noOutput =>
    d.output = none ∧ got.row.declaration.associated = [] ∧
    GeneralDeclarativeHead320.Models (raw p.scheme) p.leastModel
  | .literal e r addr observed =>
    ∃ o name i, d.output = some o ∧ o.rhs = .named name ∧ S3.EnumAt f name i ∧
      got.row.declaration.associated = [e] ∧ e.name = labelKey o.name ∧ e.rhs = .app (key i) [] ∧
      S3.WrittenSite f got.seat.implOwner got.row.span .implRhs e.id o.rhs.spell ∧
      S2.readReservation p.scheme.originalPrefix got.seat.implOwner .implResult = some r ∧
      r.source = got.seat.implOwner ∧ r.implOrdinal = got.seat.ordinal ∧
      r.mark.span.startByte = e.id ∧ notOldInputSlot f q r.id ∧
      addr = (raw p.scheme).equations.length ∧
      (appendLiteral p.scheme r.id (key i)).equations[addr]? = some (literalRow r.id (key i)) ∧
      GeneralDeclarativeHead320.Models (appendLiteral p.scheme r.id (key i))
        (overwriteLiteral p.leastModel r.id (key i)) ∧
      readNullary (overwriteLiteral p.leastModel r.id (key i) r.id).1 = some observed ∧
      observed = key i

structure ExactDirectResult (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (result : DirectResult) : Prop where
  exactRoot : ExactDirectRoot b f q c p result.root
  atCall : result.callOwner = q
  exactEffect : ∃ d, f.rows[result.root.seat.implOwner]? =
    some (⟨result.root.row.span,.impl d⟩ : Located Stmt) ∧
    d.whereClause = none ∧ ExactDirectAction f q p result.root d result.action

def ScopedOriginalDirectOutput609 : Prop :=
  ∀ b f q c got, AuthoredFile b f → CallAt f q c → readDirectRoot b q = some got →
    ∃ p result, rosterOriginal b q = some (p,[got.seat]) ∧ readDirectResult b q = some result ∧
      result.root = got ∧ ExactDirectResult b f q c p result

theorem unchanged_original_direct_output_holds : ScopedOriginalDirectOutput609 := by
  intro b f q c got auth call read
  obtain ⟨p,roster,ex⟩ := unchanged_scoped_original_childless_root_holds b f q c got auth call read
  obtain ⟨d,loc,typed,noWhere⟩ := ex.source
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,out⟩ := typed
  have context := ex.pre.exactRoster.prepared
  cases shape : d.output with
  | none =>
    rw [S3.WrittenAssociated,shape] at out
    exact ⟨p,⟨got,q,.noOutput⟩,roster,by simp [readDirectResult,read,roster,out],rfl,
      ⟨ex,rfl,d,loc,noWhere,shape,out,context.fitted⟩⟩
  | some output =>
    rw [S3.WrittenAssociated,shape] at out
    obtain ⟨e,rows,field,typedRhs,site⟩ := out
    cases rhs : output.rhs with
    | outVar var =>
      have facts := S3.grammar_supplies_all_local_names_and_shapes auth.2.1
        (S3.written_impl_is_scoped auth.2.1 loc)
      obtain ⟨w,atW,_⟩ := facts.associatedBinder _ _ shape rhs
      rw [noWhere] at atW
      contradiction
    | named name =>
      rw [rhs] at typedRhs
      obtain ⟨i,enumAt,rawEq⟩ := typedRhs
      have rawSource := context.scheme.prefixExact
      obtain ⟨r,hit,rSource,_,_,token,_,_,_⟩ :=
        S3.same_source_equation_has_one_physical_reservation (k := .implResult) rawSource site
      have mem := List.mem_of_find?_eq_some hit
      rw [rawSource.2.2.2.2.2.2.2.2.1] at mem
      have old := S2.reference_reservations_never_use_old_input_and_match_written_site call mem
      have exactOrd := (S2.reference_reservation_has_real_origin_and_exact_number mem).2.2.2.2.2
      obtain ⟨_,_,_,_,_,_,_,_,_,seatOrd⟩ := ex.pre.root.only.1
      have ordinal : r.implOrdinal = got.seat.ordinal := by
        rw [exactOrd,rSource]
        exact seatOrd.symm
      have model := literal_overwrite_models_the_actual_appended_graph rawSource context.fitted old.1
        (ctor := key i)
      have writtenAt := appended_literal_is_read_at_the_actual_last_raw_address p.scheme r.id (key i)
      let result : DirectResult := ⟨got,q,.literal e r (raw p.scheme).equations.length (key i)⟩
      refine ⟨p,result,roster,?_,rfl,
        ⟨ex,rfl,d,loc,noWhere,output,name,i,shape,rhs,enumAt,rows,field,rawEq,site,hit,rSource,
          ordinal,token,old.1,rfl,writtenAt,model,?_,rfl⟩⟩
      · simp [readDirectResult,read,roster,rows,rawEq,hit,writtenAt,literalRow,overwriteLiteral,
          readNullary,CommonNominalFullCarrier.nominal,result]
      · simp [overwriteLiteral,readNullary,CommonNominalFullCarrier.nominal]

theorem a_successful_direct_result_certifies_its_actual_original_output
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {result : DirectResult}
    (auth : AuthoredFile b f) (call : CallAt f q c) (run : readDirectResult b q = some result) :
    ∃ p, rosterOriginal b q = some (p,[result.root.seat]) ∧ ExactDirectResult b f q c p result := by
  cases h : readDirectRoot b q with
  | none => simp [readDirectResult,h] at run
  | some got =>
    obtain ⟨p,actual,roster,equalRun,origin,exact⟩ :=
      unchanged_original_direct_output_holds b f q c got auth call h
    have same := Option.some.inj (equalRun.symm.trans run)
    subst actual
    exact ⟨p,origin.symm ▸ roster,exact⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
