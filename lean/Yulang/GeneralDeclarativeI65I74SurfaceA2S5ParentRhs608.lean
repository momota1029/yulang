import Yulang.GeneralDeclarativeI65I74SurfaceA2S5WhereSettlement608
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputReference607

/-! A later parent RHS reads only its written literal or its own
settled output-only binder. It never reads the numeric S2 slot as a binder. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5
open SurfaceA1Goal570 (Located key)
open GeneralDeclarationPatterns (Pattern)

def resolveParentRhs (v : WhereValue) : Pattern → Option Nat
  | .app ctor [] => some ctor
  | .var binder => v.lookup binder
  | _ => none

structure ParentRhs where
  child : PostedLiteral
  settlement : WhereValue
  equation : GeneralDeclarations.Equation
  source : S2.Reservation
  ctor : Nat
  deriving DecidableEq, Repr

def readParentRhs (b : ByteArray) (q : Nat) : Option ParentRhs := do
  let (x,v) ← readSettlement b q
  let (p,_) ← rosterOriginal b q
  let row ← p.declarations[x.input.child.demand.parent.ordinal]?
  let [rhs] := row.declaration.associated | none
  let ctor ← resolveParentRhs v rhs.rhs
  let r ← S2.readReservation p.scheme.originalPrefix x.input.child.demand.parent.implOwner .implResult
  return ⟨x,v,rhs,r,ctor⟩

def WrittenParentValue (f : File) (parent : Nat) (whereClause : Where)
    (piece : TypePiece) (rhs : Pattern) (v : WhereValue) (ctor : Nat) : Prop :=
  match piece with
  | .named n => ∃ i, S3.EnumAt f n i ∧ ctor = key i ∧ rhs = .app (key i) []
  | .outVar n => whereClause.expected = .outVar n ∧ rhs = .var (key parent+1) ∧
      v = .capture (key parent+1) ctor

structure ExactParentRhs (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (p : Prepared) (plan : ParentRhs) : Prop where
  settled : ExactSettlement b f q c p plan.child plan.settlement
  written : ∃ w d row o,
    p.declarations[plan.child.input.child.demand.parent.ordinal]? = some row ∧
    f.rows[plan.child.input.child.demand.parent.implOwner]? = some (⟨row.span,.impl d⟩ : Located Stmt) ∧
    d.whereClause = some w ∧ d.output = some o ∧
    row.declaration.associated = [plan.equation] ∧
    S3.WrittenSite f plan.child.input.child.demand.parent.implOwner row.span
      .implRhs plan.equation.id o.rhs.spell ∧
    WrittenParentValue f plan.child.input.child.demand.parent.implOwner
      w o.rhs plan.equation.rhs plan.settlement plan.ctor
  reservation : S2.readReservation p.scheme.originalPrefix
    plan.child.input.child.demand.parent.implOwner .implResult = some plan.source
  token : plan.source.mark.span.startByte = plan.equation.id
  fresh : notOldInputSlot f q plan.source.id
  notChild : plan.source.id ≠ plan.child.outputSlot
  notWhereSite : plan.source.id ≠ plan.child.input.whereSite.id

private theorem found_reservation {f : File} {q : Nat} {c : Call} {p : S2.Prefix}
    (old : S2.ExactPrefix f q c p) {owner : Nat} {kind : S2.OutputKind} {r : S2.Reservation}
    (read : S2.readReservation p owner kind = some r) :
    r ∈ S2.sourceReservations f ∧ r.source = owner ∧ r.kind = kind := by
  have present := List.mem_of_find?_eq_some read
  rw [old.2.2.2.2.2.2.2.2.1] at present
  have keys := List.find?_some read
  exact ⟨present,of_decide_eq_true keys⟩

private theorem the_child_and_parent_are_different_actual_impls
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {child : PreHead.Ground.ChildReceipt}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (read : PreHead.Ground.readSoleOrdinaryChild b q = some child) :
    child.demand.parent.implOwner ≠ child.row.source := by
  obtain ⟨_,_,w,_,k,_,_,_,_,_,_,_,_,whereD,_,candidate,rigid,_,d,row,_⟩ :=
    PreHead.Ground.computed_child_receipt_certifies_its_own_written_payload auth call read
  obtain ⟨pr,pre,_,_,_,receipt,_⟩ := whereD
  obtain ⟨parent,loc,hw⟩ := receipt.body
  have shape := (S3.grammar_supplies_all_local_names_and_shapes auth.2.1
    (S3.written_impl_is_scoped auth.2.1 loc)).whereHead w hw
  obtain ⟨leaf,atLeaf,_,_,expect⟩ := candidate
  have ground : ∃ n, leaf.head = .named n := by
    cases h : leaf.head with
    | list v => simp [WrittenExpected,h,rigid] at expect
    | named n => exact ⟨n,rfl⟩
  obtain ⟨n,head⟩ := ground
  intro physical
  have atParent : atStmt f child.demand.parent.implOwner = some (.impl parent) := by simp [atStmt,loc]
  rw [physical,row.1] at atParent
  have same := Stmt.impl.inj (Option.some.inj (atParent.symm.trans atLeaf))
  subst leaf
  rw [shape] at head
  contradiction

theorem the_actual_parent_rhs_uses_its_own_settled_clause_and_original_reservation
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat}
    {x : PostedLiteral} {v : WhereValue} {d : Impl} {o : Output}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (roster : rosterOriginal b q = some (p,ss)) (ex : ExactOriginalRoster b f q c p ss)
    (settle : readSettlement b q = some (x,v)) (settled : ExactSettlement b f q c p x v)
    (childRead : PreHead.Ground.readSoleOrdinaryChild b q = some x.input.child)
    (parentAt : atStmt f x.input.child.demand.parent.implOwner = some (.impl d))
    (hasOutput : d.output = some o) :
    ∃ plan, readParentRhs b q = some plan ∧ plan.child = x ∧ plan.settlement = v ∧
      ExactParentRhs b f q c p plan := by
  obtain ⟨w,row,_,demand,rowAt,_,_,_,_,_,value⟩ := settled.clause
  obtain ⟨other,pre,_,_,_,receipt,_⟩ := demand
  have sameRow := Option.some.inj (pre.sameTypedRow.symm.trans rowAt)
  subst other
  obtain ⟨actual,loc,whereAt⟩ := receipt.body
  have parent : atStmt f x.input.child.demand.parent.implOwner = some (.impl actual) := by simp [atStmt,loc]
  have same := Stmt.impl.inj (Option.some.inj (parent.symm.trans parentAt))
  subst actual
  obtain ⟨other,otherLoc,decl,_⟩ := pre.root.payload.written
  have atOther : atStmt f x.input.child.demand.parent.implOwner = some (.impl other) := by simp [atStmt,otherLoc]
  have same := Stmt.impl.inj (Option.some.inj (atOther.symm.trans parentAt))
  subst other
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,associated⟩ := decl
  rw [S3.WrittenAssociated,hasOutput] at associated
  obtain ⟨eqn,rows,_,rhs,site⟩ := associated
  have exPrefix := ex.prepared.scheme.prefixExact
  obtain ⟨r,findR,_,_,_,token,_,_,_⟩ :=
    S3.same_source_equation_has_one_physical_reservation (k := .implResult) exPrefix site
  obtain ⟨atR,source,kind⟩ := found_reservation exPrefix findR
  have fresh := (S2.reference_reservations_never_use_old_input_and_match_written_site call atR).1
  obtain ⟨childR,childOwner,_⟩ := found_reservation exPrefix settled.written.source.writerRead
  obtain ⟨whereR,_,whereKind⟩ := found_reservation exPrefix settled.written.source.whereRead
  have different := the_child_and_parent_are_different_actual_impls auth call childRead
  have distinct : r.id ≠ x.outputSlot := by
    rw [settled.written.reserved]
    intro id
    have eq := (S2.reference_reservations_separate_actual_source_keys atR childR id).1
    exact different (source.symm.trans (eq.trans childOwner))
  have differentWhere : r.id ≠ x.input.whereSite.id := by
    intro id
    have eq := (S2.reference_reservations_separate_actual_source_keys atR whereR id).2
    rw [kind,whereKind] at eq
    contradiction
  suffices claim : ∃ ctor, resolveParentRhs v eqn.rhs = some ctor ∧
      WrittenParentValue f x.input.child.demand.parent.implOwner w o.rhs eqn.rhs v ctor by
    obtain ⟨ctor,resolve,original⟩ := claim
    refine ⟨⟨x,v,eqn,r,ctor⟩,?_,rfl,rfl,⟨settled,⟨w,d,row,o,rowAt,loc,whereAt,hasOutput,rows,
      site,original⟩,findR,token,fresh,distinct,differentWhere⟩⟩
    simp [readParentRhs,settle,roster,rowAt,rows,resolve,findR]
  cases rhsShape : o.rhs with
  | named n =>
    rw [rhsShape] at rhs
    obtain ⟨i,atEnum,typed⟩ := rhs
    exact ⟨key i,by simp [typed,resolveParentRhs],by simp only [WrittenParentValue]; exact ⟨i,atEnum,rfl,typed⟩⟩
  | outVar n =>
    have grammar := S3.grammar_supplies_all_local_names_and_shapes auth.2.1
      (S3.written_impl_is_scoped auth.2.1 loc)
    obtain ⟨orig,whereAt',sameVar⟩ := grammar.associatedBinder o n hasOutput rhsShape
    have eq := Option.some.inj (whereAt'.symm.trans whereAt)
    subst orig
    rw [rhsShape] at rhs
    have typed : eqn.rhs = .var (key x.input.child.demand.parent.implOwner+1) := rhs
    cases v with
    | equalClosed j =>
      obtain ⟨⟨name,i,isNamed,_,_⟩,_,_⟩ := value
      rw [sameVar] at isNamed
      contradiction
    | capture binder ctor =>
      obtain ⟨_,keyIs,_,_⟩ := value
      refine ⟨ctor,by simp [resolveParentRhs,typed,WhereValue.lookup,keyIs],?_⟩
      simp only [WrittenParentValue]
      exact ⟨sameVar,typed,by rw [keyIs]⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
