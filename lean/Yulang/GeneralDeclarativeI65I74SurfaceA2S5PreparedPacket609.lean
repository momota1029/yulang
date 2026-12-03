import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectWire609

/-! A real pre-output Packet made from the freshly read prepared
program. This is a source-context bridge, not a resolution proof. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
open SurfaceA2Goal594 S1 S1.File596 S4 S5 PreHead
open SurfaceA1Goal570 (key listKey labelKey receiverType)
open GeneralDeclarationPatterns (ParameterKind)
open GeneralSourceMetadataRows291 (Source Row)
open GeneralSourceMetadataRoles291 (RoleRow)
open GeneralSourceMetadataBundle291 (SourceBundle)
open GeneralDeclarativeWitnessDeclaredState357 (Current)
open RetainedFull445 (FullProblem)
open InputCoordinates475 (registryAt rawAt)

private def noUnfolding : GeneralDeclarativeWitnessSparseVariance357.Source 0 0 0 :=
  ⟨[],Fin.elim0,Fin.elim0⟩

private def noUnfoldingGraph : GeneralDeclarativeWitnessSparseVariance357.Made noUnfolding :=
  ⟨⟨Fin.elim0,Fin.elim0⟩,rfl,fun i => i.elim0,by
    refine ⟨by simp [noUnfolding],by simp [noUnfolding],fun i => i.elim0,by rfl⟩⟩

def constructorRow (n : Nat) (args : List ParameterKind) : Row :=
  ⟨n,some ⟨args,n⟩,.unclassified⟩

def rolesRow (i : Nat) (r : Role) : RoleRow := by
  let output : List (Nat × Option Yulang.Roles.Term) :=
    r.out.toList.map fun name => (labelKey name,none)
  refine ⟨key i,1,output,?_⟩
  intro name rhs found
  obtain ⟨n,_,e⟩ := List.mem_map.mp found
  have no : (none : Option Yulang.Roles.Term) = some rhs := congrArg Prod.snd e
  contradiction

def originalConstructors (f : File) : Source :=
  ⟨.absent,constructorRow listKey [.type] ::
    (I116.positions f).filterMap fun i =>
      match atStmt f i with
      | some (.enum _ _) => some (constructorRow (key i) [])
      | _ => none⟩

def writtenBundle (p : Prepared) : SourceBundle :=
  let f := p.origins.file
  let s := originalConstructors f
  ⟨s,s,⟨0,((I116.positions f).filterMap (I116.authoredRoleAt f)).map
    fun (i,r) => rolesRow i r⟩,p.declarations.map S3.TypedRow.declaration⟩

def makeCurrent (p : Prepared) : Current :=
  ⟨⟨0,0,0,noUnfolding,noUnfoldingGraph,writtenBundle p⟩,raw p.scheme,[]⟩

def packetForPrepared (p : Prepared) (q i : Nat) : Packet :=
  let core : GeneralDeclarativeI65.State := ⟨makeCurrent p,[],[],[]⟩
  let base : I72.State := ⟨core,⟨fun _ _ _ _ => none⟩⟩
  let slot := receiverType q
  let problem : FullProblem := ⟨⟨base,[]⟩,⟨[q],⟨key i,[⟨slot,slot,slot⟩],[]⟩⟩⟩
  ⟨p.origins.file,q,problem⟩

/-- The pre-write assembler needs a unique ordinary seat. It does not
require output agreement or a selected dictionary/result trace. The
explicit independent role check binds the role ordinal. -/
def lowerOriginalPacket (b : ByteArray) (q : Nat) : Option Packet := do
  let (p,seats) ← rosterOriginal b q
  let [s] := seats | none
  let f := p.origins.file
  let .call c ← atStmt f q | none
  let [(i,_)] := I116.eligibleRoles f c | none
  if s.roleOwner == i then some (packetForPrepared p q i) else none

theorem actual_prepared_context_assembles_its_own_source_packet
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {s : Seat} {r : Role}
    (call : CallAt f q c) (roster : rosterOriginal b q = some (p,[s]))
    (ex : ExactOriginalRoster b f q c p [s]) (one : I116.eligibleRoles f c = [(s.roleOwner,r)]) :
    lowerOriginalPacket b q = some (packetForPrepared p q s.roleOwner) ∧
    I116.SourcePacket f q c (packetForPrepared p q s.roleOwner) ∧
    rawAt (packetForPrepared p q s.roleOwner).problem = raw p.scheme ∧
    registryAt (packetForPrepared p q s.roleOwner).problem =
      p.declarations.map S3.TypedRow.declaration := by
  have ofFile := ex.prepared.fromSource.1
  have realCall : atStmt f q = some (.call c) := call
  have prefixExact := ex.prepared.scheme.prefixExact
  have written : (I116.authoredEntries f).mapM (typedDecl f) =
      some (registryAt (packetForPrepared p q s.roleOwner).problem) := ex.prepared.declarations.interface
  exact ⟨by simp [lowerOriginalPacket,roster,ofFile,realCall,one],⟨ofFile,rfl,⟨s.roleOwner,r,one,rfl⟩,
    rfl,rfl,rfl,rfl,written,rfl,prefixExact.2.2.1,prefixExact.2.2.2.2.1⟩,rfl,rfl⟩

theorem successful_original_packet_has_the_exact_live_prewrite_context
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {out : Packet}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (run : lowerOriginalPacket b q = some out) :
    ∃ p s, rosterOriginal b q = some (p,[s]) ∧ ExactOriginalRoster b f q c p [s] ∧
      out = packetForPrepared p q s.roleOwner ∧ I116.SourcePacket f q c out ∧
      rawAt out.problem = raw p.scheme ∧
      registryAt out.problem = p.declarations.map S3.TypedRow.declaration := by
  obtain ⟨p,ss,roster,ex⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
  have ofFile := ex.prepared.fromSource.1
  have callAt : atStmt f q = some (.call c) := call
  cases ss with
  | nil => simp [lowerOriginalPacket,roster] at run
  | cons s tail =>
    cases tail with
    | cons second rest => simp [lowerOriginalPacket,roster] at run
    | nil =>
      cases eligible : I116.eligibleRoles f c with
      | nil => simp [lowerOriginalPacket,roster,ofFile,callAt,eligible] at run
      | cons h rest =>
        cases rest with
        | cons next more => simp [lowerOriginalPacket,roster,ofFile,callAt,eligible] at run
        | nil =>
          obtain ⟨role,r⟩ := h
          by_cases owner : s.roleOwner = role
          · subst role
            obtain ⟨ok,source,rawEq,registry⟩ := actual_prepared_context_assembles_its_own_source_packet
              call roster ex eligible
            have same := Option.some.inj (ok.symm.trans run)
            subst out
            exact ⟨p,s,roster,ex,rfl,source,rawEq,registry⟩
          · simp [lowerOriginalPacket,roster,ofFile,callAt,eligible,owner] at run


private theorem accepted_source_seat_has_an_eligible_original_role
    {f : File} {c : Call} {s : Seat}
    (written : WrittenListSeat f c s) :
    ∃ role, (s.roleOwner,role) ∈ I116.eligibleRoles f c := by
  obtain ⟨r,d,_,roleAt,implAt,roleMethod,implMethod,roleName,head,_⟩ := written
  obtain ⟨rrow,hit,tag⟩ := Option.map_eq_some_iff.mp roleAt
  have rentry : (s.roleOwner,r) ∈ (I116.positions f).filterMap (I116.authoredRoleAt f) :=
    List.mem_filterMap.mpr ⟨s.roleOwner,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1,
      by simp [I116.authoredRoleAt,hit,tag]⟩
  obtain ⟨located,atLoc,implTag⟩ := Option.map_eq_some_iff.mp implAt
  have physical : f.rows[s.implOwner]? =
      some (⟨located.span,.impl d⟩ : SurfaceA1Goal570.Located Stmt) := by
    cases located
    simp_all
  let e : Entry := ⟨I116.priorImplCount f s.implOwner,s.implOwner,located.span,d⟩
  have entry : e ∈ I116.authoredEntries f :=
    List.mem_filterMap.mpr ⟨s.implOwner,List.mem_range.mpr (List.getElem?_eq_some_iff.mp physical).1,
      S3.written_impl_entry_at physical⟩
  have applicable : I116.appliesToReceiver r.name c.method e = true := by
    simp [I116.appliesToReceiver,e,roleName,implMethod,head,isListHead]
  exact ⟨r,List.mem_filter.mpr ⟨rentry,Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr roleMethod,List.any_eq_true.mpr ⟨e,entry,applicable⟩⟩⟩⟩

theorem a_positive_original_pick_supplies_the_packet_role_without_output_data
    {f : File} {c : Call} {picked : Pick} {s : Seat}
    (source : I116.sourceHeadPick f c = some picked) (written : WrittenListSeat f c s) :
    ∃ role, I116.eligibleRoles f c = [(s.roleOwner,role)] := by
  obtain ⟨r,mem⟩ := accepted_source_seat_has_an_eligible_original_role written
  unfold I116.sourceHeadPick at source
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at mem
  | cons h rest =>
    cases rest with
    | cons next tail => simp [roles] at source
    | nil =>
      rw [roles] at mem
      have same : (s.roleOwner,r) = h := List.mem_singleton.mp mem
      subst h
      exact ⟨r,rfl⟩

theorem positive_i116_and_actual_singleton_roster_share_the_original_packet
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {picked : Pick} {p : Prepared} {s : Seat}
    (call : CallAt f q c) (pick : I116.sourceHeadPick f c = some picked)
    (roster : rosterOriginal b q = some (p,[s])) (ex : ExactOriginalRoster b f q c p [s]) :
    lowerOriginalPacket b q = some (packetForPrepared p q s.roleOwner) ∧
    I116.SourcePacket f q c (packetForPrepared p q s.roleOwner) ∧
    rawAt (packetForPrepared p q s.roleOwner).problem = raw p.scheme := by
  have written := (ex.membership s).mp (by simp)
  obtain ⟨r,one⟩ := a_positive_original_pick_supplies_the_packet_role_without_output_data pick written
  obtain ⟨run,exact,rawEq,_⟩ := actual_prepared_context_assembles_its_own_source_packet call roster ex one
  exact ⟨run,exact,rawEq⟩
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
