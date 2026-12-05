import Yulang.GeneralDeclarativeI65I74SurfaceA2I134WhereRoster654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def entryRoleBlocks (e : ReadEntry) : List Block :=
  e.core.filter (fun b => b.text.startsWith "role ")

def binaryStaticImpls (s : LoadedMethods) : List ImplMethods :=
  s.impls.filter (fun m => m.arity == 2)

structure WhereInput654 where
  source : InputRead
  receiver : Shape
  rows : List WhereCandidate654
  deriving DecidableEq, Repr

def WhereInput654.visible (p : WhereInput654) : List (HeadRead × List WhereAt) :=
  (p.rows.filter (fun w => w.head.head.visibility.visible)).map fun w => (w.head,w.clauses)

def originalWhereInput (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) : Option WhereInput654 := do
  let e ← readEntry files q.path
  let p ← guardedInput files q
  let rs ← (entryRoleBlocks e).mapM fun b => readEntryRole b.text
  let cs ← (binaryStaticImpls m.methods).mapM (readOneWhereCandidate e rs p.argument)
  if cs.map (·.head) = p.loaded ∧ m.call = p.argument.call ∧ m.callSite = p.argument.callSite then
    let shape ← readReceiverShape e p.argument.call.receiver
    return ⟨p,shape,cs⟩
  else none

/-- All recognized loaded binary rows and all original row heads are
matched in their authored order, including hidden rows. The scope
neither takes an elected candidate nor discards a where-difficult row. -/
def WhereInputWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) (p : WhereInput654) : Prop :=
  SourceIngress files q p.source ∧
  p.rows.map (·.head) = p.source.loaded ∧
  m.call = p.source.argument.call ∧ m.callSite = p.source.argument.callSite ∧
  ∃ e rs, EntryReadWritten files q.path e ∧ EntryRolesWritten (entryRoleBlocks e) rs ∧
    Corresponds (WhereCandidateWritten e rs p.source.argument) (binaryStaticImpls m.methods) p.rows ∧
    ReceiverShapeWritten e p.source.argument.call.receiver p.receiver

theorem original_where_input_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (m : OriginalStatic654) (p : WhereInput654) :
    originalWhereInput files q m = some p ↔ WhereInputWritten files q m p := by
  constructor
  · intro run
    unfold originalWhereInput at run
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨e,entry,a,ingress,rs,roles,cs,rows,rest⟩ := run
    split at rest
    · rename_i same
      obtain ⟨x,body,doneq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj doneq
      have listed := (map_read_exact _ _ (one_where_candidate_exact e rs a.argument)
        (binaryStaticImpls m.methods) cs).mp rows
      exact ⟨(source_ingress_exact _ _ _).mp ingress,same.1,same.2.1,same.2.2,
        e,rs,(direct_entry_exact _ _ _).mp entry,(role_inventory_exact _ _).mp roles,
        listed,(receiver_shape_exact _ _ _).mp body⟩
    · contradiction
  · rintro ⟨src,eq,call,span,e,rs,entry,roles,rows,recv⟩
    have rsRead := (role_inventory_exact _ _).mpr roles
    have csRead := (map_read_exact _ _ (one_where_candidate_exact e rs p.source.argument)
        (binaryStaticImpls m.methods) p.rows).mpr rows
    have rd := (receiver_shape_exact _ _ _).mpr recv
    cases p
    simp [originalWhereInput,(direct_entry_exact _ _ _).mpr entry,
      (source_ingress_exact _ _ _).mpr src,rsRead,csRead,eq,call,span,rd]

theorem visible_where_heads (p : WhereInput654) (roots : p.rows.map (·.head) = p.source.loaded) :
    p.visible.map Prod.fst = p.source.visible := by
  unfold InputRead.visible
  rw [← roots]
  simp [WhereInput654.visible,List.filter_map,List.map_map,Function.comp_def]

theorem visible_where_candidate_exact (p : WhereInput654) (h : HeadRead) (w : List WhereAt) :
    (h,w) ∈ p.visible ↔
    ∃ row ∈ p.rows, row.head = h ∧ row.clauses = w ∧ visibleBinder row.head := by
  constructor
  · intro m
    obtain ⟨row,mem,same⟩ := List.mem_map.mp m
    obtain ⟨r,vis⟩ := List.mem_filter.mp mem
    obtain ⟨hEq,wEq⟩ := Prod.mk.inj same
    have tested : visibleBinder row.head := by
      cases e : row.head.head.visibility <;> simp_all [visibleBinder,Visibility.visible]
    exact ⟨row,r,hEq,wEq,tested⟩
  · rintro ⟨row,r,rfl,rfl,vis⟩
    have tested : row.head.head.visibility.visible = true := by
      cases e : row.head.head.visibility <;> simp_all [visibleBinder,Visibility.visible]
    exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨r,tested⟩,rfl⟩

def WherePreludeAgrees (p : PreludePacket) (d : WhereInput654) : Prop :=
  p.source.consumer.binding = d.source.argument.call.binding ∧
  p.source.consumer.method = d.source.argument.call.method ∧
  readRecNames d.source.argument.call.receiver =
    some (p.source.consumer.callee,p.source.consumer.argument) ∧
  renumberReceiver p.graph.actualItem d.receiver =
    shapeAtRead p.graph d.source.argument.call.receiver

instance (p : PreludePacket) (d : WhereInput654) : Decidable (WherePreludeAgrees p d) := by
  unfold WherePreludeAgrees; infer_instance

structure ScopedTypedWhere654 where
  statics : OriginalStatic654
  inputs : WhereInput654
  prelude : PreludePacket
  decision : OriginalElection
  deriving DecidableEq, Repr

inductive ScopeResult654 where
  | staticRejected (p : OriginalStatic654)
  | elected (p : ScopedTypedWhere654)
  deriving DecidableEq, Repr

/-- Negative static diagnostics are checked before demanding successful
argument elaboration, a producer release, or a candidate. The clean
branch selects using all original visible where rosters. It stops at
selection; associated output and dictionary synthesis are separate. -/
def runScopedWhere (files : List OriginalFile) (q : OriginalOccurrence) : Option ScopeResult654 := do
  let st ← readOriginalStatic files q
  if st.faults.isEmpty then
    let p ← originalWhereInput files q st
    let pr ← runPrelude files q
    if WherePreludeAgrees pr p then
      return .elected ⟨st,p,pr,whereElection p.receiver p.visible⟩
    else none
  else return .staticRejected st

def TypedElectionWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) : Prop :=
  StaticAnswerWritten files q p.statics ∧ p.statics.faults = [] ∧
  WhereInputWritten files q p.statics p.inputs ∧
  PreludeOriginWritten files q p.prelude ∧ WherePreludeAgrees p.prelude p.inputs ∧
  WhereElectionWritten p.inputs.receiver p.inputs.visible p.decision

def ScopedWhereResultWritten (files : List OriginalFile) (q : OriginalOccurrence) :
    ScopeResult654 → Prop
  | .staticRejected m => StaticAnswerWritten files q m ∧ m.faults ≠ []
  | .elected p => TypedElectionWritten files q p

theorem scoped_where_sound (files : List OriginalFile) (q : OriginalOccurrence)
    (out : ScopeResult654) (run : runScopedWhere files q = some out) :
    ScopedWhereResultWritten files q out := by
  unfold runScopedWhere at run
  obtain ⟨st,source,rest⟩ := Option.bind_eq_some_iff.mp run
  have stat := original_static_sound _ _ _ source
  split at rest
  · rename_i clean
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
    obtain ⟨e,ingress,pr,producer,joined⟩ := rest
    split at joined
    · rename_i agreement
      cases Option.some.inj joined
      exact ⟨stat,List.isEmpty_iff.mp clean,(original_where_input_exact _ _ _ _).mp ingress,
        (original_prelude_exact _ _ _).mp producer,agreement,(where_election_exact _ _ _).mp rfl⟩
    · contradiction
  · rename_i notClean
    cases Option.some.inj rest
    exact ⟨stat,fun h => notClean (List.isEmpty_iff.mpr h)⟩

theorem source_typed_where_at_recovered_graph (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (h : TypedElectionWritten files q p) :
    whereElection (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver) p.inputs.visible =
      p.decision := by
  obtain ⟨_,_,_,_,agreement,elected⟩ := h
  rw [← agreement.2.2.2,original_where_election_number_inert]
  exact (where_election_exact _ _ _).mpr elected

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
