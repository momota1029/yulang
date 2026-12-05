import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Plain653

set_option maxHeartbeats 1600000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

def EntryRoleWritten (s : String) (r : Role2) : Prop :=
  ∃ h tail, splitAll s "\n" = h::tail ∧ parseRole2 h tail = some r ∧ r.emit = s

theorem entry_role_exact (s : String) (r : Role2) :
    readEntryRole s = some r ↔ EntryRoleWritten s r := by
  constructor
  · intro haveRead
    unfold readEntryRole at haveRead
    split at haveRead
    next h tail blocks =>
      obtain ⟨role,read,output⟩ := Option.bind_eq_some_iff.mp haveRead
      split at output
      · rename_i eq
        cases Option.some.inj output
        exact ⟨h,tail,blocks,read,eq⟩
      · contradiction
    next => contradiction
  · rintro ⟨h,tail,blocks,read,eq⟩
    simp [readEntryRole,blocks,read,eq]

def PlainBodyWritten (m s : String) : Prop :=
  ∃ h line raw value, splitAll s "\n" = [h,line] ∧
    unframe line ("    our x." ++ m ++ " y = ") "" = some raw ∧
    parseBody raw = some (.string value) ∧ line = "    our x." ++ m ++ " y = " ++ (Body.string value).emit

theorem plain_body_exact (m s : String) : plainRowBody m s = true ↔ PlainBodyWritten m s := by
  constructor
  · intro got
    unfold plainRowBody at got
    split at got
    next h line blocks =>
      split at got
      next value found =>
        obtain ⟨raw,frame,body⟩ := Option.bind_eq_some_iff.mp found
        exact ⟨h,line,raw,value,blocks,frame,body,beq_iff_eq.mp got⟩
      next => contradiction
    next => contradiction
  · rintro ⟨h,line,raw,v,blocks,fr,body,eq⟩
    simp only [plainRowBody,blocks,fr]
    change (match parseBody raw with
      | some (.string string) => line == ("    our x." ++ m ++ " y = " ++ (Body.string string).emit)
      | _ => false) = true
    rw [body]
    exact beq_iff_eq.mpr eq

def PlainLoadedWritten (roles : List Role2) (a : ArgumentRead) (s : OriginalFile × Block) : Prop :=
  if implOfRole (normalizeHeader s.2) (roles.map (·.declaration.name)) then
    ∃ h role, HeadWritten s.1 s.2 h ∧ h.head.nominal = a.nominal ∧
      roles.filter (fun d => d.declaration.name == h.head.role) = [role] ∧
      (role.arity = 2 ∧ role.declaration.method = a.call.method ∧ role.declaration.types = [] ∧
        role.declaration.returns = "str") ∧ PlainBodyWritten a.call.method s.2.text
  else ∀ h, ¬ HeadWritten s.1 s.2 h

theorem plain_loaded_exact (roles : List Role2) (a : ArgumentRead) (s : OriginalFile × Block) :
    plainLoadedOK roles a s = true ↔ PlainLoadedWritten roles a s := by
  unfold plainLoadedOK PlainLoadedWritten
  cases rel : implOfRole (normalizeHeader s.2) (roles.map (·.declaration.name)) with
  | false =>
    simp only [rel,Bool.false_eq_true,ite_false]
    cases r : readHead s.1 s.2 with
    | none =>
      simp only [Option.isNone_none,true_iff]
      intro h hH
      have e := (head_exact _ _ _).mpr hH
      rw [r] at e
      contradiction
    | some h =>
      simp only [Option.isNone_some,Bool.false_eq_true,false_iff]
      intro no
      exact no h ((head_exact _ _ _).mp r)
  | true =>
    simp only [rel,ite_true]
    constructor
    · intro got
      cases r : readHead s.1 s.2 with
      | none => rw [r] at got; contradiction
      | some h =>
        rw [r] at got
        simp only [Bool.and_eq_true,beq_iff_eq] at got
        obtain ⟨⟨nom,checkRole⟩,body⟩ := got
        cases hu : unique (roles.filter (fun d => d.declaration.name == h.head.role)) with
        | none => rw [hu] at checkRole; contradiction
        | some role =>
          rw [hu] at checkRole
          simp only [Option.any, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checkRole
          exact ⟨h,role,(head_exact _ _ _).mp r,nom,(unique_exact _ _).mp hu,
            ⟨checkRole.1.1.1,checkRole.1.1.2,checkRole.1.2,checkRole.2⟩,
            (plain_body_exact _ _).mp body⟩
    · rintro ⟨h,role,read,nom,one,⟨ar,met,tys,out⟩,body⟩
      simp [(head_exact _ _ _).mpr read,nom,(unique_exact _ _).mpr one,
        ar,met,tys,out,(plain_body_exact _ _).mpr body]

/-- Exhaustive lexical inventory of entry multi-roles. Derived from
original blocks, not a list of role candidates supplied by a caller. -/
inductive EntryRolesWritten : List Block → List Role2 → Prop where
  | nil : EntryRolesWritten [] []
  | one {b bs r rs} : EntryRoleWritten b.text r → EntryRolesWritten bs rs →
      EntryRolesWritten (b::bs) (r::rs)

theorem role_inventory_exact (bs : List Block) (rs : List Role2) :
    bs.mapM (fun b => readEntryRole b.text) = some rs ↔ EntryRolesWritten bs rs := by
  constructor
  · intro read
    induction bs generalizing rs with
    | nil =>
      cases Option.some.inj read
      exact .nil
    | cons b bs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
      obtain ⟨r,rd,rs',sr,out⟩ := read
      cases Option.some.inj out
      exact .one ((entry_role_exact _ _).mp rd) (ih _ sr)
  · intro source
    induction source with
    | nil => rfl
    | one head _ ih => simp [List.mapM_cons,(entry_role_exact _ _).mpr head,ih]

def PlainScopeWritten (r : ReadEntry) (a : ArgumentRead) : Prop :=
  ∃ roles, EntryRolesWritten (r.core.filter (fun b => declaresMulti b.text)) roles ∧
    (roles.map (·.declaration.name)).Nodup ∧
    (∀ b ∈ r.core, implOfRole (normalizeHeader b) (roles.map (·.declaration.name)) = false) ∧
    ∀ s ∈ sitesIn r, PlainLoadedWritten roles a s

theorem plain_scope_exact (r : ReadEntry) (a : ArgumentRead) :
    plainScope r a = true ↔ PlainScopeWritten r a := by
  constructor
  · intro h
    let ds := r.core.filter (fun b => declaresMulti b.text)
    change (match ds.mapM (fun b => readEntryRole b.text) with
      | none => false
      | some roles =>
        (decide (roles.map (·.declaration.name)).Nodup &&
          !(r.core.any (fun b => implOfRole (normalizeHeader b) (roles.map (·.declaration.name))))) &&
          (sitesIn r).all (plainLoadedOK roles a)) = true at h
    cases read : ds.mapM (fun b => readEntryRole b.text) with
    | none => rw [read] at h; contradiction
    | some roles =>
      rw [read] at h
      have hh := Bool.and_eq_true_iff.mp h
      have front := Bool.and_eq_true_iff.mp hh.1
      have no : (r.core.any (fun b => implOfRole (normalizeHeader b) (roles.map (·.declaration.name)))) = false := by
        simpa only [Bool.not_eq_true'] using front.2
      exact ⟨roles,(role_inventory_exact _ _).mp read,of_decide_eq_true front.1,
        (fun b m => Bool.eq_false_iff.mpr (List.any_eq_false.mp no b m)),
        fun s m => (plain_loaded_exact _ _ _).mp (List.all_eq_true.mp hh.2 s m)⟩
  · rintro ⟨roles,read,unique,root,loaded⟩
    have yes := (role_inventory_exact _ _).mpr read
    have a1 : (r.core.any (fun b => implOfRole (normalizeHeader b)
        (roles.map (·.declaration.name)))) = false := List.any_eq_false.mpr (fun b m => Bool.eq_false_iff.mp (root b m))
    have a2 : (sitesIn r).all (plainLoadedOK roles a) = true :=
      List.all_eq_true.mpr (fun s m => (plain_loaded_exact _ _ _).mpr (loaded s m))
    simp only [plainScope,yes,decide_eq_true unique,a1,a2]
    rfl

def OriginalPlainElectionWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (out : PlainRead) : Prop :=
  SourceIngress files q out.input ∧
  ∃ e, EntryReadWritten files q.path e ∧ PlainScopeWritten e out.input.argument ∧
    ReceiverShapeWritten e out.input.argument.call.receiver out.receiver ∧
    ElectionPlainWritten out.receiver out.input.visible out.election

/-- Both directions for the election slice on original files, before using
any legacy result to construct or compare a keeper wire. Not the full
I-134 proposition: the inherited producer/static/where and true runtime
regular-value obligations outside this slice remain separate. -/
theorem original_plain_election_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (out : PlainRead) : runPlainElection files q = some out ↔
      OriginalPlainElectionWritten files q out := by
  constructor
  · intro h
    unfold runPlainElection at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,entry,p,ingress,rest⟩ := h
    split at rest
    · rename_i scope
      obtain ⟨v,read,outEq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj outEq
      exact ⟨(source_ingress_exact _ _ _).mp ingress,r,(direct_entry_exact _ _ _).mp entry,
        (plain_scope_exact _ _).mp scope,(receiver_shape_exact _ _ _).mp read,
        (plain_election_exact _ _ _).mp rfl⟩
    · contradiction
  · rintro ⟨p,r,entry,scope,recv,result⟩
    have e := (direct_entry_exact _ _ _).mpr entry
    have i := (source_ingress_exact _ _ _).mpr p
    have s := (plain_scope_exact _ _).mpr scope
    have v := (receiver_shape_exact _ _ _).mpr recv
    have verdict := (plain_election_exact _ _ _).mpr result
    cases out
    simp only [runPlainElection,e,i,s,v,verdict,Option.bind_eq_bind,Option.bind_some,ite_true]
    rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
