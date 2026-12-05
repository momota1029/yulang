import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Pilot648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open I125Upper643

/-! Static method names are read before the old one-body decoder. The scan
uses the packed **static** blocks only, not the visibility roster: this is
what lets us diagnose a second method or an unused private implementation. -/

structure NameWindow where
  name : String
  site : FileSite
  deriving DecidableEq, Repr

private def atToken (b : PackedBlock) (lineStart : Nat) (pref name : String) : NameWindow :=
  let lo := b.original.origin.lo + b.dropBytes + lineStart + pref.utf8ByteSize
  ⟨name, {b.original.origin with lo := lo, hi := lo + name.utf8ByteSize}⟩

structure RoleMethods where
  role : NameWindow
  arity : Nat
  signature : NameWindow
  defaulted : Bool
  deriving DecidableEq, Repr

structure ImplMethods where
  role : NameWindow
  arity : Nat
  own : List NameWindow
  deriving DecidableEq, Repr

private def roleRecord (b : PackedBlock) (h : String) (body : List String)
    (r : Role2) : RoleMethods :=
  let d := r.declaration
  let prior := h :: body.take d.types.length
  ⟨atToken b 0 "role " d.name, r.arity,
    atToken b (I122.linesBytes prior) "    our x." d.method, d.defaultBody.isSome⟩

/-- Role syntax is inherited: one declared method, and its own default
counts only if it bears that declared name. -/
def roleMethods (b : PackedBlock) : Option RoleMethods := do
  let h :: body := splitAll b.text "\n" | none
  let r ← parseRole2 h body
  if r.emit == b.text && r.declaration.defaultBody.all (fun m => m.1 == r.declaration.method)
  then some (roleRecord b h body r) else none

def RoleRowWritten (b : PackedBlock) (r : RoleMethods) : Prop :=
  ∃ h body decl, splitAll b.text "\n" = h :: body ∧ parseRole2 h body = some decl ∧
    decl.emit = b.text ∧
    (∀ m ∈ decl.declaration.defaultBody.toList, m.1 = decl.declaration.method) ∧
    r = roleRecord b h body decl

theorem role_row_exact (b : PackedBlock) (r : RoleMethods) :
    roleMethods b = some r ↔ RoleRowWritten b r := by
  unfold roleMethods RoleRowWritten
  cases ls : splitAll b.text "\n" with
  | nil => simp
  | cons h body =>
    constructor
    · intro read
      obtain ⟨decl,hd,got⟩ := Option.bind_eq_some_iff.mp read
      split at got
      next ok =>
        have pair : decl.emit = b.text ∧
            decl.declaration.defaultBody.all (fun m => m.1 == decl.declaration.method) = true := by
          simpa only [Bool.and_eq_true, beq_iff_eq] using ok
        refine ⟨h,body,decl,rfl,hd,pair.1,?_,(Option.some.inj got).symm⟩
        cases dd : decl.declaration.defaultBody with
        | none => simp
        | some v =>
          intro m hm
          have eq : m = v := by simpa [dd] using hm
          subst m
          simpa [dd] using pair.2
      · contradiction
    · rintro ⟨h',body',decl,e,hd,emit,dd,hr⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      have all : decl.declaration.defaultBody.all (fun m => m.1 == decl.declaration.method) = true := by
        cases h : decl.declaration.defaultBody with
        | none => simp
        | some v => simpa [h] using dd v (by simp [h])
      subst r
      exact Option.bind_eq_some_iff.mpr ⟨decl,hd,by simp [emit,all]⟩

private def ownPrefix (arity : Nat) : String := if arity = 1 then " u = " else " y = "

private def readOwn (arity : Nat) (s : String) : Option String := do
  let lhs := "    our x."
  let sep := ownPrefix arity
  let (n, value) ← splitFirst (← unframe s lhs "") sep
  let name ← ident n
  let body ← parseBody value
  if s == lhs ++ name ++ sep ++ body.emit then some name else none

private def readHelper (s : String) : Option Unit := do
  let (lhs,rhs) ← splitFirst (← unframe s "    my " "") " = "
  let n ← ident lhs
  let v ← parseBody rhs
  if s == "    my " ++ n ++ " = " ++ v.emit then some () else none

private def ownWindows (b : PackedBlock) (arity : Nat) :
    List String → Nat → Option (List NameWindow)
  | [], _ => some []
  | line :: tail, offset => do
    if line.startsWith "    our " then
      let name ← readOwn arity line
      let rest ← ownWindows b arity tail (offset + line.utf8ByteSize + 1)
      return atToken b offset "    our x." name :: rest
    else do
      let _ ← readHelper line
      ownWindows b arity tail (offset + line.utf8ByteSize + 1)

private def checkDeclPrefix (arity : Nat) (scopes outs : List String) : Bool :=
  scopes.all (fun s =>
    if arity = 1 then (parseScope629 s).any (fun p => p.emit == s)
    else (parseWhereTrial s).any (fun p => p.emit == s)) &&
  outs.all (fun s => (parseOut s).any (fun p => outLine p == s))

structure ImplFrame where
  role : NameWindow
  arity : Nat
  lines : List String
  offset : Nat

private structure ImplFrameData where
  roleName : String
  arity : Nat
  lines : List String
  offset : Nat

private def readImplFrameData (b : PackedBlock) : Option ImplFrameData := do
  let h :: body := splitAll b.text "\n" | none
  let stem ← unframe h "" (if body.isEmpty then "" else ":")
  let (role, head) ← splitFirst (← unframe stem "impl " "") " "
  let name ← ident role
  if h != "impl " ++ name ++ " " ++ head ++ (if body.isEmpty then "" else ":") then
    none
  else
    let d ← parseImplTrial stem []
    let arity := d.heads.length
    let scopes := body.takeWhile (·.startsWith "    where ")
    let types := (body.drop scopes.length).takeWhile (·.startsWith "    type ")
    if (arity != 1 && arity != 2) || d.emit != stem ||
        !checkDeclPrefix arity scopes types then none else
      return ⟨name,arity,body.drop (scopes.length + types.length),
        I122.linesBytes (h :: scopes ++ types)⟩

private def readImplFrame (b : PackedBlock) : Option ImplFrame :=
  (readImplFrameData b).map fun d =>
    ⟨atToken b 0 "impl " d.roleName,d.arity,d.lines,d.offset⟩

private theorem impl_frame_path (b : PackedBlock) (t : ImplFrame)
    (h : readImplFrame b = some t) : t.role.site.path = b.original.origin.path := by
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- Lexically recover the role use and **all** written implementing method
names, without using the single-body implementation decoder on those bodies. -/
def implMethods (b : PackedBlock) : Option ImplMethods := do
  let t ← readImplFrame b
  let own ← ownWindows b t.arity t.lines t.offset
  return ⟨t.role,t.arity,own⟩

/-- Lexical, ordered membership conditions on original body lines. The helper
and implementing-method cases differ even if their names have the same text. -/
private def OwnLinesWritten (b : PackedBlock) (arity : Nat) :
    List String → Nat → List NameWindow → Prop
  | [], _, own => own = []
  | line :: tail, offset, own =>
    if line.startsWith "    our " then
      ∃ name rest, readOwn arity line = some name ∧
        OwnLinesWritten b arity tail (offset + line.utf8ByteSize + 1) rest ∧
        own = atToken b offset "    our x." name :: rest
    else readHelper line = some () ∧ OwnLinesWritten b arity tail (offset + line.utf8ByteSize + 1) own

private theorem own_lines_exact (b : PackedBlock) (arity : Nat) (lines : List String)
    (offset : Nat) (own : List NameWindow) :
    ownWindows b arity lines offset = some own ↔ OwnLinesWritten b arity lines offset own := by
  induction lines generalizing offset own with
  | nil => simp [ownWindows, OwnLinesWritten, eq_comm]
  | cons line rest ih =>
    by_cases h : line.startsWith "    our "
    · simp only [ownWindows, OwnLinesWritten, h, ite_true]
      change ((readOwn arity line).bind (fun name =>
        (ownWindows b arity rest (offset + line.utf8ByteSize + 1)).bind
          (fun tail => some (atToken b offset "    our x." name :: tail)))) = some own ↔ _
      simp only [Option.bind_eq_some_iff, Option.some.injEq, ih]
      constructor
      · rintro ⟨name,rn,tail,rt,e⟩
        exact ⟨name,tail,rn,rt,e.symm⟩
      · rintro ⟨name,tail,rn,rt,e⟩
        exact ⟨name,rn,tail,rt,e.symm⟩
    · simp only [ownWindows, OwnLinesWritten, h]
      change (readHelper line).bind (fun _ =>
          ownWindows b arity rest (offset + line.utf8ByteSize + 1)) = some own ↔ _
      rw [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨u,read,written⟩
        cases u
        exact ⟨read,(ih _ _).mp written⟩
      · rintro ⟨read,written⟩
        exact ⟨(),read,(ih _ _).mpr written⟩

def ImplRowWritten (b : PackedBlock) (i : ImplMethods) : Prop :=
  ∃ t, readImplFrame b = some t ∧ i.role = t.role ∧ i.arity = t.arity ∧
    OwnLinesWritten b t.arity t.lines t.offset i.own

theorem impl_row_exact (b : PackedBlock) (i : ImplMethods) :
    implMethods b = some i ↔ ImplRowWritten b i := by
  unfold implMethods ImplRowWritten
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, own_lines_exact]
  constructor
  · rintro ⟨t,ht,own,ho,e⟩
    cases Option.some.inj e
    exact ⟨t,ht,rfl,rfl,ho⟩
  · rintro ⟨t,ht,hr,ha,ho⟩
    refine ⟨t,ht,i.own,ho,?_⟩
    cases i
    simp_all

structure LoadedMethods where
  roles : List RoleMethods
  impls : List ImplMethods
  deriving DecidableEq, Repr

def readLoadedMethods (p : PackedEntry) : Option LoadedMethods := do
  let rs ← (p.staticBlocks.filter (·.text.startsWith "role ")).mapM roleMethods
  let impls ← (p.staticBlocks.filter (·.text.startsWith "impl ")).mapM implMethods
  return ⟨rs,impls⟩

/-- The lexical views share only the documented token/line readers; neither
the old operational scope gate nor any resolution or wire is read here. -/
def LoadedMethodsWritten (p : PackedEntry) (s : LoadedMethods) : Prop :=
  Corresponds RoleRowWritten
    (p.staticBlocks.filter (·.text.startsWith "role ")) s.roles ∧
  Corresponds ImplRowWritten
    (p.staticBlocks.filter (·.text.startsWith "impl ")) s.impls

theorem read_loaded_methods_exact (p : PackedEntry) (s : LoadedMethods) :
    readLoadedMethods p = some s ↔ LoadedMethodsWritten p s := by
  rcases s with ⟨roles, impls⟩
  have roleEq := map_read_exact roleMethods RoleRowWritten
    role_row_exact (p.staticBlocks.filter (·.text.startsWith "role ")) roles
  have implEq := map_read_exact implMethods ImplRowWritten
    impl_row_exact (p.staticBlocks.filter (·.text.startsWith "impl ")) impls
  constructor
  · intro h
    obtain ⟨rs,hr,ims,hi,h⟩ := by
      simpa only [readLoadedMethods, Option.bind_eq_bind, Option.bind_eq_some_iff] using h
    cases Option.some.inj h
    exact ⟨roleEq.mp hr,implEq.mp hi⟩
  · rintro ⟨hr,hi⟩
    simp [readLoadedMethods, roleEq.mpr hr, implEq.mpr hi]

inductive MethodFaultKind where
  | missing
  | unexpected
  deriving DecidableEq, Repr

structure MethodFault where
  kind : MethodFaultKind
  role : NameWindow
  implementation : NameWindow
  signature : NameWindow
  method : NameWindow
  deriving DecidableEq, Repr

def missingMethod (i : ImplMethods) (r : RoleMethods) : MethodFault :=
  ⟨.missing,r.role,i.role,r.signature,r.signature⟩

def unexpectedMethod (i : ImplMethods) (r : RoleMethods) (m : NameWindow) : MethodFault :=
  ⟨.unexpected,r.role,i.role,r.signature,m⟩

private def sameRole (i : ImplMethods) (r : RoleMethods) : Bool :=
  r.role.name == i.role.name

def DeclaredRole (s : LoadedMethods) (i : ImplMethods) (r : RoleMethods) : Prop :=
  s.roles.filter (sameRole i) = [r] ∧ i.arity = r.arity

def ImplSatisfies (i : ImplMethods) (r : RoleMethods) : Prop :=
  (r.defaulted = true ∨ ∃ m ∈ i.own, m.name = r.signature.name) ∧
    ∀ m ∈ i.own, m.name = r.signature.name

/-- A missing method cites the role name in the impl header and the expected
signature. An extra method additionally cites the original offending token. -/
def MethodFaultWritten (s : LoadedMethods) (d : MethodFault) : Prop :=
  ∃ i ∈ s.impls, ∃ r, DeclaredRole s i r ∧
    ((d = missingMethod i r ∧ r.defaulted = false ∧
       ∀ m ∈ i.own, m.name ≠ r.signature.name) ∨
     ∃ m ∈ i.own, m.name ≠ r.signature.name ∧ d = unexpectedMethod i r m)

private def faultsAt (i : ImplMethods) (r : RoleMethods) : List MethodFault :=
  (if r.defaulted || i.own.any (fun m => m.name == r.signature.name) then []
   else [missingMethod i r]) ++
  (i.own.filter (fun m => m.name != r.signature.name)).map (unexpectedMethod i r)

private def bindRole (s : LoadedMethods) (i : ImplMethods) : Option RoleMethods :=
  match s.roles.filter (sameRole i) with
  | [r] => if i.arity == r.arity then some r else none
  | _ => none

private theorem bind_role_exact (s : LoadedMethods) (i : ImplMethods) (r : RoleMethods) :
    bindRole s i = some r ↔ DeclaredRole s i r := by
  unfold bindRole DeclaredRole
  cases s.roles.filter (sameRole i) with
  | nil => simp
  | cons a as =>
    cases as with
    | nil =>
      by_cases h : a = r
      · subst r
        by_cases k : i.arity = a.arity <;> simp [k]
      · by_cases k : i.arity = a.arity <;> simp [h,k]
    | cons b bs => simp

def methodFaults (s : LoadedMethods) : Option (List MethodFault) := do
  let groups ← s.impls.mapM fun i => (bindRole s i).map (faultsAt i)
  return groups.flatten

def RolesBound (s : LoadedMethods) : Prop :=
  ∀ i ∈ s.impls, ∃ r, DeclaredRole s i r

private theorem mem_faults_at (i : ImplMethods) (r : RoleMethods) (d : MethodFault) :
    d ∈ faultsAt i r ↔
      (d = missingMethod i r ∧ r.defaulted = false ∧
       ∀ m ∈ i.own, m.name ≠ r.signature.name) ∨
      ∃ m ∈ i.own, m.name ≠ r.signature.name ∧ d = unexpectedMethod i r m := by
  simp only [faultsAt, List.mem_append]
  apply or_congr
  · by_cases h : r.defaulted || i.own.any (fun m => m.name == r.signature.name)
    · have bad : ¬ (r.defaulted = false ∧ ∀ m ∈ i.own, m.name ≠ r.signature.name) := by
        rintro ⟨hd,hn⟩
        have anyNot : i.own.any (fun m => m.name == r.signature.name) = false := by
          rw [← Bool.not_eq_true]
          intro yes
          obtain ⟨m,hm,he⟩ := List.any_eq_true.mp yes
          exact hn m hm (beq_iff_eq.mp he)
        simp [hd,anyNot] at h
      exact (by
        rw [h]
        simp only [ite_true, List.not_mem_nil, false_iff]
        intro v
        exact bad v.2)
    · have n : (r.defaulted || i.own.any (fun m => m.name == r.signature.name)) = false :=
        (Bool.not_eq_true _).mp h
      obtain ⟨nd,na⟩ := Bool.or_eq_false_iff.mp n
      have hn : ∀ m ∈ i.own, m.name ≠ r.signature.name := by
        intro m hm he
        have t : i.own.any (fun m => m.name == r.signature.name) = true :=
          List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr he⟩
        rw [na] at t
        contradiction
      rw [n]
      simp only [Bool.false_eq_true, ite_false, List.mem_singleton]
      exact ⟨fun e => ⟨e,nd,hn⟩, And.left⟩
  · simp only [List.mem_map, List.mem_filter, bne_iff_ne]
    constructor
    · rintro ⟨m, ⟨hm, hn⟩, h⟩
      exact ⟨m, hm, hn, h.symm⟩
    · rintro ⟨m,hm,hn,h⟩
      exact ⟨m,⟨hm,hn⟩,h.symm⟩

private theorem map_faults_mem (s : LoadedMethods) (xs : List ImplMethods) (gs : List (List MethodFault))
    (h : xs.mapM (fun i => (bindRole s i).map (faultsAt i)) = some gs) :
    (∀ i ∈ xs, ∃ r, DeclaredRole s i r) ∧
      ∀ d, d ∈ gs.flatten ↔ ∃ i ∈ xs, ∃ r, DeclaredRole s i r ∧ d ∈ faultsAt i r := by
  induction xs generalizing gs with
  | nil =>
    simp at h
    subst gs
    simp
  | cons i xs ih =>
    rw [List.mapM_cons] at h
    change Option.bind ((bindRole s i).map (faultsAt i)) (fun g =>
      Option.bind (xs.mapM fun j => (bindRole s j).map (faultsAt j))
        (fun rs => some (g :: rs))) = some gs at h
    obtain ⟨g,hg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨rest,ht,e⟩ := Option.bind_eq_some_iff.mp h
    have hg := Option.some.inj e
    have rw := (bind_role_exact s i r).mp hr
    obtain ⟨bound, mem⟩ := ih _ ht
    cases hg
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨r,rw⟩
      · exact bound j hj
    · intro d
      simp only [List.flatten_cons, List.mem_append, mem, List.mem_cons]
      constructor
      · rintro (hd | ⟨j,hj,r',hr',hm⟩)
        · exact ⟨i,Or.inl rfl,r,rw,hd⟩
        · exact ⟨j,Or.inr hj,r',hr',hm⟩
      · rintro ⟨j,(hj | hj),r',hr',hm⟩
        · subst j
          have e := Option.some.inj (hr.symm.trans ((bind_role_exact s i r').mpr hr'))
          exact Or.inl (e.symm ▸ hm)
        · exact Or.inr ⟨j,hj,r',hr',hm⟩

theorem faults_sound_complete (s : LoadedMethods) (ds : List MethodFault)
    (h : methodFaults s = some ds) :
    RolesBound s ∧ ∀ d, d ∈ ds ↔ MethodFaultWritten s d := by
  obtain ⟨gs, hg, hds⟩ := Option.bind_eq_some_iff.mp h
  cases hds
  obtain ⟨bound, mem⟩ := map_faults_mem s _ _ hg
  exact ⟨bound, fun d => by simpa only [mem_faults_at, MethodFaultWritten] using mem d⟩

theorem faults_total (s : LoadedMethods) (h : RolesBound s) :
    ∃ ds, methodFaults s = some ds := by
  have step (xs : List ImplMethods) (hs : ∀ i ∈ xs, ∃ r, DeclaredRole s i r) :
      ∃ gs, xs.mapM (fun i => (bindRole s i).map (faultsAt i)) = some gs := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons i xs ih =>
      obtain ⟨r,rr⟩ := hs i (by simp)
      obtain ⟨gs,gsEq⟩ := ih (fun j mj => hs j (List.mem_cons_of_mem _ mj))
      refine ⟨faultsAt i r :: gs,?_⟩
      simp [List.mapM_cons, (bind_role_exact s i r).mpr rr, gsEq]
  obtain ⟨gs,hg⟩ := step s.impls h
  exact ⟨gs.flatten, by simp [methodFaults, hg]⟩

def checksName (files : List OriginalFile) (n : NameWindow) : Bool :=
  match files.filter (fun f => f.path == n.site.path) with
  | [f] => decide (n.site.lo < n.site.hi ∧ n.site.hi ≤ f.bytes.size ∧
      f.bytes.extract n.site.lo n.site.hi = n.name.toUTF8)
  | _ => false

theorem checks_name_exact (files : List OriginalFile) (n : NameWindow) :
    checksName files n = true ↔ WindowInOriginal files n.name.toUTF8 n.site := by
  unfold checksName WindowInOriginal
  cases files.filter (fun f => f.path == n.site.path) with
  | nil => simp
  | cons f fs => cases fs <;> simp

def FaultWindowsWritten (files : List OriginalFile) (d : MethodFault) : Prop :=
  ∀ n ∈ [d.role,d.implementation,d.signature,d.method],
    WindowInOriginal files n.name.toUTF8 n.site

def checkedFault (files : List OriginalFile) (d : MethodFault) : Bool :=
  [d.role,d.implementation,d.signature,d.method].all (checksName files)

theorem checked_fault_exact (files : List OriginalFile) (d : MethodFault) :
    checkedFault files d = true ↔ FaultWindowsWritten files d := by
  simp [checkedFault, FaultWindowsWritten, checks_name_exact]

def lexicalPack (files : List OriginalFile) (q : OriginalOccurrence) : Option PackedEntry :=
  readEntry files q.path >>= fun e => packEntry e q

def LexicalPackWritten (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry) : Prop :=
  ∃ e, EntryReadWritten files q.path e ∧ PackedWritten e q p

theorem lexical_pack_exact (files : List OriginalFile) (q : OriginalOccurrence) (p : PackedEntry) :
    lexicalPack files q = some p ↔ LexicalPackWritten files q p := by
  change (readEntry files q.path).bind (fun e => packEntry e q) = some p ↔
    ∃ e, EntryReadWritten files q.path e ∧ PackedWritten e q p
  simp only [Option.bind_eq_some_iff, direct_entry_exact, pack_entry_exact]

def LoadedMethods.tokens (s : LoadedMethods) : List NameWindow :=
  (s.roles.flatMap fun r => [r.role,r.signature]) ++
  (s.impls.flatMap fun i => i.role :: i.own)

private theorem own_lines_paths (b : PackedBlock) (arity : Nat) (ls : List String)
    (pos : Nat) (ns : List NameWindow) (h : OwnLinesWritten b arity ls pos ns) :
    ∀ n ∈ ns, n.site.path = b.original.origin.path := by
  induction ls generalizing pos ns with
  | nil =>
    change ns = [] at h
    subst ns
    simp
  | cons l ls ih =>
    unfold OwnLinesWritten at h
    split at h
    · obtain ⟨name,tail,_,written,rfl⟩ := h
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · rfl
      · exact ih _ _ written n hn
    · exact ih _ _ h.2

/-- Every token in the separate method roster refers to an actual packed
static block, including tokens of entry-hidden child definitions. -/
theorem loaded_token_origin650 (p : PackedEntry) (s : LoadedMethods)
    (written : LoadedMethodsWritten p s) (n : NameWindow) (hn : n ∈ s.tokens) :
    ∃ b ∈ p.staticBlocks, n.site.path = b.original.origin.path := by
  rcases List.mem_append.mp hn with hr | hi
  · obtain ⟨r,mr,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,mb,⟨h,body,decl,_,_,_,_,rfl⟩⟩ := correspondence_mem_right written.1 mr
    refine ⟨b,(List.mem_filter.mp mb).1,?_⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> rfl
  · obtain ⟨i,mi,hm⟩ := List.mem_flatMap.mp hi
    obtain ⟨b,mb,t,ht,role,_,own⟩ := correspondence_mem_right written.2 mi
    refine ⟨b,(List.mem_filter.mp mb).1,?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [role]
      exact impl_frame_path b t ht
    · exact own_lines_paths b t.arity _ _ _ own n hm

def LoadedTokenWindowsWritten (files : List OriginalFile) (s : LoadedMethods) : Prop :=
  ∀ n ∈ s.tokens, WindowInOriginal files n.name.toUTF8 n.site

theorem fault_windows_from_roster (files : List OriginalFile) (s : LoadedMethods) (d : MethodFault)
    (tokens : LoadedTokenWindowsWritten files s) (fault : MethodFaultWritten s d) :
    FaultWindowsWritten files d := by
  obtain ⟨i,hi,r,hr,h⟩ := fault
  have rr : r ∈ s.roles := by
    have mem : r ∈ s.roles.filter (sameRole i) := by rw [hr.1]; simp
    exact (List.mem_filter.mp mem).1
  have roleMem (n : NameWindow) (hn : n ∈ [r.role,r.signature]) : n ∈ s.tokens := by
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,rr,hn⟩)
  have implMem (n : NameWindow) (hn : n ∈ i.role :: i.own) : n ∈ s.tokens := by
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hn⟩)
  rcases h with ⟨rfl,_,_⟩ | ⟨m,hm,_,rfl⟩
  · intro n hn
    simp only [missingMethod, List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact tokens _ (roleMem _ (by simp))
    · exact tokens _ (implMem _ (by simp))
    · exact tokens _ (roleMem _ (by simp))
    · exact tokens _ (roleMem _ (by simp))
  · intro n hn
    simp only [unexpectedMethod, List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact tokens _ (roleMem _ (by simp))
    · exact tokens _ (implMem _ (by simp))
    · exact tokens _ (roleMem _ (by simp))
    · exact tokens _ (implMem _ (List.mem_cons_of_mem _ hm))

def readMethodFaults (files : List OriginalFile) (q : OriginalOccurrence) : Option (List MethodFault) := do
  let p ← lexicalPack files q
  let s ← readLoadedMethods p
  if s.tokens.all (checksName files) then methodFaults s else none

def StaticWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PackedEntry) (s : LoadedMethods) : Prop :=
  LexicalPackWritten files q p ∧ LoadedMethodsWritten p s ∧
    LoadedTokenWindowsWritten files s ∧ RolesBound s

theorem static_read_reverse (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (h : readMethodFaults files q = some ds) :
    ∃ p s, StaticWritten files q p s ∧ ∀ d, d ∈ ds ↔ MethodFaultWritten s d := by
  obtain ⟨p,hp,s,hs,h⟩ := by
    simpa only [readMethodFaults, Option.bind_eq_bind, Option.bind_eq_some_iff] using h
  split at h
  next ok =>
    obtain ⟨bound,mem⟩ := faults_sound_complete s ds h
    exact ⟨p,s,⟨(lexical_pack_exact files q p).mp hp,(read_loaded_methods_exact p s).mp hs,
      fun n hn => (checks_name_exact files n).mp ((List.all_eq_true.mp ok) n hn),bound⟩,mem⟩
  · contradiction

theorem static_read_forward (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PackedEntry) (s : LoadedMethods) (h : StaticWritten files q p s) :
    ∃ ds, readMethodFaults files q = some ds ∧ ∀ d, d ∈ ds ↔ MethodFaultWritten s d := by
  obtain ⟨pack,lex,windows,bound⟩ := h
  obtain ⟨ds,hds⟩ := faults_total s bound
  have mem := (faults_sound_complete s ds hds).2
  have check : s.tokens.all (checksName files) = true :=
    List.all_eq_true.mpr fun n hn => (checks_name_exact files n).mpr (windows n hn)
  refine ⟨ds,?_,mem⟩
  simp only [readMethodFaults, Option.bind_eq_bind, (lexical_pack_exact files q p).mpr pack,
    (read_loaded_methods_exact p s).mpr lex, Option.bind_some, check, ite_true, hds]

theorem no_faults_iff_methods (s : LoadedMethods) :
    (∀ d, ¬ MethodFaultWritten s d) ↔
    ∀ i ∈ s.impls, ∀ r, DeclaredRole s i r → ImplSatisfies i r := by
  classical
  constructor
  · intro noFault i hi r hr
    constructor
    · by_cases h : r.defaulted = true
      · exact Or.inl h
      · right
        apply Classical.byContradiction
        intro no
        have noMember : ∀ m ∈ i.own, m.name ≠ r.signature.name :=
          fun m hm eq => no ⟨m,hm,eq⟩
        exact noFault _ ⟨i,hi,r,hr,Or.inl ⟨rfl,(Bool.not_eq_true _).mp h,noMember⟩⟩
    · intro m hm
      apply Classical.byContradiction
      intro ne
      exact noFault _ ⟨i,hi,r,hr,Or.inr ⟨m,hm,ne,rfl⟩⟩
  · intro good d bad
    obtain ⟨i,hi,r,hr,h⟩ := bad
    obtain ⟨needed,allowed⟩ := good i hi r hr
    rcases h with ⟨_,hf,no⟩ | ⟨m,hm,ne,_⟩
    · rcases needed with h | ⟨m,hm,e⟩
      · simp [hf] at h
      · exact no m hm e
    · exact ne (allowed m hm)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
