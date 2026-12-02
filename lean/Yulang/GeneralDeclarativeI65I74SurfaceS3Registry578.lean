import Yulang.GeneralDeclarativeI65I74SurfaceS3Goal577
import Yulang.GeneralDeclarativeI65I74SurfaceS2Raw576

/-! Source-ordered declaration lowering. An implementation is lowered from
the original syntax and lexical owners, not from any resolver result. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Registry578
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)

private theorem find_mem_test {xs : List α} {p : α → Bool} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  obtain ⟨hit,i,ib,eq,_⟩ := List.find?_eq_some_iff_getElem.mp h
  exact ⟨List.mem_iff_getElem.mpr ⟨i,ib,eq⟩,hit⟩

private theorem find_of_hit {xs : List α} {p : α → Bool} {a : α}
    (m : a ∈ xs) (h : p a = true) : ∃ b, xs.find? p = some b := by
  have q := List.find?_isSome.mpr ⟨a,m,h⟩
  cases e : xs.find? p with
  | none => simp [e] at q
  | some b => exact ⟨b,rfl⟩

private theorem original_impl_binds {f : File} {i j : Nat} {d : Impl}
    (sc : SyntaxScope f) (h : LookupImpl f i j d) : Binds f j (.implementation d) = true := by
  obtain ⟨s,loc,row⟩ := Emit574.registry_entry_source h
  have m : (s,j) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  have b := List.all_eq_true.mp sc.1.1.2 (s,j) m
  change Binds f j s.value = true at b
  rwa [row] at b

private theorem role_row_has_actual_occurrence {f : File} {i : Nat} {n m : String}
    (mem : (i,n,m) ∈ RoleRows f) : RoleAt f i n m := by
  obtain ⟨⟨s,j⟩,mzip,tag⟩ := List.mem_filterMap.mp mem
  have loc : f.statements[j]? = some s := List.mem_zipIdx_iff_getElem?.mp mzip
  cases h : s.value <;> simp only [h] at tag <;> try contradiction
  case role n' b r m' span =>
    change some (j,n',m') = some (i,n,m) at tag
    have e := Option.some.inj tag
    have ei : j = i := congrArg Prod.fst e
    have en : n' = n := congrArg (fun x => x.2.1) e
    have em : m' = m := congrArg (fun x => x.2.2) e
    subst i n m
    exact ⟨b,r,span,by simp [atStmt,loc,h]⟩

def roleOwner (f : File) (name method : String) : Option Nat :=
  ((RoleRows f).find? fun (_,n,m) => n == name && m == method).map Prod.fst

def childOwner (f : File) (name : String) : Option Nat :=
  ((RoleRows f).find? fun (_,n,_) => n == name).map Prod.fst

def namedHeadTest (name : String) (s : Located Statement × Nat) : Bool :=
  match s.1.value with
  | .enum n _ => n == name
  | _ => false

def enumOwner (f : File) (name : String) : Option Nat :=
  (f.statements.zipIdx.find? (namedHeadTest name)).map Prod.snd

theorem role_owner_sound {f : File} {n m : String} {i : Nat}
    (h : roleOwner f n m = some i) : RoleAt f i n m := by
  unfold roleOwner at h
  cases e : (RoleRows f).find? (fun (_,n',m') => n' == n && m' == m) with
  | none => simp [e] at h
  | some a =>
    rcases a with ⟨j,n',m'⟩
    have ⟨mem,pass⟩ := find_mem_test e
    simp only [e, Option.map_some, Option.some.injEq] at h
    change ((n' == n) && (m' == m)) = true at pass
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at pass
    obtain ⟨rfl,rfl⟩ := pass
    subst i
    exact role_row_has_actual_occurrence mem

theorem child_owner_sound {f : File} {n : String} {i : Nat}
    (h : childOwner f n = some i) : DeclRoleAt f i n := by
  unfold childOwner at h
  cases e : (RoleRows f).find? (fun (_,n',_) => n' == n) with
  | none => simp [e] at h
  | some a =>
    rcases a with ⟨j,n',m'⟩
    have ⟨mem,pass⟩ := find_mem_test e
    simp only [e, Option.map_some, Option.some.injEq] at h
    change (n' == n) = true at pass
    have same := beq_iff_eq.mp pass
    subst i n'
    exact ⟨m',role_row_has_actual_occurrence mem⟩

theorem enum_owner_sound {f : File} {n : String} {i : Nat}
    (h : enumOwner f n = some i) : DeclTypeAt f i n := by
  unfold enumOwner at h
  cases e : f.statements.zipIdx.find? (namedHeadTest n) with
  | none => simp [e] at h
  | some a =>
    rcases a with ⟨s,j⟩
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst i
    have ⟨mem,pass⟩ := find_mem_test e
    have hs : f.statements[j]? = some s := List.mem_zipIdx_iff_getElem?.mp mem
    cases tag : s.value <;> simp [namedHeadTest,tag] at pass
    case enum n' t =>
      subst n'
      exact ⟨t,by simp [EnumAt,atStmt,hs,tag]⟩

theorem role_owner_of_binds {f : File} {i j : Nat} {d : Impl}
    (sc : SyntaxScope f) (h : LookupImpl f i j d) : ∃ r, roleOwner f d.roleName d.method = some r := by
  have b := original_impl_binds sc h
  simp only [Binds,Bool.and_eq_true_iff] at b
  obtain ⟨a,m,pass⟩ := List.any_eq_true.mp b.1.1
  obtain ⟨hit,hh⟩ := find_of_hit (p := fun (_,x,y) => x == d.roleName && y == d.method) m pass
  exact ⟨hit.1,by simp [roleOwner,hh]⟩

theorem enum_owner_of_name {f : File} {n : String} (h : n ∈ TypeNames f) :
    ∃ i, enumOwner f n = some i := by
  obtain ⟨s,mem,tag⟩ := List.mem_filterMap.mp h
  obtain ⟨j,jb,hj⟩ := List.mem_iff_getElem.mp mem
  have loc : f.statements[j]? = some s := List.getElem?_eq_some_iff.mpr ⟨jb,hj⟩
  cases sh : s.value <;> simp only [sh] at tag <;> try contradiction
  case enum a b =>
    change some a = some n at tag
    have ae := Option.some.inj tag
    subst a
    have mz : (s,j) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
    obtain ⟨hit,hh⟩ := find_of_hit mz (show namedHeadTest n (s,j) = true by simp [namedHeadTest,sh])
    exact ⟨hit.2,by simp [enumOwner,hh]⟩

theorem child_owner_of_name {f : File} {n : String} (h : n ∈ RoleNames f) :
    ∃ i, childOwner f n = some i := by
  obtain ⟨s,mem,tag⟩ := List.mem_filterMap.mp h
  obtain ⟨j,jb,hj⟩ := List.mem_iff_getElem.mp mem
  have loc : f.statements[j]? = some s := List.getElem?_eq_some_iff.mpr ⟨jb,hj⟩
  cases sh : s.value <;> simp only [sh] at tag <;> try contradiction
  case role a b r m sig =>
    change some a = some n at tag
    have ae := Option.some.inj tag
    subst a
    have mz : (s,j) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr loc
    have mr : (j,n,m) ∈ RoleRows f := List.mem_filterMap.mpr ⟨(s,j),mz,by simp [sh]⟩
    obtain ⟨hit,hh⟩ := find_of_hit (p := fun (_,u,_) => u == n) mr (show ((fun (_,u,_) => u == n) (j,n,m)) = true by simp)
    exact ⟨hit.1,by simp [childOwner,hh]⟩

def headPattern (f : File) (i : Nat) : Head → Option Pattern
  | .named n => (enumOwner f n).map fun j => .app (key j) []
  | .list _ => some (.app listKey [.var (key i)])

structure Row where
  source : Nat
  rhs : Located String
  prereq : Option (Located Clause)
  declaration : Declaration
  child : Option (Span × Nat)

def rowOf (f : File) (d : Impl) (source : Nat) : Option Row := do
  let r ← roleOwner f d.roleName d.method
  let pat ← headPattern f source d.head
  match d.prereq with
  | none => pure ⟨source,d.rhs,none,⟨key source,key r,[pat],[],[],[]⟩,none⟩
  | some cl =>
    let child ← childOwner f cl.value.roleName
    pure ⟨source,d.rhs,some cl,⟨key source,key r,[pat],
      [⟨cl.span.startByte,key child,[.var (key source)],[]⟩],[],[]⟩,
      some (cl.span,child)⟩


theorem head_pattern_sound {f : File} {i : Nat} {head : Head} {pat : Pattern}
    (h : headPattern f i head = some pat) : HeadOf f i head pat := by
  cases head with
  | list v =>
    simpa [headPattern,HeadOf,eq_comm] using h
  | named n =>
    cases e : enumOwner f n with
    | none => simp [headPattern,e] at h
    | some j =>
      simp only [headPattern,e,Option.map_some,Option.some.injEq] at h
      exact ⟨j,enum_owner_sound e,h.symm⟩

theorem head_pattern_total {f : File} {i j : Nat} {d : Impl}
    (sc : SyntaxScope f) (h : LookupImpl f i j d) :
    ∃ pat, headPattern f j d.head = some pat := by
  have b := original_impl_binds sc h
  simp only [Binds,Bool.and_eq_true_iff] at b
  have head := b.1.2
  cases e : d.head with
  | list v => exact ⟨_,rfl⟩
  | named n =>
    rw [e] at head
    obtain ⟨k,hk⟩ := enum_owner_of_name (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp head).1)
    exact ⟨.app (key k) [],by simp [headPattern,hk]⟩

theorem literal_child_total {f : File} {i j : Nat} {d : Impl} {cl : Located Clause}
    (sc : SyntaxScope f) (h : LookupImpl f i j d) (w : d.prereq = some cl) :
    d.head = .list cl.value.binder ∧ ∃ k, childOwner f cl.value.roleName = some k := by
  have b := original_impl_binds sc h
  simp only [Binds,Bool.and_eq_true_iff] at b
  have head := b.1.2
  cases e : d.head with
  | named n =>
    rw [e] at head
    have hn := (Bool.and_eq_true_iff.mp head).2
    rw [w] at hn
    contradiction
  | list v =>
    rw [e,w] at head
    obtain ⟨eq,hm⟩ := Bool.and_eq_true_iff.mp head
    exact ⟨congrArg Head.list (beq_iff_eq.mp eq).symm,child_owner_of_name (List.contains_iff_mem.mp hm)⟩

structure RowMatches (f : File) (d : Impl) (source : Nat) (a : Row) : Prop where
  origin : a.source = source
  body : a.rhs = d.rhs
  literal : a.prereq = d.prereq
  declared : RegistryRow f source d a.declaration
  child_exact : match d.prereq with
    | none => a.child = none
    | some c => ∃ k, childOwner f c.value.roleName = some k ∧ a.child = some (c.span,k)

theorem row_of_total {f : File} {i j : Nat} {d : Impl}
    (sc : SyntaxScope f) (h : LookupImpl f i j d) : ∃ a, rowOf f d j = some a := by
  obtain ⟨k,hk⟩ := role_owner_of_binds sc h
  obtain ⟨pat,hp⟩ := head_pattern_total sc h
  cases w : d.prereq with
  | none => exact ⟨⟨j,d.rhs,none,⟨key j,key k,[pat],[],[],[]⟩,none⟩,by simp [rowOf,hk,hp,w]⟩
  | some cl =>
    obtain ⟨_,r,hr⟩ := literal_child_total sc h w
    exact ⟨⟨j,d.rhs,some cl,⟨key j,key k,[pat],[⟨cl.span.startByte,key r,[.var (key j)],[]⟩],[],[]⟩,some (cl.span,r)⟩,by simp [rowOf,hk,hp,w,hr]⟩

theorem row_of_sound {f : File} {d : Impl} {source : Nat} {a : Row}
    (found : rowOf f d source = some a) : RowMatches f d source a := by
  cases rk : roleOwner f d.roleName d.method with
  | none => simp [rowOf,rk] at found
  | some role =>
    cases hp : headPattern f source d.head with
    | none => simp [rowOf,rk,hp] at found
    | some p =>
      have rh := role_owner_sound rk
      have hpat := head_pattern_sound hp
      cases w : d.prereq with
      | none =>
        simp [rowOf,rk,hp,w] at found
        subst a
        refine ⟨rfl,rfl,w.symm,⟨rfl,⟨role,rh,rfl⟩,⟨p,hpat,rfl⟩,?_,rfl,rfl⟩,?_⟩
        · simp [RequirementsOf,w]
        · simp [w]
      | some cl =>
        cases ch : childOwner f cl.value.roleName with
        | none => simp [rowOf,rk,hp,w,ch] at found
        | some child =>
          simp [rowOf,rk,hp,w,ch] at found
          subst a
          refine ⟨rfl,rfl,w.symm,⟨rfl,⟨role,rh,rfl⟩,⟨p,hpat,rfl⟩,?_,rfl,rfl⟩,?_⟩
          · unfold RequirementsOf
            rw [w]
            exact ⟨child,child_owner_sound ch,rfl⟩
          · rw [w]
            exact ⟨child,ch,rfl⟩


/-- A failure rejects this construction, rather than dropping an original row. -/
def collect (g : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => do
    let b ← g a
    let bs ← collect g as
    pure (b :: bs)

theorem collect_total {g : α → Option β} {xs : List α}
    (h : ∀ a ∈ xs, ∃ b, g a = some b) : ∃ ys, collect g xs = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨b,hb⟩ := h a (by simp)
    obtain ⟨bs,hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs,by simp [collect,hb,hs]⟩

theorem collect_index {g : α → Option β} {xs : List α} {ys : List β}
    (h : collect g xs = some ys) :
    xs.length = ys.length ∧ (∀ j : Nat, ys[j]? = xs[j]?.bind g) := by
  induction xs generalizing ys with
  | nil =>
    simp only [collect,Option.some.injEq] at h
    subst ys
    exact ⟨rfl,by simp⟩
  | cons a as ih =>
    cases b : g a with
    | none => simp [collect,b] at h
    | some z =>
      cases bs : collect g as with
      | none => simp [collect,b,bs] at h
      | some zs =>
        simp [collect,b,bs] at h
        subst ys
        have u := ih bs
        refine ⟨by simp [u.1],?_⟩
        intro j
        cases j with
        | zero => simpa using b.symm
        | succ j => simpa using u.2 j

def rowsOf (f : File) : Option (List Row) :=
  collect (fun a => rowOf f a.1 a.2) (registryOrigins f)

theorem ordered_rows_total (f : File) (sc : SyntaxScope f) : ∃ rows, rowsOf f = some rows := by
  apply collect_total
  intro a m
  obtain ⟨i,hi⟩ := List.getElem?_of_mem m
  exact row_of_total sc (show LookupImpl f i a.2 a.1 from hi)

theorem ordered_rows_exact {f : File} {rows : List Row} (h : rowsOf f = some rows) :
    rows.length = (registryOrigins f).length ∧
    (∀ i a, rows[i]? = some a →
      ∃ d j, LookupImpl f i j d ∧ RowMatches f d j a) := by
  have ord := collect_index (show collect (fun a => rowOf f a.1 a.2) (registryOrigins f) = some rows from h)
  refine ⟨ord.1.symm,?_⟩
  intro i a ha
  have this := ord.2 i
  rw [ha] at this
  cases e : (registryOrigins f)[i]? with
  | none => simp [e] at this
  | some raw =>
    exact ⟨raw.1,raw.2,e,row_of_sound (show rowOf f raw.1 raw.2 = some a from by simpa [e] using this.symm)⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Registry578
