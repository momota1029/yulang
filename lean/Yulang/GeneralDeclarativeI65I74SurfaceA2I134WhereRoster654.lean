import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Static654

set_option maxHeartbeats 1600000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

def rolesNamed (rs : List Role2) (name : String) : List Role2 :=
  rs.filter (fun r => r.declaration.name == name)

def roleNamesClause (r : Role2) (w : Where2) : Prop :=
  r.arity = w.args.length ∧
  ∀ n expr, w.named = some (n,expr) → ∃ out ∈ r.declaration.types, out.1 = n

def fitsClauseRole (r : Role2) (w : Where2) : Bool :=
  r.arity == w.args.length &&
    w.named.all (fun (nm,_) => r.declaration.types.any (fun out => out.1 == nm))

theorem fits_clause_role_exact (r : Role2) (w : Where2) :
    fitsClauseRole r w = true ↔ roleNamesClause r w := by
  cases h : w.named with
  | none => simp [fitsClauseRole,roleNamesClause,h]
  | some p =>
    cases p
    simp [fitsClauseRole,roleNamesClause,h,List.any_eq_true]

def nonGeneratingWhere (w : Where2) : Bool :=
  w.named.all (fun (_,rhs) => match rhs with | .named _ => true | .outVar _ => false)

def WhereLexicallyScoped (rs : List Role2) (h : HeadRead) (w : Where2) : Prop :=
  (∃ r, rolesNamed rs w.role = [r] ∧ roleNamesClause r w) ∧
  nonGeneratingWhere w = true ∧
  (w.args.map Pat.weight).sum < h.head.first.weight ∧
  (∀ v, ((w.args.flatMap Pat.vars).filter (· == v)).length ≤
    (h.head.first.vars.filter (· == v)).length)

def boundedWhereNames (h : HeadRead) (w : Where2) : Bool :=
  ((w.args.flatMap Pat.vars).all fun v => decide (((w.args.flatMap Pat.vars).filter (· == v)).length ≤
    (h.head.first.vars.filter (· == v)).length))

theorem bounded_where_names_exact (h : HeadRead) (w : Where2) :
    boundedWhereNames h w = true ↔
      ∀ v, ((w.args.flatMap Pat.vars).filter (· == v)).length ≤
        (h.head.first.vars.filter (· == v)).length := by
  simp only [boundedWhereNames,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro check v
    by_cases appeared : v ∈ w.args.flatMap Pat.vars
    · exact check v appeared
    · have e : ((w.args.flatMap Pat.vars).filter (· == v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        by_cases uv : u = v
        · exact False.elim (appeared (uv ▸ hu))
        · simp [uv]
      rw [e]
      exact Nat.zero_le _
  · exact fun check v _ => check v

/-- A conservative Paterson subfragment: a clause consumes only the
ordinary input's own pattern budget. The row binder's occurrence cannot
buy extra structural size. This is a restriction, not a language decision. -/
def checkWhereScope (rs : List Role2) (h : HeadRead) (w : Where2) : Bool :=
  (unique (rolesNamed rs w.role)).any (fun r => fitsClauseRole r w) &&
    nonGeneratingWhere w && decide ((w.args.map Pat.weight).sum < h.head.first.weight) &&
    boundedWhereNames h w

theorem named_role_any_exact (rs : List Role2) (name : String)
    (p : Role2 → Bool) :
    (unique (rolesNamed rs name)).any p = true ↔
      ∃ r, rolesNamed rs name = [r] ∧ p r = true := by
  cases read : unique (rolesNamed rs name) with
  | none =>
    simp only [Option.any,Bool.false_eq_true,false_iff]
    rintro ⟨r,m,_⟩
    have impossible := (unique_exact _ _).mpr m
    rw [read] at impossible
    contradiction
  | some r =>
    simp only [Option.any]
    constructor
    · exact fun fit => ⟨r,(unique_exact _ _).mp read,fit⟩
    · rintro ⟨r',m,fit⟩
      cases Option.some.inj (read.symm.trans ((unique_exact _ _).mpr m))
      exact fit

theorem check_where_scope_exact (rs : List Role2) (h : HeadRead) (w : Where2) :
    checkWhereScope rs h w = true ↔ WhereLexicallyScoped rs h w := by
  simp [checkWhereScope,WhereLexicallyScoped,named_role_any_exact,fits_clause_role_exact,
    bounded_where_names_exact,and_assoc]

structure WhereCandidate654 where
  head : HeadRead
  clauses : List WhereAt
  methods : ImplMethods
  deriving DecidableEq, Repr

def matchingOriginalRow (ss : List (OriginalFile × Block)) (m : ImplMethods) :
    List (OriginalFile × Block) :=
  ss.filter fun s => decide (readRowImplMethods s.1 s.2 = some m)

inductive RowsWithMethodsWritten (m : ImplMethods) :
    List (OriginalFile × Block) → List (OriginalFile × Block) → Prop where
  | nil : RowsWithMethodsWritten m [] []
  | skip {s tail out} : ¬ RowImplMethodsWritten s.1 s.2 m →
      RowsWithMethodsWritten m tail out → RowsWithMethodsWritten m (s::tail) out
  | keep {s tail out} : RowImplMethodsWritten s.1 s.2 m →
      RowsWithMethodsWritten m tail out → RowsWithMethodsWritten m (s::tail) (s::out)

theorem matching_row_split (s : OriginalFile × Block) (ss : List (OriginalFile × Block)) (m : ImplMethods) :
    matchingOriginalRow (s::ss) m =
      if readRowImplMethods s.1 s.2 = some m then s :: matchingOriginalRow ss m
      else matchingOriginalRow ss m := by
  simp [matchingOriginalRow,List.filter_cons]

theorem rows_with_methods_exact (ss out : List (OriginalFile × Block)) (m : ImplMethods) :
    matchingOriginalRow ss m = out ↔ RowsWithMethodsWritten m ss out := by
  constructor
  · intro eq
    subst out
    induction ss with
    | nil => exact .nil
    | cons s ss ih =>
      rw [matching_row_split]
      split
      · rename_i row
        exact .keep ((row_impl_methods_exact _ _ _).mp row) ih
      · rename_i no
        exact .skip (fun h => no ((row_impl_methods_exact _ _ _).mpr h)) ih
  · intro all
    induction all with
    | nil => rfl
    | skip h _ ih =>
      have no := fun read => h ((row_impl_methods_exact _ _ _).mp read)
      simp [matching_row_split,ih]
      exact no
    | keep h _ ih =>
      simp [matching_row_split,(row_impl_methods_exact _ _ _).mpr h,ih]

def readOneWhereCandidate (e : ReadEntry) (rs : List Role2)
    (a : ArgumentRead) (m : ImplMethods) : Option WhereCandidate654 := do
  let (f,b) ← unique (matchingOriginalRow (staticChildSites e) m)
  let (h,ws) ← readOriginalWhere f b
  if h.head.nominal == a.nominal && decide (FreshHead h) &&
      (unique (rolesNamed rs h.head.role)).any (fun r =>
        r.arity == 2 && r.declaration.method == a.call.method) &&
      ws.all (fun w => checkWhereScope rs h w.clause) then
    some ⟨h,ws,m⟩
  else none

def WhereCandidateWritten (e : ReadEntry) (rs : List Role2) (a : ArgumentRead)
    (m : ImplMethods) (u : WhereCandidate654) : Prop :=
  ∃ s, RowsWithMethodsWritten m (staticChildSites e) [s] ∧
    OriginalWhereWritten s.1 s.2 u.head u.clauses ∧
    u.head.head.nominal = a.nominal ∧ FreshHead u.head ∧
    (∃ r, rolesNamed rs u.head.head.role = [r] ∧ r.arity = 2 ∧ r.declaration.method = a.call.method) ∧
    (∀ w ∈ u.clauses, WhereLexicallyScoped rs u.head w.clause) ∧ u.methods = m

theorem one_where_candidate_exact (e : ReadEntry) (rs : List Role2) (a : ArgumentRead)
    (m : ImplMethods) (u : WhereCandidate654) :
    readOneWhereCandidate e rs a m = some u ↔ WhereCandidateWritten e rs a m u := by
  constructor
  · intro read
    unfold readOneWhereCandidate at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨⟨f,b⟩,uniqueRow,⟨h,ws⟩,orig,rest⟩ := read
    dsimp only at rest
    split at rest
    · rename_i ok
      cases Option.some.inj rest
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,named_role_any_exact,
        List.all_eq_true,check_where_scope_exact] at ok
      exact ⟨(f,b),(rows_with_methods_exact _ _ _).mp ((unique_exact _ _).mp uniqueRow),
        (original_where_exact _ _ _ _).mp orig,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,rfl⟩
    · contradiction
  · rintro ⟨⟨f,b⟩,location,whereW,nom,fresh,roleOK,all,which⟩
    have choose := (unique_exact _ _).mpr ((rows_with_methods_exact _ _ _).mpr location)
    have orig := (original_where_exact _ _ _ _).mpr whereW
    have named : (unique (rolesNamed rs u.head.head.role)).any
        (fun r => r.arity == 2 && r.declaration.method == a.call.method) = true := by
      simpa only [named_role_any_exact,Bool.and_eq_true,beq_iff_eq] using roleOK
    have checks := List.all_eq_true.mpr (fun w mw => (check_where_scope_exact _ _ _).mpr (all w mw))
    cases u with
    | mk h clauses methods =>
      dsimp only at *
      subst methods
      simp [readOneWhereCandidate,choose,orig,nom,fresh,named]
      exact List.all_eq_true.mp checks

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
