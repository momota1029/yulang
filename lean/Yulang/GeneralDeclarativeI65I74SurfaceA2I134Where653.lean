import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Direct653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

structure WhereAt where
  clause : Where2
  span : FileSite
  deriving DecidableEq, Repr

/-- A where input of this extension is still ordinary value kind; the
fresh return-row binder must not be copied into it. Named outputs do not
supply eligibility or input cycles. -/
def RowBinderOutOfWhere (h : HeadRead) (w : Where2) : Prop :=
  h.head.binder ∉ w.args.flatMap Pat.vars

instance (h : HeadRead) (w : Where2) : Decidable (RowBinderOutOfWhere h w) := by
  unfold RowBinderOutOfWhere; infer_instance

instance (f : OriginalFile) (s : FileSite) (t : String) : Decidable (sliceWritten f s t) := by
  unfold sliceWritten; infer_instance

def readWhereLines (f : OriginalFile) (b : Block) (h : HeadRead) (pre : String) :
    List String → Option (List WhereAt)
  | [] => some []
  | line::rest => do
    let w ← parseWhere2 line
    let s := tokenSite b pre line
    if w.emit = line ∧ RowBinderOutOfWhere h w ∧ sliceWritten f s line then
      let tail ← readWhereLines f b h (pre ++ line ++ "\n") rest
      return ⟨w,s⟩ :: tail
    else none

/-- Ordered lexical readback of the independent original Where2 inputs. -/
inductive WhereWindowsWritten (f : OriginalFile) (b : Block) (h : HeadRead) :
    String → List String → List WhereAt → Prop where
  | nil (pre : String) : WhereWindowsWritten f b h pre [] []
  | step {pre line rest w rows} : parseWhere2 line = some w → w.emit = line →
      RowBinderOutOfWhere h w → sliceWritten f (tokenSite b pre line) line →
      WhereWindowsWritten f b h (pre ++ line ++ "\n") rest rows →
      WhereWindowsWritten f b h pre (line::rest) (⟨w,tokenSite b pre line⟩::rows)

theorem where_lines_exact (f : OriginalFile) (b : Block) (h : HeadRead) (pre : String)
    (source : List String) (out : List WhereAt) :
    readWhereLines f b h pre source = some out ↔ WhereWindowsWritten f b h pre source out := by
  constructor
  · intro read
    induction source generalizing pre out with
    | nil =>
      cases Option.some.inj read
      exact .nil _
    | cons line rest ih =>
      unfold readWhereLines at read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
      obtain ⟨w,hw,tail⟩ := read
      split at tail
      · rename_i checks
        obtain ⟨rows,hr,eq⟩ := Option.bind_eq_some_iff.mp tail
        cases Option.some.inj eq
        exact .step hw checks.1 checks.2.1 checks.2.2 (ih _ _ hr)
      · contradiction
  · intro written
    induction written with
    | nil => rfl
    | step parsed line binder span _ ih =>
      simp only [readWhereLines,parsed,Option.bind_eq_bind,Option.bind_some,line,binder,
        span,and_self,ite_true,ih]
      rfl

/-- Read a prefix of the original where rows. The remaining body and
named output positions are not classified by this lexical helper. -/
def readOriginalWhere (f : OriginalFile) (b : Block) :
    Option (HeadRead × List WhereAt) := do
  let h ← readHead f b
  let hd::body := splitAll b.text "\n" | none
  let ws ← readWhereLines f b h (hd ++ "\n") (body.takeWhile (·.startsWith "    where "))
  return (h,ws)

def hasDirectCycle (x : Shape) : Bool :=
  match x with | .cycle _ => true | _ => false

def capForWhere (h : HeadRead) (v : Shape) : List Captured :=
  captured h.head.first v 0 ⟨h.headerSite.lo,h.headerSite.hi⟩ []

def seenWhereCycle (h : HeadRead) (v : Shape) (ws : List WhereAt) : Bool :=
  firstMatch v h && ws.any fun w => w.clause.args.any fun p =>
    match p with
    | .var name => (capForWhere h v).any (fun c => c.name == name && hasDirectCycle c.shape)
    | _ => false

def WhereCycleWritten (h : HeadRead) (v : Shape) (ws : List WhereAt) : Prop :=
  KeptByFirst v h ∧ ∃ w ∈ ws, ∃ binder, Pat.var binder ∈ w.clause.args ∧
    CycleCaptured h.head.first v binder

theorem where_cycle_exact (h : HeadRead) (v : Shape) (ws : List WhereAt) :
    seenWhereCycle h v ws = true ↔ WhereCycleWritten h v ws := by
  have direct (v : Shape) : hasDirectCycle v = true ↔ ∃ n,v = .cycle n := by
    cases v <;> simp [hasDirectCycle]
  have capture (n : String) :
      (capForWhere h v).any (fun c => c.name == n && hasDirectCycle c.shape) = true ↔
      CycleCaptured h.head.first v n := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,direct,capForWhere]
    exact capture_cyclic_value_iff _ _ _ _ _ _
  simp only [seenWhereCycle,Bool.and_eq_true,first_match_exact,List.any_eq_true,WhereCycleWritten]
  constructor
  · rintro ⟨fit,w,mem,p,has,chosen⟩
    cases p <;> try contradiction
    rename_i name
    exact ⟨fit,w,mem,name,has,(capture name).mp chosen⟩
  · rintro ⟨fit,w,mem,name,has,cyc⟩
    exact ⟨fit,w,mem,.var name,has,(capture name).mpr cyc⟩

/-- Distinguish original truth about a value capture's name from the row
binder spelling. No row-side synthetic nominal is scanned here. -/
theorem where_value_cannot_capture_row (h : HeadRead) (v : Shape) (fresh : FreshHead h) :
    ¬ CycleCaptured h.head.first v h.head.binder := by
  intro cyc
  obtain ⟨c,hc,cn,_⟩ := (capture_cyclic_value_iff h.head.first v 0
    ⟨h.headerSite.lo,h.headerSite.hi⟩ [] _).mpr cyc
  have mem : c.name ∈ (capForWhere h v).map Captured.name := List.mem_map.mpr ⟨c,hc,rfl⟩
  have actual := (captured_names_sublist h.head.first v 0 ⟨h.headerSite.lo,h.headerSite.hi⟩ []).subset mem
  exact fresh (cn ▸ actual)

def OriginalWhereWritten (f : OriginalFile) (b : Block) (h : HeadRead) (ws : List WhereAt) : Prop :=
  HeadWritten f b h ∧ ∃ hd lines, splitAll b.text "\n" = hd::lines ∧
    WhereWindowsWritten f b h (hd ++ "\n") (lines.takeWhile (·.startsWith "    where ")) ws

theorem original_where_exact (f : OriginalFile) (b : Block) (h : HeadRead) (ws : List WhereAt) :
    readOriginalWhere f b = some (h,ws) ↔ OriginalWhereWritten f b h ws := by
  constructor
  · intro read
    unfold readOriginalWhere at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨head,hh,rest⟩ := read
    split at rest
    next hd lines all =>
      obtain ⟨data,whereRead,got⟩ := by
        simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using rest
      cases Option.some.inj got
      exact ⟨(head_exact _ _ _).mp hh,hd,lines,all,(where_lines_exact _ _ _ _ _ _).mp whereRead⟩
    next => contradiction
  · rintro ⟨source,hd,lines,all,whereWritten⟩
    have headRead := (head_exact _ _ _).mpr source
    have clauses := (where_lines_exact _ _ _ _ _ _).mpr whereWritten
    simp [readOriginalWhere,headRead,all,clauses]

def whereElection (x : Shape) (rows : List (HeadRead × List WhereAt)) : OriginalElection :=
  if rows.any (fun p => seenWhereCycle p.1 x p.2) then .rejectedK2
  else plainElection x (rows.map Prod.fst)

def WhereElectionWritten (x : Shape) (rows : List (HeadRead × List WhereAt))
    (out : OriginalElection) : Prop :=
  ((∃ p ∈ rows, WhereCycleWritten p.1 x p.2) ∧ out = .rejectedK2) ∨
  ((∀ p ∈ rows, ¬ WhereCycleWritten p.1 x p.2) ∧
    ElectionPlainWritten x (rows.map Prod.fst) out)

/-- Conditional on the actual loaded row roster, the original-position
where cycle detector has priority over an otherwise clean keeper or
ambiguity. Named outputs play no role in this computation. This
theorem does not extend the I-134 static/producer packet to where. -/
theorem where_election_exact (x : Shape) (rows : List (HeadRead × List WhereAt))
    (out : OriginalElection) : whereElection x rows = out ↔ WhereElectionWritten x rows out := by
  unfold whereElection WhereElectionWritten
  have covered : rows.any (fun p => seenWhereCycle p.1 x p.2) = true ↔
      ∃ p ∈ rows, WhereCycleWritten p.1 x p.2 := by
    simp only [List.any_eq_true,where_cycle_exact]
  cases hs : rows.any (fun p => seenWhereCycle p.1 x p.2) with
  | true =>
    have yes := covered.mp hs
    have notNo : ¬ (∀ p ∈ rows, ¬ WhereCycleWritten p.1 x p.2) := by
      rintro no
      obtain ⟨p,m,cycle⟩ := yes
      exact no p m cycle
    simp only [ite_true]
    constructor
    · intro hit
      exact Or.inl ⟨yes,hit.symm⟩
    · rintro (⟨_,hit⟩ | ⟨no,_⟩)
      · exact hit.symm
      · exact False.elim (notNo no)
  | false =>
    have none : ∀ p ∈ rows, ¬ WhereCycleWritten p.1 x p.2 := by
      intro p mem hit
      have got := covered.mpr ⟨p,mem,hit⟩
      rw [hs] at got
      contradiction
    have notHit : ¬ ∃ p ∈ rows, WhereCycleWritten p.1 x p.2 := by
      rintro ⟨p,mem,h⟩
      exact none p mem h
    simp only [Bool.false_eq_true,ite_false,plain_election_exact]
    constructor
    · intro valid
      exact Or.inr ⟨none,valid⟩
    · rintro (⟨bad,_⟩ | ⟨_,ok⟩)
      · exact False.elim (notHit bad)
      · exact ok

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
