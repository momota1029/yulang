import Goal.GraphDemandStructure
import Goal.CloseWrittenType
import Goal.GroundCheck
import Goal.GraphFreeDemand

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProjectionGraph

/-- Compare the actual indices. The default `BEq (Fin n)` comes through
the bundled `Std.LinearOrderPackage`, whose proof term imports
`Classical.choice` even though its equality test executes. Keep that
package out of the executable dependency graph. -/
local instance projectionFinBEq {n : Nat} : BEq (Fin n) :=
  ⟨fun a b => a.val == b.val⟩

local instance projectionFinLawfulBEq {n : Nat} : LawfulBEq (Fin n) where
  eq_of_beq h := Fin.ext (beq_iff_eq.mp h)
  rfl := by intro a; exact beq_self_eq_true a.val

/-- Read only parameter-to-single-field constraints. This is a witness
heuristic; equality of slots in its graph is not a bound of the scheme. -/
structure Edge (n : Nat) where
  receiver : Fin n
  label : Nat
  payload : Fin n
  deriving DecidableEq

def decode {n : Nat} : Bound (Fin n) → Option (Edge n)
  | .subtype (.param i) (.record (.cons label (.param j) .nil)) => some ⟨i,label,j⟩
  | _ => none

abbrev Partition (n : Nat) := Array (Fin n)

def Partition.rep {n : Nat} (p : Partition n) (i : Fin n) : Fin n :=
  p.getD i.val i

def identity (n : Nat) : Partition n := Array.ofFn id

def merge {n : Nat} (p : Partition n) (i j : Fin n) : Partition n :=
  let ri := p.rep i
  let rj := p.rep j
  if ri = rj then p
  else if ri.val < rj.val then p.map (fun x => if x = rj then ri else x)
  else p.map (fun x => if x = ri then rj else x)

def agree {n : Nat} (p : Partition n) (a b : Edge n) : Partition n :=
  if a.label == b.label && p.rep a.receiver == p.rep b.receiver then
    merge p a.payload b.payload
  else p

def round {n : Nat} (edges : List (Edge n)) (p : Partition n) : Partition n :=
  edges.foldl (fun t x => edges.foldl (fun u y => agree u x y) t) p

def saturate {n : Nat} (edges : List (Edge n)) : Nat → Partition n → Partition n
  | 0, p => p
  | budget+1, p =>
    let next := round edges p
    if next == p then p else saturate edges budget next

/-- Group equal labels by the representative at the start of the pass.
This avoids all ordered pairs of edges. A subsequent pass picks up new
receiver equivalences; users of this proposal still certify the bounds. -/
def bucketRound {n : Nat} (edges : List (Edge n)) (p : Partition n) : Partition n :=
  let initial : Array (List (Nat × Fin n)) := Array.replicate n []
  (edges.foldl (fun (state : Array (List (Nat × Fin n)) × Partition n) e =>
    let receiver := (p.rep e.receiver).val
    let bucket := state.1.getD receiver []
    match bucket.find? (fun pair => pair.1 == e.label) with
    | some prior => (state.1,merge state.2 prior.2 e.payload)
    | none => (state.1.setIfInBounds receiver ((e.label,e.payload)::bucket),state.2))
    (initial,p)).2

def bucketSaturate {n : Nat} (edges : List (Edge n)) : Nat → Partition n → Partition n
  | 0,p => p
  | fuel+1,p =>
    let next := bucketRound edges p
    if next == p then p else bucketSaturate edges fuel next

def relabel {n : Nat} (p : Partition n) (e : Edge n) : Edge n :=
  ⟨p.rep e.receiver,e.label,p.rep e.payload⟩

/-- Retain the earliest occurrence of each label after a separate
consistency check. The authored output record order is not changed. -/
def plan {n : Nat} (edges : List (Edge n)) (i : Fin n) : List (Edge n) :=
  (edges.filter (fun e => e.receiver == i)).eraseDups

def consistent {n : Nat} (edges : List (Edge n)) : Bool :=
  edges.all (fun x => edges.all (fun y =>
    !(x.receiver == y.receiver && x.label == y.label) || x.payload == y.payload))

theorem consistent_eq {n : Nat} {edges : List (Edge n)}
    (verified : consistent edges = true) {x y : Edge n}
    (inX : x ∈ edges) (inY : y ∈ edges) (sameReceiver : x.receiver = y.receiver)
    (sameLabel : x.label = y.label) : x.payload = y.payload := by
  simp only [consistent,List.all_eq_true] at verified
  have checked := verified x inX y inY
  simpa [sameReceiver,sameLabel] using checked

abbrev Memo (_n : Nat) := Array (Option MonoTy)

def lookup {n : Nat} (memo : Memo n) (i : Fin n) : Option MonoTy :=
  memo.getD i.val none

def shape {n : Nat} (memo : Memo n) (slots : List (Edge n)) : Option MonoTy := do
  let fs ← slots.mapM fun e => (lookup memo e.payload).map (fun t => (e.label,t))
  -- Only materialize small candidates. A bound on this proposal is not a
  -- purported small-model theorem for all source-generated bounds.
  if (fs.foldl (fun count row => count+1+GroundCheck.nodeCount row.2) 1) ≤ 256 then
    some (.record (fs.foldr (fun (label,t) rest => .cons label t rest) .nil))
  else none

def fill {n : Nat} (edges : List (Edge n)) (seed : Fin n → MonoTy) (memo : Memo n) : Memo n :=
  Array.ofFn fun i =>
    match lookup memo i with
    | some ready => some ready
    | none => match plan edges i with
      | [] => some (seed i)
      | front::tail => shape memo (front::tail)

def tables {n : Nat} (edges : List (Edge n)) (seed : Fin n → MonoTy) : Nat → Memo n → Memo n
  | 0, memo => memo
  | passes+1, memo =>
    let next := fill edges seed memo
    if (next.filter Option.isSome).size == (memo.filter Option.isSome).size then memo
    else tables edges seed passes next

def hasSharedNestedEdge {n : Nat} (edges : List (Edge n)) : Bool :=
  edges.any fun x => edges.any fun y =>
    x.receiver == y.receiver && x.label == y.label && x.payload != y.payload &&
      edges.any (fun z => z.receiver == x.payload || z.receiver == y.payload)

/-- Propose a nested record assignment by grouping same-label reads of
the same source, recursively materializing the shared child shape, and
copying it to each original occurrence. A cyclic or oversized plan is
not grounds for rejecting a program: it only discards this proposal. -/
def propose {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) := do
  let edges := bounds.filterMap decode
  if n ≤ 128 && edges.length ≤ 48 && hasSharedNestedEdge edges then
    let grouping := saturate edges n (identity n)
    let graph := (edges.map (relabel grouping)).eraseDups
    if consistent graph then
      let memo := tables graph seed (n+1) (Array.ofFn (fun (_ : Fin n) => none))
      if graph.all (fun e => (lookup memo e.receiver).isSome && (lookup memo e.payload).isSome) then
        some fun i =>
          let rep := grouping.rep i
          if graph.any (fun e => e.receiver == rep || e.payload == rep) then lookup memo rep
          else none
      else none
    else none
  else none

end Yulang.Goal.ProjectionGraph

namespace Yulang.Goal.ProjectionGraph
namespace SignedPaths


open Lexical GraphFreeDemand


/-- Closed, additive-free endpoints. A record is a spine here, so the
same recursion preserves the written order in both polarities. -/
private inductive EndpointShape where
  | any | never | int | bool | unit | nominal (family : Nat)
  | arrow (argument result : EndpointShape)
  | emptyRecord
  | recordField (label : Nat) (value rest : EndpointShape)
  deriving BEq, ReflBEq, LawfulBEq

mutual
  private def EndpointShape.ty {α : Type} (p : Polarity) : EndpointShape → Ty α p
    | .any => .any
    | .never => .never
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .nominal family => .nominal family
    | .arrow arg result =>
      match p with
      | .producer => .arrow (arg.ty .demand) (result.ty .producer)
      | .demand => .arrow (arg.ty .producer) (result.ty .demand)
    | .emptyRecord => .record .nil
    | .recordField l v rs => .record (.cons l (v.ty p) (rs.row p))
  termination_by structural a => a

  private def EndpointShape.row {α : Type} (p : Polarity) : EndpointShape → RecordTy α p
    | .recordField l v rs => .cons l (v.ty p) (rs.row p)
    | _ => .nil
  termination_by structural a => a
end

mutual
  private def EndpointShape.read {α : Type} : {p : Polarity} → Ty α p → Option EndpointShape
    | _, .any => some .any
    | _, .never => some .never
    | _, .int => some .int
    | _, .bool => some .bool
    | _, .unit => some .unit
    | _, .nominal family => some (.nominal family)
    | _, .arrow input output => do
      let d ← read input
      let r ← read output
      some (.arrow d r)
    | _, .record fs => readRow fs
    | _, _ => none
  termination_by structural _ t => t

  private def EndpointShape.readRow {α : Type} : {p : Polarity} → RecordTy α p → Option EndpointShape
    | _, .nil => some .emptyRecord
    | _, .cons l v rs => do
      let h ← read v
      let tail ← readRow rs
      some (.recordField l h tail)
  termination_by structural _ fs => fs
end

private theorem endpoint_read_same {α : Type} {p : Polarity} (t : Ty α p) :
    ∀ shape : EndpointShape, EndpointShape.read t = some shape → shape.ty p = t := by
  apply Ty.rec (motive_1 := fun mode ty =>
      ∀ shape : EndpointShape, EndpointShape.read ty = some shape → shape.ty mode = ty)
    (motive_2 := fun mode fs =>
      ∀ shape : EndpointShape, EndpointShape.readRow fs = some shape →
        shape.row mode = fs ∧ shape.ty mode = .record fs) (t := t)
  case param => intros; contradiction
  case union | inter => intros; contradiction
  case int | bool | unit | any | never =>
    intro mode shape found
    simp [EndpointShape.read] at found
    subst shape
    cases mode <;> rfl
  case nominal =>
    intro _ family shape found
    have eq : EndpointShape.nominal family = shape := Option.some.inj found
    subst shape
    rfl
  case arrow =>
    intro p input output ihIn ihOut shape found
    cases d : EndpointShape.read input <;> cases o : EndpointShape.read output
    all_goals try (simp [EndpointShape.read,d,o] at found; done)
    rename_i headArg headOut
    have eq : EndpointShape.arrow headArg headOut = shape := by simpa [EndpointShape.read,d,o] using found
    subst shape
    have lowered := ihIn _ d
    have raised := ihOut _ o
    cases p <;> simp only [Polarity.flip] at lowered
    all_goals simp only [EndpointShape.ty,lowered,raised]
  case record =>
    intro p fields ih shape found
    exact (ih shape found).2
  case nil =>
    intro p shape found
    have isEmpty : EndpointShape.emptyRecord = shape := Option.some.inj found
    subst shape
    exact ⟨rfl,rfl⟩
  case cons =>
    intro p l v rest onValue onRest shape found
    cases d : EndpointShape.read v <;> cases o : EndpointShape.readRow rest
    all_goals try (simp [EndpointShape.readRow,d,o] at found; done)
    rename_i vh rh
    have eq : EndpointShape.recordField l vh rh = shape := by
      simpa [EndpointShape.readRow,d,o] using found
    subst shape
    exact ⟨by simp [EndpointShape.row,onValue _ d,(onRest _ o).1],
      by simp [EndpointShape.ty,onValue _ d,(onRest _ o).1]⟩

private theorem endpoint_subst_with_row {n : Nat} (a : Assignment n) (head : EndpointShape) :
    (∀ p, (head.ty (α := Fin n) p).subst a = head.ty p) ∧
    (∀ p, (head.row (α := Fin n) p).subst a = head.row p) := by
  induction head with
  | arrow arg out aIH oIH =>
    refine ⟨?_,fun _ => rfl⟩
    intro p
    cases p with
    | producer =>
      change Ty.arrow ((arg.ty (α := Fin n) .demand).subst a)
        ((out.ty (α := Fin n) .producer).subst a) =
        Ty.arrow (arg.ty .demand) (out.ty .producer)
      rw [aIH.1 .demand,oIH.1 .producer]
    | demand =>
      change Ty.arrow ((arg.ty (α := Fin n) .producer).subst a)
        ((out.ty (α := Fin n) .demand).subst a) =
        Ty.arrow (arg.ty .producer) (out.ty .demand)
      rw [aIH.1 .producer,oIH.1 .demand]
  | recordField label val rest vIH rIH =>
    exact ⟨fun p => by simp [EndpointShape.ty,Ty.subst,RecordTy.subst,vIH.1 p,rIH.2 p],
      fun p => by simp [EndpointShape.row,RecordTy.subst,vIH.1 p,rIH.2 p]⟩
  | _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

private theorem endpoint_subst {n : Nat} {p : Polarity} (a : Assignment n) (head : EndpointShape) :
    (head.ty (α := Fin n) p).subst a = head.ty p := (endpoint_subst_with_row a head).1 p

private theorem endpoint_probes_with_row (head : EndpointShape) :
    (∀ (p q : Polarity) (c : CastTable) (k : Nat) (test : Probe),
      test.holdsAt c k (head.ty p) ↔ test.holdsAt c k (head.ty q)) ∧
    (∀ (p q : Polarity) (c : CastTable) (k label : Nat) (test : Probe),
      (Probe.field label test).holdsAt c k (.record (head.row p)) ↔
        (Probe.field label test).holdsAt c k (.record (head.row q))) := by
  induction head with
  | arrow arg ret aIH bIH =>
    refine ⟨?_, fun p q c k label test => by cases k <;> rfl⟩
    intro p q c k test
    have domain := aIH.1
    have codomain := bIH.1
    cases p <;> cases q <;> try rfl
    case producer.demand =>
      cases k <;> cases test <;> try rfl
      · rename_i argument probe
        exact and_congr_right (fun _ => codomain .producer .demand c 0 probe)
      · rename_i k argument probe
        have res := codomain .producer .demand c (k+1) probe
        constructor
        · intro h
          exact ⟨fun z hz => h.1 z ((domain .producer .demand CastTable.empty k z).mp hz),
            res.mp h.2⟩
        · intro h
          exact ⟨fun z hz => h.1 z ((domain .producer .demand CastTable.empty k z).mpr hz),
            res.mpr h.2⟩
    case demand.producer =>
      symm
      cases k <;> cases test <;> try rfl
      · rename_i argument probe
        exact and_congr_right (fun _ => codomain .producer .demand c 0 probe)
      · rename_i k argument probe
        have res := codomain .producer .demand c (k+1) probe
        constructor
        · intro h
          exact ⟨fun z hz => h.1 z ((domain .producer .demand CastTable.empty k z).mp hz),
            res.mp h.2⟩
        · intro h
          exact ⟨fun z hz => h.1 z ((domain .producer .demand CastTable.empty k z).mpr hz),
            res.mpr h.2⟩
  | recordField label value rest vIH rIH =>
    have rowAgrees (p q : Polarity) (c : CastTable) (k f : Nat) (test : Probe) :
        (Probe.field f test).holdsAt c k (.record ((EndpointShape.recordField label value rest).row p)) ↔
          (Probe.field f test).holdsAt c k (.record ((EndpointShape.recordField label value rest).row q)) := by
      rw [CastExtension.holds_field,CastExtension.holds_field]
      by_cases same : label = f
      · subst f
        simpa [EndpointShape.row,CastExtension.fieldAt] using vIH.1 p q c k test
      · have inherited := rIH.2 p q c k f test
        rw [CastExtension.holds_field,CastExtension.holds_field] at inherited
        simpa [EndpointShape.row,CastExtension.fieldAt,same] using inherited
    refine ⟨?_,rowAgrees⟩
    intro p q c k test
    cases test <;> try (cases k <;> rfl)
    case field f test => exact rowAgrees p q c k f test
  | _ =>
    refine ⟨?_,?_⟩
    · intro p q c k test
      cases k <;> cases test <;> rfl
    · intro p q c k label test
      cases k <;> rfl

private theorem endpoint_probes (head : EndpointShape) (p q : Polarity) (c : CastTable)
    (k : Nat) (test : Probe) :
    test.holdsAt c k (head.ty p) ↔ test.holdsAt c k (head.ty q) :=
  (endpoint_probes_with_row head).1 p q c k test


/-- A required terminal head, reached by a possibly empty chain of written
first-visible record labels. Any contributes no terminal constraint. -/
private structure Ask where
  labels : List Nat
  head : EndpointShape
  deriving BEq, ReflBEq, LawfulBEq

private def shape {α : Type} (p : Polarity) (last : EndpointShape) : List Nat → Ty α p
  | [] => last.ty p
  | l::tail => .record (.cons l (shape p last tail) .nil)


/-- Retain the record-head test, expose each visible field, and discard
later occurrences of that field. Arrow types are left intact, including
any closed record they contain contravariantly. -/
private def Ask.under (label : Nat) (ask : Ask) : Ask :=
  ⟨label::ask.labels,ask.head⟩

private def fieldsUnder (label : Nat) (first rest : List Ask) : List Ask :=
  first.map (Ask.under label) ++ rest.filter (fun a => a.labels.head? != some label)

private def recordMark : Ask := ⟨[], .emptyRecord⟩

mutual
  private def EndpointShape.paths : EndpointShape → List Ask
    | .recordField label value rest =>
      recordMark :: fieldsUnder label value.paths rest.fieldPaths
    | a => [⟨[],a⟩]
  termination_by structural a => a

  private def EndpointShape.fieldPaths : EndpointShape → List Ask
    | .recordField label value rest => fieldsUnder label value.paths rest.fieldPaths
    | _ => []
  termination_by structural a => a
end

private theorem ask_under {p : Polarity} (casts : CastTable) (k : Nat) (f g : Nat) (q : Probe)
    (a : Ask) :
    (Probe.field g q).holdsAt casts k (shape p (a.under f).head (a.under f).labels) ↔
      f = g ∧ q.holdsAt casts k (shape p a.head a.labels) := by
  change (Probe.field g q).holdsAt casts k (.record (.cons f (shape p a.head a.labels) .nil)) ↔ _
  rw [CastExtension.holds_field]
  by_cases same : f = g <;> simp [CastExtension.fieldAt,same]

private def Labelled (ps : List Ask) : Prop :=
  ∀ a ∈ ps, ∃ f rest, a.labels = f::rest

private theorem fieldsUnder_labelled (label : Nat) (first rest : List Ask)
    (tail : Labelled rest) : Labelled (fieldsUnder label first rest) := by
  intro a found
  rcases List.mem_append.mp found with own | prior
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp own
    exact ⟨label,x.labels,rfl⟩
  · exact tail a (List.mem_filter.mp prior).1

private def Observes {p : Polarity} (type : Ty Empty p) (paths : List Ask) : Prop :=
  ∀ (c : CastTable) (k : Nat) (q : Probe),
    q.holdsAt c k type ↔ ∃ a ∈ paths, q.holdsAt c k (shape p a.head a.labels)

private def FieldObserves {p : Polarity} (row : RecordTy Empty p) (paths : List Ask) : Prop :=
  ∀ (c : CastTable) (k label : Nat) (q : Probe),
    (Probe.field label q).holdsAt c k (.record row) ↔
      ∃ a ∈ paths, (Probe.field label q).holdsAt c k (shape p a.head a.labels)


private theorem cons_field_observations {p : Polarity} (label : Nat)
    {value : Ty Empty p} {rest : RecordTy Empty p} {xs ys : List Ask}
    (head : Observes value xs) (tail : FieldObserves rest ys) (labelled : Labelled ys) :
    FieldObserves (.cons label value rest) (fieldsUnder label xs ys) := by
  intro c k f q
  by_cases first : label = f
  · subst f
    rw [CastExtension.holds_field]
    simp only [CastExtension.fieldAt,ite_true,Option.some.injEq,
      exists_eq_left']
    rw [head c k q]
    constructor
    · rintro ⟨a,found,obs⟩
      exact ⟨a.under label,List.mem_append_left _ (List.mem_map.mpr ⟨a,found,rfl⟩),
        (ask_under c k _ _ q a).mpr ⟨rfl,obs⟩⟩
    · rintro ⟨a,found,obs⟩
      rcases List.mem_append.mp found with own | prior
      · obtain ⟨v,used,rfl⟩ := List.mem_map.mp own
        exact ⟨v,used,((ask_under c k _ _ q v).mp obs).2⟩
      · have notFirst := (List.mem_filter.mp prior).2
        obtain ⟨f,ls,eq⟩ := labelled a (List.mem_filter.mp prior).1
        have same : f = label := by
          by_cases h : f = label
          · exact h
          · rw [eq] at obs
            obtain ⟨_,bad,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp obs
            simp [CastExtension.fieldAt,h] at bad
        simp [eq,same] at notFirst
  · have selector :
        (Probe.field f q).holdsAt c k
          (.record (.cons label value rest)) ↔
          (Probe.field f q).holdsAt c k (.record rest) := by
      rw [CastExtension.holds_field,CastExtension.holds_field]
      simp [CastExtension.fieldAt,first]
    rw [selector,tail c k f q]
    constructor
    · rintro ⟨a,found,obs⟩
      refine ⟨a,List.mem_append_right _
        (List.mem_filter.mpr ⟨found,?_⟩),obs⟩
      obtain ⟨slot,ls,eq⟩ := labelled a found
      have same : slot = f := by
        by_cases h : slot = f
        · exact h
        · rw [eq] at obs
          obtain ⟨_,bad,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp obs
          simp [CastExtension.fieldAt,h] at bad
      simp [eq,same,Ne.symm first]
    · rintro ⟨a,found,obs⟩
      rcases List.mem_append.mp found with own | prior
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp own
        exact False.elim (first ((ask_under c k _ _ q v).mp obs).1)
      · exact ⟨a,(List.mem_filter.mp prior).1,obs⟩

/-- A record is observed by its head and exactly the paths below its
first-visible fields. The empty row therefore still has a real test. -/
private theorem record_observations {p : Polarity} {row : RecordTy Empty p} {ps : List Ask}
    (fields : FieldObserves row ps) (labelled : Labelled ps) :
    Observes (.record row) (recordMark::ps) := by
  intro c k q
  have headMark : recordMark ∈ recordMark :: ps := List.mem_cons_self
  constructor
  · intro obs
    cases q with
    | trivial => exact ⟨_,headMark,CastExtension.triv _ _ _⟩
    | records => exact ⟨_,headMark,by cases k <;> exact True.intro⟩
    | field f q =>
      obtain ⟨a,found,tested⟩ := (fields c k f q).mp obs
      exact ⟨a,List.mem_cons_of_mem _ found,tested⟩
    | _ => cases k <;> contradiction
  · rintro ⟨a,found,seen⟩
    rcases List.mem_cons.mp found with rfl | child
    · cases q with
      | field f q =>
        obtain ⟨_,bad,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
        simp [CastExtension.fieldAt] at bad
      | _ => cases k <;> exact seen
    · obtain ⟨f,ls,eq⟩ := labelled a child
      cases q with
      | field l q => exact (fields c k l q).mpr ⟨a,child,seen⟩
      | _ => rw [eq] at seen; cases k <;> exact seen

private theorem nil_field_observations {p : Polarity} :
    FieldObserves (.nil : RecordTy Empty p) [] := by
  intro c k label q
  rw [CastExtension.holds_field]
  simp [CastExtension.fieldAt]

private theorem nil_labelled : Labelled [] := by intro _ found; contradiction

/-- Exact decomposition of all observations of an additive-free endpoint,
before bounded graph propagation. -/
private theorem endpoint_path_observations (head : EndpointShape) :
    (∀ p, Observes (head.ty p) head.paths) ∧
    (∀ p, FieldObserves (head.row p) head.fieldPaths) ∧ Labelled head.fieldPaths := by
  induction head with
  | recordField label value rest valueIH restIH =>
    have fields (p : Polarity) :
        FieldObserves ((EndpointShape.recordField label value rest).row p)
          (EndpointShape.recordField label value rest).fieldPaths :=
      cons_field_observations label (valueIH.1 p) (restIH.2.1 p) restIH.2.2
    have labelled : Labelled (EndpointShape.recordField label value rest).fieldPaths :=
      fieldsUnder_labelled label _ _ restIH.2.2
    exact ⟨fun p => record_observations (fields p) labelled,fields,labelled⟩
  | _ =>
    refine ⟨?_,fun _ => nil_field_observations,nil_labelled⟩
    intro p c k q
    simp [EndpointShape.paths,shape]

/- Intersections in observed positions distribute into separate obligations.
An intersection in the negative direction of an arrow is not treated as
a pair of whole-arrow demands. -/
mutual
  private def readDemandPaths : {p : Polarity} → Ty Empty p → Option (List Ask)
    | .demand,.inter left right => do
      let a ← readDemandPaths left
      let b ← readDemandPaths right
      some (a ++ b)
    | .demand,.record r => (readDemandFields r).map (List.cons recordMark)
    | _,t => (EndpointShape.read t).map EndpointShape.paths
  termination_by structural _ t => t

  private def readDemandFields : {p : Polarity} → RecordTy Empty p → Option (List Ask)
    | .demand,.nil => some []
    | .demand,.cons label v rest => do
      let heads ← readDemandPaths v
      let tail ← readDemandFields rest
      some (fieldsUnder label heads tail)
    | .producer,_ => none
  termination_by structural _ r => r
end

private theorem readDemandPaths_exact {p : Polarity} (t : Ty Empty p) (paths : List Ask)
    (found : readDemandPaths t = some paths) : Observes t paths := by
  let TypeGoal := fun (mode : Polarity) (body : Ty Empty mode) =>
    ∀ paths, readDemandPaths body = some paths → Observes body paths
  let RowGoal := fun (mode : Polarity) (row : RecordTy Empty mode) =>
    ∀ paths, readDemandFields row = some paths → FieldObserves row paths ∧ Labelled paths
  have ofShape {p : Polarity} {t : Ty Empty p} {paths : List Ask}
      (h : (EndpointShape.read t).map EndpointShape.paths = some paths) : Observes t paths := by
    cases written : EndpointShape.read t with
    | none => simp [written] at h
    | some sh =>
      have sameTy := endpoint_read_same t sh written
      have eq : sh.paths = paths := by simpa [written] using h
      simpa only [sameTy,eq] using (endpoint_path_observations sh).1 p
  revert paths found
  show TypeGoal p t
  apply Ty.rec (motive_1 := TypeGoal) (motive_2 := RowGoal) (t := t)
  case param => intro _ param; exact nomatch param
  case int | bool | unit | never | any =>
    intro mode paths written
    cases mode <;> exact ofShape written
  case nominal =>
    intro mode label paths written
    cases mode <;> exact ofShape written
  case arrow =>
    intro mode dom ret _ _ paths written
    cases mode <;> exact ofShape written
  case union =>
    intro left right _ _ paths written
    exact ofShape written
  case inter =>
    intro a b ah bh paths found
    cases sa : readDemandPaths a <;> cases sb : readDemandPaths b
    all_goals try (simp [readDemandPaths,sa,sb] at found; done)
    rename_i xa xb
    have exactList : xa ++ xb = paths := by simpa [readDemandPaths,sa,sb] using found
    subst paths
    intro c k q
    rw [Order.demand_inter_probes,ah xa sa c k q,bh xb sb c k q]
    constructor
    · rintro (⟨ask,mem,seen⟩ | ⟨ask,mem,seen⟩)
      · exact ⟨ask,List.mem_append_left _ mem,seen⟩
      · exact ⟨ask,List.mem_append_right _ mem,seen⟩
    · rintro ⟨ask,mem,seen⟩
      exact (List.mem_append.mp mem).elim (fun h => .inl ⟨ask,h,seen⟩)
        (fun h => .inr ⟨ask,h,seen⟩)
  case record =>
    intro mode fs forRow paths found
    cases mode with
    | producer => exact ofShape found
    | demand =>
      cases seen : readDemandFields fs with
      | none => simp [readDemandPaths,seen] at found
      | some xs =>
        have eq : recordMark::xs = paths := by simpa [readDemandPaths,seen] using found
        subst paths
        obtain ⟨rows,labels⟩ := forRow xs seen
        exact record_observations rows labels
  case nil =>
    intro mode paths found
    cases mode with
    | producer => contradiction
    | demand =>
      have eq : [] = paths := Option.some.inj found
      subst paths
      exact ⟨nil_field_observations,nil_labelled⟩
  case cons =>
    intro mode label v rest hv hr paths found
    cases mode with
    | producer => contradiction
    | demand =>
      cases front : readDemandPaths v <;> cases tail : readDemandFields rest
      all_goals try (simp [readDemandFields,front,tail] at found; done)
      rename_i xs ys
      have eq : fieldsUnder label xs ys = paths := by
        simpa [readDemandFields,front,tail] using found
      subst paths
      obtain ⟨rows,labels⟩ := hr ys tail
      exact ⟨cons_field_observations label (hv xs front) rows labels,
        fieldsUnder_labelled label xs ys labels⟩

private theorem observations_required (source : MonoTy) (demand : Demand) (asks : List Ask)
    (exact : Observes demand asks) :
    Accepts CastTable.empty source demand ↔
      ∀ a ∈ asks, Accepts CastTable.empty source (shape .demand a.head a.labels) := by
  constructor
  · intro has a found k q seen
    exact has k q (exact CastTable.empty k q |>.mpr
      ⟨a,found,seen⟩)
  · intro all k q seen
    obtain ⟨a,found,pass⟩ := exact CastTable.empty k q |>.mp seen
    exact all a found k q pass

private inductive RigidHead where
  | int | bool | unit | nominal (family : Nat) | record | function
  deriving BEq, ReflBEq, LawfulBEq

private def EndpointShape.kind : EndpointShape → Option RigidHead
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal f => some (.nominal f)
  | .emptyRecord | .recordField .. => some .record
  | .arrow .. => some .function
  | _ => none

private def RigidHead.probe : RigidHead → Probe
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal f => .nominal f
  | .record => .records
  | .function => .call .never .trivial

private theorem sees_head (a : EndpointShape) (k : RigidHead) (classified : a.kind = some k) :
    k.probe.holdsAt CastTable.empty 0 (a.ty .demand) := by
  cases a <;> simp only [EndpointShape.kind,Option.some.injEq] at classified
  all_goals (first | contradiction | subst k)
  all_goals simp [RigidHead.probe,EndpointShape.ty,Probe.holdsAt,Probe.step,CastTable.empty]

/-- Distinct rigid *kinds* need bottom: different arrows do not clash
just because they have different domain types. The call on bottom is
safe at the test depth and distinguishes a function from a record. -/
private theorem rigid_collision (a b : EndpointShape) (ak bk : RigidHead)
    (ar : a.kind = some ak) (br : b.kind = some bk)
    (distinct : ak ≠ bk) (fuel : Nat) (p : MonoTy) (size : GroundCheck.nodeCount p < fuel)
    (ha : Accepts CastTable.empty p (a.ty .demand))
    (hb : Accepts CastTable.empty p (b.ty .demand)) :
    Accepts CastTable.empty p .never := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    have left := ha 0 ak.probe (sees_head a ak ar)
    have right := hb 0 bk.probe (sees_head b bk br)
    cases p with
    | never => exact Order.never_accepts_all_demands _ _
    | union p q =>
      have sz : 1 + GroundCheck.nodeCount p + GroundCheck.nodeCount q < fuel+1 := size
      have ha' := (Order.accepts_union_iff _ _ _ _).mp ha
      have hb' := (Order.accepts_union_iff _ _ _ _).mp hb
      exact (Order.accepts_union_iff _ _ _ _).mpr
        ⟨ih p (by omega) ha'.1 hb'.1,ih q (by omega) ha'.2 hb'.2⟩
    | param name => exact nomatch name
    | _ =>
      cases ak <;> cases bk <;> simp_all
        [RigidHead.probe,Probe.holdsAt,Probe.step,CastTable.empty]

private def probeKind : Probe → Option RigidHead
  | .trivial => none
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal f => some (.nominal f)
  | .records | .field .. => some .record
  | .call .. => some .function

/-- At the empty cast table, a nontrivial observation has one head
kind. Call arguments may be arbitrarily deep: only the head is used. -/
private theorem probe_kind_matches (a : EndpointShape) (head : RigidHead) (read : a.kind = some head)
    (k : Nat) (q : Probe) (nontrivial : q ≠ .trivial)
    (seen : q.holdsAt CastTable.empty k (a.ty .producer)) : probeKind q = some head := by
  cases a <;> simp only [EndpointShape.kind,Option.some.injEq] at read
  all_goals first | contradiction | subst head
  all_goals cases k <;> cases q <;>
    simp_all [probeKind,EndpointShape.ty,Probe.holdsAt,Probe.step,CastTable.empty]

private def distinctKinds (a b : EndpointShape) : Bool :=
  match a.kind,b.kind with
  | some x,some y => x != y
  | _,_ => false

private theorem distinct_kinds {a b : EndpointShape} (distinct : distinctKinds a b = true) :
    ∃ x y, a.kind = some x ∧ b.kind = some y ∧ x ≠ y := by
  cases l : a.kind <;> cases r : b.kind
  all_goals try (simp [distinctKinds,l,r] at distinct; done)
  rename_i x y
  exact ⟨x,y,rfl,rfl,fun h => by simp [distinctKinds,l,r,h] at distinct⟩

/-- A common arrow domain has no extra observations: either one
already implies the other, or the rigid kinds meet only at trivial. -/
private def commonDomain (a b : EndpointShape) : Option EndpointShape :=
  if GroundCheck.accepts (b.ty .producer) (a.ty .demand) then some a
  else if GroundCheck.accepts (a.ty .producer) (b.ty .demand) then some b
  else if distinctKinds a b then some .any
  else none

private def Refines (a b : EndpointShape) : Prop :=
  Accepts CastTable.empty (a.ty .producer) (b.ty .demand)

private theorem refines_refl (a : EndpointShape) : Refines a a :=
  fun k q accepted => (endpoint_probes a .demand .producer CastTable.empty k q).mp accepted

private theorem refines_check {a b : EndpointShape}
    (h : GroundCheck.accepts (a.ty .producer) (b.ty .demand) = true) : Refines a b :=
  (GroundCheck.accepts_iff _ _).mp h

private theorem refines_pass {a b : EndpointShape} (h : Refines a b) {source : MonoTy}
    (passes : Accepts CastTable.empty source (a.ty .demand)) :
    Accepts CastTable.empty source (b.ty .demand) :=
  fun k q need => passes k q ((endpoint_probes a .producer .demand _ k q).mp (h k q need))

private theorem common_domain_refined (a b choice : EndpointShape)
    (pick : commonDomain a b = some choice) : Refines a choice ∧ Refines b choice := by
  unfold commonDomain at pick
  split at pick
  · rename_i one
    cases pick
    exact ⟨refines_refl _,refines_check one⟩
  · split at pick
    · rename_i one
      cases pick
      exact ⟨refines_check one,refines_refl _⟩
    · split at pick
      · cases pick
        exact ⟨FunctionOrder.acceptsAny _ _,FunctionOrder.acceptsAny _ _⟩
      · contradiction

private theorem common_domain_sound (a b choice : EndpointShape)
    (pick : commonDomain a b = some choice) (need : Demand)
    (fitsA : Accepts CastTable.empty (a.ty .producer) need)
    (fitsB : Accepts CastTable.empty (b.ty .producer) need) :
    Accepts CastTable.empty (choice.ty .producer) need := by
  unfold commonDomain at pick
  split at pick
  · cases pick; exact fitsA
  · split at pick
    · cases pick; exact fitsB
    · split at pick
      · rename_i kinds
        cases pick
        obtain ⟨x,y,isX,isY,distinct⟩ := distinct_kinds kinds
        intro k q observed
        have yes : q = .trivial := by
          by_cases keep : q = .trivial
          · exact keep
          · have hx := probe_kind_matches a x isX k q keep (fitsA k q observed)
            have hy := probe_kind_matches b y isY k q keep (fitsB k q observed)
            exact False.elim (distinct (Option.some.inj (hx.symm.trans hy)))
        subst q
        exact CastExtension.triv _ _ _
      · contradiction

private def EndpointShape.recordHead : EndpointShape → Bool
  | .emptyRecord | .recordField .. => true
  | _ => false

private def EndpointShape.lookup (label : Nat) : EndpointShape → Option EndpointShape
  | .recordField key value rest =>
    if key = label then some value else rest.lookup label
  | _ => none

private theorem lookup_row (a : EndpointShape) (label : Nat) :
    CastExtension.fieldAt (a.row .producer) label =
      (a.lookup label).map (fun t => t.ty .producer) := by
  induction a with
  | recordField key value rest _ ih =>
    by_cases h : key = label <;> simp [EndpointShape.row,EndpointShape.lookup,CastExtension.fieldAt,h,ih]
  | _ => rfl

private def addCommon (label : Nat) (value : Option EndpointShape) (rest : EndpointShape) : EndpointShape :=
  match value with
  | none => rest
  | some t => .recordField label t rest

private theorem record_shape_eq (a : EndpointShape) (h : a.recordHead = true) :
    a.ty (α := Empty) .producer = .record (a.row .producer) := by
  cases a <;> first | contradiction | rfl

/-- Inclusion of observations at a single argument-comparison depth.
Keeping the depth fixed matters in the contravariant arrow case. -/
private def CoversAt (k : Nat) {p q : Polarity} (actual : Ty Empty p) (wanted : Ty Empty q) : Prop :=
  ∀ z : Probe, z.holdsAt CastTable.empty k wanted → z.holdsAt CastTable.empty k actual

private theorem covers_at_any (k : Nat) (t : MonoTy) : CoversAt k t (.any : MonoTy) := by
  intro q yes
  cases k <;> cases q <;> first | contradiction | exact CastExtension.triv _ _ _

private theorem covers_at_never (k : Nat) (a : MonoTy) : CoversAt k (.never : MonoTy) a :=
  fun q _ => FunctionOrder.neverProbe _ _ q

private theorem covers_at_union (k : Nat) (left right : MonoTy) {p : Polarity} (t : Ty Empty p) :
    CoversAt k (.union left right) t ↔ CoversAt k left t ∧ CoversAt k right t := by
  constructor
  · intro h
    refine ⟨fun q yes => ?_,fun q yes => ?_⟩
    · by_cases hq : q = .trivial
      · subst q
        exact CastExtension.triv _ _ _
      · cases k <;> cases q <;> first | contradiction | exact (h _ yes).1
    · by_cases hq : q = .trivial
      · subst q
        exact CastExtension.triv _ _ _
      · cases k <;> cases q <;> first | contradiction | exact (h _ yes).2
  · rintro ⟨l,r⟩ q yes
    by_cases hq : q = .trivial
    · subst q
      exact CastExtension.triv _ _ _
    · cases k <;> cases q <;> first | contradiction | exact ⟨l _ yes,r _ yes⟩

private theorem covers_at_arrow_zero (input : Demand) (output : MonoTy) (a b : EndpointShape) :
    CoversAt 0 (.arrow input output : MonoTy) ((EndpointShape.arrow a b).ty .producer) ↔
      CoversAt 0 output (b.ty .producer) := by
  constructor
  · intro h q yes
    exact (h (.call .never q) ⟨True.intro,yes⟩).2
  · intro h q yes
    cases q <;> try contradiction
    case trivial => exact True.intro
    case call argument result => exact ⟨True.intro,h result yes.2⟩

private theorem covers_at_arrow_succ (k : Nat) (input : Demand) (output : MonoTy) (a b : EndpointShape) :
    CoversAt (k+1) (.arrow input output : MonoTy) ((EndpointShape.arrow a b).ty .producer) ↔
      CoversAt k (a.ty .producer) input ∧ CoversAt (k+1) output (b.ty .producer) := by
  constructor
  · intro h
    refine ⟨?_,fun q yes => (h (.call .never q) ⟨fun z _ => FunctionOrder.neverProbe _ _ z,yes⟩).2⟩
    exact (h (.call (a.ty .producer) .trivial)
      ⟨fun z yes => (endpoint_probes a .demand .producer CastTable.empty k z).mp yes,
        (CastExtension.triv CastTable.empty (k+1) (b.ty .producer))⟩).1
  · rintro ⟨i,o⟩ q yes
    cases q <;> try contradiction
    case trivial => exact True.intro
    case call argument result =>
      exact ⟨fun z hz => yes.1 z ((endpoint_probes a .producer .demand CastTable.empty k z).mp (i z hz)),
        o result yes.2⟩

private theorem covers_at_record (k : Nat) (s : RecordTy Empty .producer)
    {p : Polarity} (t : RecordTy Empty p) :
    CoversAt k (.record s) (.record t) ↔
      ∀ f ask, CastExtension.fieldAt t f = some ask →
        ∃ got, CastExtension.fieldAt s f = some got ∧ CoversAt k got ask := by
  constructor
  · intro h f ask seen
    have pres := h (.field f .trivial) ((CastExtension.holds_field _ _ _ _ _).mpr
      ⟨ask,seen,CastExtension.triv _ _ _⟩)
    obtain ⟨got,has,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp pres
    refine ⟨got,has,fun z yes => ?_⟩
    have check := h (.field f z) ((CastExtension.holds_field _ _ _ _ _).mpr ⟨ask,seen,yes⟩)
    obtain ⟨also,read,holds⟩ := (CastExtension.holds_field _ _ _ _ _).mp check
    rw [has] at read
    cases read
    exact holds
  · intro all z yes
    cases z with
    | field f test =>
      obtain ⟨ask,read,obs⟩ := (CastExtension.holds_field _ _ _ _ _).mp yes
      obtain ⟨got,has,satisfied⟩ := all f ask read
      exact (CastExtension.holds_field _ _ _ _ _).mpr ⟨got,has,satisfied test obs⟩
    | _ => cases k <;> exact yes

private theorem sees_head_at (a : EndpointShape) (kind : RigidHead) (known : a.kind = some kind) (k : Nat) :
    kind.probe.holdsAt CastTable.empty k (a.ty .producer) := by
  cases a <;> simp only [EndpointShape.kind,Option.some.injEq] at known
  all_goals first | contradiction | subst kind
  all_goals cases k <;> simp [RigidHead.probe,EndpointShape.ty,Probe.holdsAt,Probe.step,CastTable.empty]
  exact fun q _ => FunctionOrder.neverProbe _ _ q

private theorem rigid_at_collision (a b : EndpointShape) (left right : RigidHead)
    (ha : a.kind = some left) (hb : b.kind = some right) (diff : left ≠ right)
    (k fuel : Nat) (s : MonoTy) (small : GroundCheck.nodeCount s < fuel)
    (h₁ : CoversAt k s (a.ty .producer)) (h₂ : CoversAt k s (b.ty .producer)) :
    CoversAt k s (.never : MonoTy) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel step =>
    have hasL := h₁ left.probe (sees_head_at a left ha k)
    have hasR := h₂ right.probe (sees_head_at b right hb k)
    cases s with
    | never => exact covers_at_never _ _
    | union x y =>
      have bound : 1 + GroundCheck.nodeCount x + GroundCheck.nodeCount y < fuel+1 := small
      obtain ⟨hlx,hly⟩ := (covers_at_union k x y _).mp h₁
      obtain ⟨hrx,hry⟩ := (covers_at_union k x y _).mp h₂
      exact (covers_at_union k x y _).mpr ⟨step x (by omega) hlx hrx,step y (by omega) hly hry⟩
    | param id => exact nomatch id
    | _ =>
      cases k <;> cases left <;> cases right <;>
        simp_all [RigidHead.probe,Probe.holdsAt,Probe.step,CastTable.empty]


/-- Drop every shadowed occurrence of this field before using the
right row as a remainder. A shared payload is not retained a second time. -/
private def EndpointShape.eraseField (label : Nat) : EndpointShape → EndpointShape
  | .recordField key value rest =>
    if key = label then rest.eraseField label
    else .recordField key value (rest.eraseField label)
  | other => other

private theorem lookup_erased (a : EndpointShape) (key field : Nat) :
    (a.eraseField key).lookup field = (if key = field then none else a.lookup field) := by
  induction a with
  | recordField label value rest _ ih =>
    by_cases first : label = key
    · by_cases same : key = field
      · simpa [EndpointShape.eraseField,first,same] using ih
      · simp [EndpointShape.eraseField,EndpointShape.lookup,first,same,ih]
    · by_cases same : key = field
      · subst field
        simpa [EndpointShape.eraseField,EndpointShape.lookup,first] using ih
      · simp [EndpointShape.eraseField,EndpointShape.lookup,first,same,ih]
  | _ => by_cases h : key = field <;> simp [EndpointShape.eraseField,EndpointShape.lookup,h]

/- Simultaneous common-observation and joint-requirement constructions.
Arrows exchange the roles of the constructions on their argument. -/
mutual
  private def EndpointShape.intersect (a b : EndpointShape) : EndpointShape :=
    if a == .never then b else if b == .never then a
    else match a with
    | .recordField label value rest =>
      if b.recordHead then
        addCommon label ((b.lookup label).map (fun other => value.intersect other))
          (rest.intersectRow (b.eraseField label))
      else .any
    | .emptyRecord => if b.recordHead then .emptyRecord else .any
    | .arrow d r =>
      match b with
      | .arrow e s => .arrow (d.conjoin e) (r.intersect s)
      | _ => .any
    | _ => if a == b then a else .any
  termination_by structural a

  private def EndpointShape.conjoin (a b : EndpointShape) : EndpointShape :=
    if a == .any then b else if b == .any then a
    else if a == .never || b == .never then .never
    else match a with
    | .recordField label value rest =>
      if b.recordHead then
        .recordField label (((b.lookup label).map (fun other => value.conjoin other)).getD value)
          (rest.conjoinRow (b.eraseField label))
      else .never
    | .emptyRecord => if b.recordHead then b else .never
    | .arrow d r =>
      match b with
      | .arrow e s => .arrow (d.intersect e) (r.conjoin s)
      | _ => .never
    | _ => if a == b then a else .never
  termination_by structural a

  private def EndpointShape.intersectRow (a b : EndpointShape) : EndpointShape :=
    match a with
    | .recordField label value rest =>
      addCommon label ((b.lookup label).map (fun other => value.intersect other))
        (rest.intersectRow (b.eraseField label))
    | _ => .emptyRecord
  termination_by structural a

  private def EndpointShape.conjoinRow (a b : EndpointShape) : EndpointShape :=
    match a with
    | .recordField label value rest =>
      .recordField label (((b.lookup label).map (fun other => value.conjoin other)).getD value)
        (rest.conjoinRow (b.eraseField label))
    | _ => b
  termination_by structural a
end

private theorem intersect_row_lookup (a b : EndpointShape) (label : Nat) :
    (a.intersectRow b).lookup label =
      (a.lookup label).bind (fun x => (b.lookup label).map (fun y => x.intersect y)) := by
  induction a generalizing b with
  | recordField key value rest _ step =>
    by_cases same : key = label
    · subst key
      cases read : b.lookup label with
      | none => simp [EndpointShape.intersectRow,EndpointShape.lookup,addCommon,read,step,lookup_erased]
      | some other => simp [EndpointShape.intersectRow,EndpointShape.lookup,addCommon,read]
    · cases read : b.lookup key <;>
        simp [EndpointShape.intersectRow,EndpointShape.lookup,addCommon,same,read,step,lookup_erased]
  | _ => rfl

private def conjoinField (x y : Option EndpointShape) : Option EndpointShape :=
  match x,y with
  | some a,some b => some (a.conjoin b)
  | some a,none => some a
  | none,_ => y

private theorem conjoin_row_lookup (a b : EndpointShape) (label : Nat) :
    (a.conjoinRow b).lookup label = conjoinField (a.lookup label) (b.lookup label) := by
  induction a generalizing b with
  | recordField key value rest _ step =>
    by_cases same : key = label
    · subst key
      cases read : b.lookup label <;> simp [EndpointShape.conjoinRow,EndpointShape.lookup,conjoinField,read]
    · simp [EndpointShape.conjoinRow,EndpointShape.lookup,same,step,lookup_erased]
  | _ => rfl

private theorem intersect_rows (a b : EndpointShape) (ha : a.recordHead = true) (hb : b.recordHead = true) :
    a.intersect b = a.intersectRow b := by
  have notNever : b ≠ .never := by rintro rfl; contradiction
  cases a <;>
    simp_all [EndpointShape.recordHead,EndpointShape.intersect,EndpointShape.intersectRow,beq_iff_eq]

private theorem conjoin_rows (a b : EndpointShape) (ha : a.recordHead = true) (hb : b.recordHead = true) :
    a.conjoin b = a.conjoinRow b := by
  have notNever : b ≠ .never := by rintro rfl; contradiction
  have notAny : b ≠ .any := by rintro rfl; contradiction
  cases a <;>
    simp_all [EndpointShape.recordHead,EndpointShape.conjoin,EndpointShape.conjoinRow,beq_iff_eq]

private theorem intersect_row_record (a b : EndpointShape) : (a.intersectRow b).recordHead = true := by
  induction a generalizing b with
  | recordField key value rest _ ih =>
    cases h : b.lookup key
    · simpa only [EndpointShape.intersectRow,h,Option.map_none,addCommon] using ih (b.eraseField key)
    · simp [EndpointShape.intersectRow,addCommon,h,EndpointShape.recordHead]
  | _ => rfl

private theorem conjoin_row_record (a b : EndpointShape) (hb : b.recordHead = true) :
    (a.conjoinRow b).recordHead = true := by
  cases a <;> first | exact hb | rfl

private theorem lookup_size (a : EndpointShape) (label : Nat) (found : EndpointShape)
    (h : a.lookup label = some found) : sizeOf found < sizeOf a := by
  induction a with
  | recordField l value rest _ ih =>
    by_cases same : l = label
    · have eq : value = found := by simpa [EndpointShape.lookup,same] using h
      subst found
      simp only [EndpointShape.recordField.sizeOf_spec]
      omega
    · have smaller := ih (by simpa [EndpointShape.lookup,same] using h)
      simp only [EndpointShape.recordField.sizeOf_spec]
      omega
  | _ => contradiction

private theorem structural_kinds_differ (a b : EndpointShape)
    (an : a ≠ .never) (bn : b ≠ .never) (atop : a ≠ .any) (btop : b ≠ .any)
    (distinct : a ≠ b) (apart : ¬ (a.recordHead = true ∧ b.recordHead = true))
    (noArrows : ¬ (a.kind = some .function ∧ b.kind = some .function)) :
    distinctKinds a b = true := by
  cases a <;> cases b <;>
    simp_all [EndpointShape.recordHead,EndpointShape.kind,distinctKinds]


private def CommonObservations (a b : EndpointShape) : Prop :=
  ∀ k (q : Probe),
    q.holdsAt CastTable.empty k ((a.intersect b).ty .producer) ↔
      q.holdsAt CastTable.empty k (a.ty .producer) ∧ q.holdsAt CastTable.empty k (b.ty .producer)

private def JointRequirement (a b : EndpointShape) : Prop :=
  ∀ k (s : MonoTy), CoversAt k s ((a.conjoin b).ty .producer) ↔
    CoversAt k s (a.ty .producer) ∧ CoversAt k s (b.ty .producer)

private theorem intersect_record_probes (a b : EndpointShape) (ha : a.recordHead = true)
    (hb : b.recordHead = true)
    (parts : ∀ f x y, a.lookup f = some x → b.lookup f = some y → CommonObservations x y) :
    CommonObservations a b := by
  intro k q
  rw [intersect_rows a b ha hb,record_shape_eq _ (intersect_row_record a b),
    record_shape_eq _ ha,record_shape_eq _ hb]
  cases q <;> try solve | (cases k <;> simp [Probe.holdsAt,Probe.step])
  case field f q =>
    simp only [CastExtension.holds_field,lookup_row,intersect_row_lookup]
    cases hx : a.lookup f <;> cases hy : b.lookup f <;> simp
    exact parts f _ _ hx hy k q

private def FieldCovers (k : Nat) (s : RecordTy Empty .producer) (f : Nat) :
    Option EndpointShape → Prop
  | none => True
  | some ask => ∃ got, CastExtension.fieldAt s f = some got ∧ CoversAt k got (ask.ty .producer)

private theorem covers_shape_row (k : Nat) (s : RecordTy Empty .producer) (target : EndpointShape) :
    CoversAt k (.record s) (.record (target.row .producer)) ↔
      ∀ f, FieldCovers k s f (target.lookup f) := by
  rw [covers_at_record]
  constructor
  · intro cover f
    cases h : target.lookup f with
    | none => exact True.intro
    | some ask =>
      apply cover f (ask.ty .producer)
      simp [lookup_row,h]
  · intro all f ask seen
    rw [lookup_row] at seen
    cases h : target.lookup f with
    | none => simp [h] at seen
    | some field =>
      have same : field.ty .producer = ask := by simpa [h] using seen
      subst ask
      simpa only [h,FieldCovers] using all f

private theorem field_conjunction (k : Nat) (s : RecordTy Empty .producer) (f : Nat)
    (l r : Option EndpointShape) (paired : ∀ x y, l = some x → r = some y → JointRequirement x y) :
    FieldCovers k s f (conjoinField l r) ↔ FieldCovers k s f l ∧ FieldCovers k s f r := by
  cases l with
  | none => cases r <;> simp [conjoinField,FieldCovers]
  | some a =>
    cases r with
    | none => simp [conjoinField,FieldCovers]
    | some b =>
      have localJoin := paired a b rfl rfl
      simp only [FieldCovers,conjoinField]
      constructor
      · rintro ⟨got,read,both⟩
        obtain ⟨one,two⟩ := (localJoin k got).mp both
        exact ⟨⟨got,read,one⟩,⟨got,read,two⟩⟩
      · rintro ⟨⟨got,read,one⟩,⟨also,seen,two⟩⟩
        rw [read] at seen
        cases seen
        exact ⟨got,read,(localJoin k got).mpr ⟨one,two⟩⟩

private theorem conjoin_record_probes (a b : EndpointShape) (ha : a.recordHead = true)
    (hb : b.recordHead = true)
    (parts : ∀ f x y, a.lookup f = some x → b.lookup f = some y → JointRequirement x y) :
    JointRequirement a b := by
  intro k s
  rw [conjoin_rows a b ha hb,record_shape_eq _ (conjoin_row_record _ _ hb),
    record_shape_eq _ ha,record_shape_eq _ hb]
  have loop : ∀ fuel (source : MonoTy), GroundCheck.nodeCount source < fuel →
      (CoversAt k source (.record ((a.conjoinRow b).row .producer)) ↔
        CoversAt k source (.record (a.row .producer)) ∧ CoversAt k source (.record (b.row .producer))) := by
    intro fuel
    induction fuel with
    | zero => intro _ small; omega
    | succ fuel step =>
      intro source small
      cases source with
      | never =>
        exact ⟨fun _ => ⟨covers_at_never _ _,covers_at_never _ _⟩,fun _ => covers_at_never _ _⟩
      | union left right =>
        have bound : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 := small
        rw [covers_at_union,covers_at_union,covers_at_union,step left (by omega),step right (by omega)]
        exact ⟨fun ⟨⟨al,bl⟩,⟨ar,br⟩⟩ => ⟨⟨al,ar⟩,⟨bl,br⟩⟩,
          fun ⟨⟨al,ar⟩,⟨bl,br⟩⟩ => ⟨⟨al,bl⟩,⟨ar,br⟩⟩⟩
      | record row =>
        rw [covers_shape_row,covers_shape_row,covers_shape_row]
        constructor
        · intro all
          exact ⟨fun f => ((field_conjunction k row f _ _ (parts f)).mp
            (conjoin_row_lookup a b f ▸ all f)).1,fun f =>
            ((field_conjunction k row f _ _ (parts f)).mp (conjoin_row_lookup a b f ▸ all f)).2⟩
        · rintro ⟨xs,ys⟩ f
          rw [conjoin_row_lookup]
          exact (field_conjunction k row f _ _ (parts f)).mpr ⟨xs f,ys f⟩
      | param id => exact nomatch id
      | _ =>
        constructor
        · intro h
          have impossible := h .records (by cases k <;> exact True.intro)
          cases k <;> contradiction
        · rintro ⟨h,_⟩
          have impossible := h .records (by cases k <;> exact True.intro)
          cases k <;> contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private theorem covers_mirror (k : Nat) (out : MonoTy) (d : EndpointShape) :
    CoversAt k out (d.ty .demand) ↔ CoversAt k out (d.ty .producer) := by
  constructor
  · intro h q yes
    exact h q ((endpoint_probes d .producer .demand CastTable.empty k q).mp yes)
  · intro h q yes
    exact h q ((endpoint_probes d .demand .producer CastTable.empty k q).mp yes)

private theorem intersect_arrow_probes (a r b s : EndpointShape)
    (dom : JointRequirement a b) (res : CommonObservations r s) :
    CommonObservations (.arrow a r) (.arrow b s) := by
  intro k q
  have built : (EndpointShape.arrow a r).intersect (.arrow b s) = .arrow (a.conjoin b) (r.intersect s) := rfl
  rw [built]
  cases q <;> try solve | (cases k <;> simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case call arg test =>
    cases k with
    | zero =>
      change (True ∧ test.holdsAt CastTable.empty 0 ((r.intersect s).ty .producer)) ↔
        (True ∧ test.holdsAt CastTable.empty 0 (r.ty .producer)) ∧
          (True ∧ test.holdsAt CastTable.empty 0 (s.ty .producer))
      simpa only [true_and] using res 0 test
    | succ k =>
      change (CoversAt k arg ((a.conjoin b).ty .demand) ∧
        test.holdsAt CastTable.empty (k+1) ((r.intersect s).ty .producer)) ↔
        (CoversAt k arg (a.ty .demand) ∧ test.holdsAt CastTable.empty (k+1) (r.ty .producer)) ∧
          (CoversAt k arg (b.ty .demand) ∧ test.holdsAt CastTable.empty (k+1) (s.ty .producer))
      rw [covers_mirror,covers_mirror,covers_mirror,dom,res]
      exact ⟨fun ⟨⟨ad,bd⟩,⟨ac,bc⟩⟩ => ⟨⟨ad,ac⟩,⟨bd,bc⟩⟩,
        fun ⟨⟨ad,ac⟩,⟨bd,bc⟩⟩ => ⟨⟨ad,bd⟩,⟨ac,bc⟩⟩⟩

private theorem common_domain_cover (a b : EndpointShape) (dom : CommonObservations a b)
    (k : Nat) (target : Demand) :
    CoversAt k ((a.intersect b).ty .producer) target ↔
      CoversAt k (a.ty .producer) target ∧ CoversAt k (b.ty .producer) target := by
  constructor
  · intro h
    exact ⟨fun q yes => ((dom k q).mp (h q yes)).1,fun q yes => ((dom k q).mp (h q yes)).2⟩
  · rintro ⟨l,r⟩ q yes
    exact (dom k q).mpr ⟨l q yes,r q yes⟩

private theorem conjoin_arrow_probes (a r b s : EndpointShape)
    (dom : CommonObservations a b) (res : JointRequirement r s) :
    JointRequirement (.arrow a r) (.arrow b s) := by
  intro k source
  have built : (EndpointShape.arrow a r).conjoin (.arrow b s) = .arrow (a.intersect b) (r.conjoin s) := rfl
  rw [built]
  have loop : ∀ fuel (p : MonoTy), GroundCheck.nodeCount p < fuel →
      (CoversAt k p ((EndpointShape.arrow (a.intersect b) (r.conjoin s)).ty .producer) ↔
        CoversAt k p ((EndpointShape.arrow a r).ty .producer) ∧
          CoversAt k p ((EndpointShape.arrow b s).ty .producer)) := by
    intro fuel
    induction fuel with
    | zero => intro _ small; omega
    | succ fuel step =>
      intro p small
      cases p with
      | never =>
        exact ⟨fun _ => ⟨covers_at_never _ _,covers_at_never _ _⟩,fun _ => covers_at_never _ _⟩
      | union left right =>
        have bound : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 := small
        rw [covers_at_union,covers_at_union,covers_at_union,step left (by omega),step right (by omega)]
        exact ⟨fun ⟨⟨al,bl⟩,⟨ar,br⟩⟩ => ⟨⟨al,ar⟩,⟨bl,br⟩⟩,
          fun ⟨⟨al,ar⟩,⟨bl,br⟩⟩ => ⟨⟨al,bl⟩,⟨ar,br⟩⟩⟩
      | arrow input output =>
        cases k with
        | zero =>
          rw [covers_at_arrow_zero input output (a.intersect b) (r.conjoin s),
            covers_at_arrow_zero input output a r,covers_at_arrow_zero input output b s]
          exact res 0 output
        | succ depth =>
          rw [covers_at_arrow_succ depth input output (a.intersect b) (r.conjoin s),
            covers_at_arrow_succ depth input output a r,covers_at_arrow_succ depth input output b s,
            common_domain_cover a b dom depth input,res (depth+1) output]
          exact ⟨fun ⟨⟨ad,bd⟩,⟨ac,bc⟩⟩ => ⟨⟨ad,ac⟩,⟨bd,bc⟩⟩,
            fun ⟨⟨ad,ac⟩,⟨bd,bc⟩⟩ => ⟨⟨ad,bd⟩,⟨ac,bc⟩⟩⟩
      | param id => exact nomatch id
      | _ =>
        constructor
        · intro h
          have impossible := h (.call .never .trivial)
            (sees_head_at (.arrow (a.intersect b) (r.conjoin s)) .function rfl k)
          cases k <;> contradiction
        · rintro ⟨h,_⟩
          have impossible := h (.call .never .trivial)
            (sees_head_at (.arrow a r) .function rfl k)
          cases k <;> contradiction
  exact loop (GroundCheck.nodeCount source+1) source (by omega)


private theorem common_only_trivial (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (.any : MonoTy)) : q = .trivial := by
  cases k <;> cases q <;> first | rfl | contradiction

private theorem outside_shapes (a b : EndpointShape)
    (an : a ≠ .never) (bn : b ≠ .never) (atop : a ≠ .any) (btop : b ≠ .any)
    (diff : a ≠ b) (notRecords : ¬ (a.recordHead = true ∧ b.recordHead = true))
    (notArrows : ¬ (a.kind = some .function ∧ b.kind = some .function)) :
    a.intersect b = .any ∧ a.conjoin b = .never := by
  cases a <;> cases b <;>
    simp_all [EndpointShape.intersect,EndpointShape.conjoin,EndpointShape.recordHead,
      EndpointShape.kind,beq_iff_eq]

private theorem common_atomic_shape (a b : EndpointShape)
    (notRecords : ¬ (a.recordHead = true ∧ b.recordHead = true))
    (notArrows : ¬ (a.kind = some .function ∧ b.kind = some .function)) :
    CommonObservations a b ∧ JointRequirement a b := by
  by_cases an : a = .never
  · subst a
    have join : EndpointShape.never.conjoin b = .never := by cases b <;> rfl
    refine ⟨fun k q => ?_,fun k s => ?_⟩
    · change (q.holdsAt CastTable.empty k (b.ty .producer) ↔
        q.holdsAt CastTable.empty k (.never : MonoTy) ∧ q.holdsAt CastTable.empty k (b.ty .producer))
      exact ⟨fun obs => ⟨FunctionOrder.neverProbe _ _ _,obs⟩,And.right⟩
    · rw [join]
      exact ⟨fun h => ⟨h,fun q _ => h q (FunctionOrder.neverProbe _ _ q)⟩,And.left⟩
  by_cases bn : b = .never
  · subst b
    have common : a.intersect .never = a := by cases a <;> rfl
    have join : a.conjoin .never = .never := by cases a <;> rfl
    refine ⟨fun k q => ?_,fun k s => ?_⟩
    · rw [common]
      exact ⟨fun obs => ⟨obs,FunctionOrder.neverProbe _ _ _⟩,And.left⟩
    · rw [join]
      exact ⟨fun h => ⟨fun q _ => h q (FunctionOrder.neverProbe _ _ q),h⟩,And.right⟩
  by_cases atop : a = .any
  · subst a
    have common : EndpointShape.any.intersect b = .any := by cases b <;> rfl
    refine ⟨fun k q => ?_,fun k s => ?_⟩
    · rw [common]
      exact ⟨fun obs => by
        obtain rfl := common_only_trivial k q obs
        exact ⟨obs,CastExtension.triv _ _ _⟩,And.left⟩
    · exact ⟨fun h => ⟨covers_at_any _ _,h⟩,And.right⟩
  by_cases btop : b = .any
  · subst b
    have common : a.intersect .any = .any := by cases a <;> rfl
    have join : a.conjoin .any = a := by cases a <;> rfl
    refine ⟨fun k q => ?_,fun k s => ?_⟩
    · rw [common]
      exact ⟨fun obs => by
        obtain rfl := common_only_trivial k q obs
        exact ⟨CastExtension.triv _ _ _,obs⟩,And.right⟩
    · rw [join]
      exact ⟨fun h => ⟨h,covers_at_any _ _⟩,And.left⟩
  by_cases eq : a = b
  · subst b
    have common : a.intersect a = a := by
      cases a <;> simp_all [EndpointShape.intersect,EndpointShape.recordHead,EndpointShape.kind]
    have join : a.conjoin a = a := by
      cases a <;> simp_all [EndpointShape.conjoin,EndpointShape.recordHead,EndpointShape.kind]
    exact ⟨fun k q => by simp only [common,and_self],fun k s => by simp only [join,and_self]⟩
  obtain ⟨common,join⟩ := outside_shapes a b an bn atop btop eq notRecords notArrows
  obtain ⟨l,r,hl,hr,ne⟩ := distinct_kinds (structural_kinds_differ a b an bn atop btop eq notRecords notArrows)
  constructor
  · intro k q
    rw [common]
    constructor
    · intro seen
      obtain rfl := common_only_trivial k q seen
      exact ⟨CastExtension.triv _ _ _,CastExtension.triv _ _ _⟩
    · rintro ⟨one,two⟩
      by_cases trivial : q = .trivial
      · subst q
        exact CastExtension.triv _ _ _
      · exact False.elim (ne (Option.some.inj
          ((probe_kind_matches a l hl k q trivial one).symm.trans
            (probe_kind_matches b r hr k q trivial two))))
  · intro k s
    rw [join]
    constructor
    · intro h
      exact ⟨fun q _ => h q (FunctionOrder.neverProbe _ _ q),fun q _ => h q (FunctionOrder.neverProbe _ _ q)⟩
    · rintro ⟨one,two⟩
      exact rigid_at_collision a b l r hl hr ne k (GroundCheck.nodeCount s+1) s (by omega) one two

private theorem of_function_head (s : EndpointShape) (h : s.kind = some .function) :
    ∃ d r, s = .arrow d r := by
  cases s <;> simp [EndpointShape.kind] at h
  exact ⟨_,_,rfl⟩

/-- Both properties must be proved together: the negative position of
an arrow uses the other construction at the preceding depth. -/
private theorem all_closed_shapes (a b : EndpointShape) :
    CommonObservations a b ∧ JointRequirement a b := by
  have prove : ∀ n (l : EndpointShape), sizeOf l = n → ∀ r : EndpointShape,
      CommonObservations l r ∧ JointRequirement l r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l size r
      by_cases recs : l.recordHead = true ∧ r.recordHead = true
      · have smaller (f : Nat) (x y : EndpointShape) (hx : l.lookup f = some x) :
          CommonObservations x y ∧ JointRequirement x y := by
          have proper := lookup_size l f x hx
          exact ih (sizeOf x) (by omega) x rfl y
        exact ⟨intersect_record_probes l r recs.1 recs.2 (fun f x y hx _ => (smaller f x y hx).1),
          conjoin_record_probes l r recs.1 recs.2 (fun f x y hx _ => (smaller f x y hx).2)⟩
      by_cases arrows : l.kind = some .function ∧ r.kind = some .function
      · obtain ⟨a,c,rfl⟩ := of_function_head l arrows.1
        obtain ⟨b,d,rfl⟩ := of_function_head r arrows.2
        simp only [EndpointShape.arrow.sizeOf_spec] at size
        have input := ih (sizeOf a) (by omega) a rfl b
        have result := ih (sizeOf c) (by omega) c rfl d
        exact ⟨intersect_arrow_probes a c b d input.2 result.1,
          conjoin_arrow_probes a c b d input.1 result.2⟩
      exact common_atomic_shape l r recs arrows
  exact prove (sizeOf a) a rfl b

#print axioms all_closed_shapes

/- Finite normalization for the closed types used as call arguments.
At positive polarity we preserve observations; at negative polarity
we preserve exactly the producers that satisfy the requirement. -/
mutual
  private def normalizeDomain : {p : Polarity} → Ty Empty p → EndpointShape
    | _,.param name => nomatch name
    | _,.never => .never
    | _,.any => .any
    | _,.int => .int
    | _,.bool => .bool
    | _,.unit => .unit
    | _,.nominal family => .nominal family
    | _,.record row => normalizeDomainRow row
    | _,.arrow input result => .arrow (normalizeDomain input) (normalizeDomain result)
    | _,.union left right => (normalizeDomain left).intersect (normalizeDomain right)
    | _,.inter left right => (normalizeDomain left).conjoin (normalizeDomain right)
  termination_by structural _ domain => domain

  private def normalizeDomainRow : {p : Polarity} → RecordTy Empty p → EndpointShape
    | _,.nil => .emptyRecord
    | _,.cons name value tail => .recordField name (normalizeDomain value) (normalizeDomainRow tail)
  termination_by structural _ row => row
end

private def NormalizesDomain {p : Polarity} (original : Ty Empty p) (shape : EndpointShape) : Prop :=
  match p,original with
  | .producer,old => ∀ k (q : Probe), q.holdsAt CastTable.empty k old ↔
      q.holdsAt CastTable.empty k (shape.ty .producer)
  | .demand,old => ∀ k (s : MonoTy), CoversAt k s old ↔ CoversAt k s (shape.ty .producer)

private def NormalizesDomainRow {p : Polarity} (old : RecordTy Empty p) (shape : EndpointShape) : Prop :=
  ∀ f, match CastExtension.fieldAt old f,shape.lookup f with
    | none,none => True
    | some field,some out => NormalizesDomain field out
    | _,_ => False

private theorem domain_row_is_record {p : Polarity} (row : RecordTy Empty p) :
    (normalizeDomainRow row).recordHead = true := by
  cases row <;> rfl

private theorem union_observations (a b : MonoTy) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k (.union a b) ↔
      q.holdsAt CastTable.empty k a ∧ q.holdsAt CastTable.empty k b := by
  cases k <;> cases q <;> first
    | rfl
    | exact ⟨fun _ => ⟨CastExtension.triv _ _ _,CastExtension.triv _ _ _⟩,fun _ => CastExtension.triv _ _ _⟩

private theorem intersection_requirements (a b : Demand) (k : Nat) (s : MonoTy) :
    CoversAt k s (.inter a b) ↔ CoversAt k s a ∧ CoversAt k s b := by
  constructor
  · intro h
    refine ⟨fun q yes => h q ?_,fun q yes => h q ?_⟩
    · cases k <;> cases q <;> first | exact True.intro | exact Or.inl yes
    · cases k <;> cases q <;> first | exact True.intro | exact Or.inr yes
  · rintro ⟨l,r⟩ q yes
    by_cases hq : q = .trivial
    · subst q
      exact CastExtension.triv _ _ _
    · cases k <;> cases q <;> first | contradiction | exact yes.elim (l _) (r _)

private theorem normalize_prod_record (row : RecordTy Empty .producer) (shape : EndpointShape)
    (shaped : shape.recordHead = true) (fields : NormalizesDomainRow row shape) :
    NormalizesDomain (.record row) shape := by
  intro k q
  rw [record_shape_eq _ shaped]
  cases q <;> try solve | (cases k <;> rfl)
  case field f q =>
    simp only [CastExtension.holds_field,lookup_row]
    have h := fields f
    cases old : CastExtension.fieldAt row f <;> cases written : shape.lookup f <;>
      simp only [old,written] at h ⊢ <;> try contradiction
    · simp
    · simpa using h k q

private theorem normalize_demand_record (row : RecordTy Empty .demand) (shape : EndpointShape)
    (shaped : shape.recordHead = true) (fields : NormalizesDomainRow row shape) :
    NormalizesDomain (.record row) shape := by
  intro k s
  rw [record_shape_eq _ shaped]
  have loop : ∀ fuel (source : MonoTy), GroundCheck.nodeCount source < fuel →
      (CoversAt k source (.record row) ↔ CoversAt k source (.record (shape.row .producer))) := by
    intro fuel
    induction fuel with
    | zero => intro _ bad; omega
    | succ fuel ih =>
      intro source small
      cases source with
      | never => exact ⟨fun _ => covers_at_never _ _,fun _ q _ => FunctionOrder.neverProbe _ _ q⟩
      | union left right =>
        have bound : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 := small
        rw [covers_at_union,covers_at_union,ih left (by omega),ih right (by omega)]
      | record actual =>
        rw [covers_at_record,covers_shape_row]
        constructor
        · intro all f
          have hh := fields f
          cases a : CastExtension.fieldAt row f <;> cases b : shape.lookup f <;>
            simp only [a,b] at hh ⊢ <;> try contradiction
          · exact True.intro
          · rename_i need formed
            obtain ⟨got,has,covers⟩ := all f need a
            exact ⟨got,has,(hh k got).mp covers⟩
        · intro all f need written
          have hh := fields f
          rw [written] at hh
          cases b : shape.lookup f with
          | none => rw [b] at hh; contradiction
          | some formed =>
            rw [b] at hh
            have current := all f
            rw [b] at current
            obtain ⟨got,has,covers⟩ := current
            exact ⟨got,has,(hh k got).mpr covers⟩
      | param name => exact nomatch name
      | _ =>
        constructor <;> intro h <;>
          have impossible := h .records (by cases k <;> exact True.intro) <;>
          cases k <;> contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private theorem demand_arrow_at_zero (si : Demand) (so arg : MonoTy) (out : Demand) :
    CoversAt 0 (.arrow si so : MonoTy) (.arrow arg out : Demand) ↔ CoversAt 0 so out := by
  constructor
  · intro h q yes
    exact (h (.call .never q) ⟨True.intro,yes⟩).2
  · intro h q yes
    cases q <;> try contradiction
    case trivial => exact True.intro
    case call arg payload => exact ⟨True.intro,h payload yes.2⟩

private theorem demand_arrow_at_succ (k : Nat) (si : Demand) (so arg : MonoTy) (out : Demand) :
    CoversAt (k+1) (.arrow si so : MonoTy) (.arrow arg out : Demand) ↔
      CoversAt k arg si ∧ CoversAt (k+1) so out := by
  constructor
  · intro h
    refine ⟨?_,fun q yes => (h (.call .never q) ⟨fun z _ => FunctionOrder.neverProbe _ _ z,yes⟩).2⟩
    exact (h (.call arg .trivial) ⟨fun _ yes => yes,CastExtension.triv CastTable.empty (k+1) out⟩).1
  · rintro ⟨i,o⟩ q yes
    cases q <;> try contradiction
    case trivial => exact True.intro
    case call seen payload => exact ⟨fun z hz => yes.1 z (i z hz),o payload yes.2⟩

private theorem normalize_prod_arrow (d : Demand) (r : MonoTy) (a b : EndpointShape)
    (input : NormalizesDomain d a) (output : NormalizesDomain r b) :
    NormalizesDomain (.arrow d r : MonoTy) (.arrow a b) := by
  intro k q
  cases q <;> try solve | (cases k <;> rfl)
  case call arg obs =>
    cases k with
    | zero =>
      change (True ∧ obs.holdsAt CastTable.empty 0 r) ↔
        (True ∧ obs.holdsAt CastTable.empty 0 (b.ty .producer))
      simpa only [true_and] using output 0 obs
    | succ k =>
      change (CoversAt k arg d ∧ obs.holdsAt CastTable.empty (k+1) r) ↔
        (CoversAt k arg (a.ty .demand) ∧ obs.holdsAt CastTable.empty (k+1) (b.ty .producer))
      exact and_congr ((input k arg).trans (covers_mirror k arg a).symm) (output (k+1) obs)

private theorem normalize_demand_arrow (d : MonoTy) (r : Demand) (a b : EndpointShape)
    (input : NormalizesDomain d a) (output : NormalizesDomain r b) :
    NormalizesDomain (.arrow d r : Demand) (.arrow a b) := by
  intro k s
  have loop : ∀ fuel (source : MonoTy), GroundCheck.nodeCount source < fuel →
      (CoversAt k source (.arrow d r : Demand) ↔
        CoversAt k source ((EndpointShape.arrow a b).ty .producer)) := by
    intro fuel
    induction fuel with
    | zero => intro _ bad; omega
    | succ fuel ih =>
      intro source small
      cases source with
      | never => exact ⟨fun _ => covers_at_never _ _,fun _ q _ => FunctionOrder.neverProbe _ _ q⟩
      | union left right =>
        have bound : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 := small
        rw [covers_at_union,covers_at_union,ih left (by omega),ih right (by omega)]
      | arrow inside result =>
        cases k with
        | zero =>
          rw [demand_arrow_at_zero inside result d r,covers_at_arrow_zero inside result a b]
          exact output 0 result
        | succ depth =>
          rw [demand_arrow_at_succ depth inside result d r,covers_at_arrow_succ depth inside result a b]
          exact and_congr (by
            exact ⟨fun h q obs => (input depth q).mp (h q obs),
              fun h q obs => (input depth q).mpr (h q obs)⟩) (output (depth+1) result)
      | param name => exact nomatch name
      | _ =>
        constructor
        · intro h
          have bad := h (.call .never .trivial) (by
            cases k
            · exact ⟨True.intro,CastExtension.triv CastTable.empty 0 r⟩
            · rename_i depth
              exact ⟨fun z _ => FunctionOrder.neverProbe _ _ z,CastExtension.triv CastTable.empty (depth+1) r⟩)
          cases k <;> contradiction
        · intro h
          have bad := h (.call .never .trivial) (sees_head_at (.arrow a b) .function rfl k)
          cases k <;> contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private theorem normalizes_all_domain_types {p : Polarity} (domain : Ty Empty p) :
    NormalizesDomain domain (normalizeDomain domain) := by
  apply Ty.rec
    (motive_1 := fun _ t => NormalizesDomain t (normalizeDomain t))
    (motive_2 := fun _ row => NormalizesDomainRow row (normalizeDomainRow row))
    (t := domain)
  case param => intro _ impossible; exact nomatch impossible
  case any | never | int | bool | unit =>
    intro mode
    cases mode
    · exact fun _ _ => Iff.rfl
    · intro k s
      constructor <;> intro pass q seen <;> apply pass <;> cases k <;> cases q <;> exact seen
  case nominal =>
    intro mode family
    cases mode
    · exact fun _ _ => Iff.rfl
    · exact fun k s => covers_mirror k s (.nominal family)
  case union =>
    intro left right lh rh k q
    exact (union_observations left right k q).trans
      ((and_congr (lh k q) (rh k q)).trans ((all_closed_shapes _ _).1 k q).symm)
  case inter =>
    intro left right lh rh k s
    exact (intersection_requirements left right k s).trans
      ((and_congr (lh k s) (rh k s)).trans ((all_closed_shapes _ _).2 k s).symm)
  case arrow =>
    intro mode d r dh rh
    cases mode
    · exact normalize_prod_arrow d r _ _ dh rh
    · exact normalize_demand_arrow d r _ _ dh rh
  case record =>
    intro mode row ih
    have shaped := domain_row_is_record row
    cases mode
    · exact normalize_prod_record row _ shaped ih
    · exact normalize_demand_record row _ shaped ih
  case nil => intro mode f; exact True.intro
  case cons =>
    intro mode label v tail hv ht f
    by_cases h : label = f
    · subst f
      simpa only [normalizeDomainRow,EndpointShape.lookup,CastExtension.fieldAt,ite_true] using hv
    · simpa only [normalizeDomainRow,EndpointShape.lookup,CastExtension.fieldAt,h,ite_false] using ht f

#print axioms normalizes_all_domain_types

/-- Empty-table observation order on rigid finite endpoints. The argument of
a callable endpoint is contravariant for this order. -/
private def EndpointBelow (p q : EndpointShape) : Prop :=
  ∀ k, CoversAt k (p.ty .producer) (q.ty .producer)

private theorem endpoint_below_trans {p q r : EndpointShape}
    (h : EndpointBelow p q) (j : EndpointBelow q r) : EndpointBelow p r :=
  fun k test seen => h k test (j k test seen)

private theorem endpoint_below_arrow_arg {a b d r : EndpointShape}
    (below : EndpointBelow (.arrow a b) (.arrow d r)) : EndpointBelow d a := by
  intro k obs seen
  have test : Probe.holdsAt CastTable.empty (k+1) ((EndpointShape.arrow d r).ty .producer)
      (.call (d.ty .producer) .trivial) :=
    ⟨fun q need => (endpoint_probes d .demand .producer CastTable.empty k q).mp need,
      CastExtension.triv CastTable.empty (k+1) _⟩
  exact (below (k+1) _ test).1 obs
    ((endpoint_probes a .producer .demand CastTable.empty k obs).mp seen)

private theorem endpoint_between_arrows {a b d r middle : EndpointShape}
    (lo : EndpointBelow (.arrow a b) middle)
    (hi : EndpointBelow middle (.arrow d r)) :
    ∃ f s, middle = .arrow f s := by
  have called : Probe.holdsAt CastTable.empty 0 (middle.ty .producer) (.call .never .trivial) :=
    hi 0 _ ⟨True.intro,CastExtension.triv CastTable.empty 0 _⟩
  cases middle
  case arrow f s => exact ⟨f,s,rfl⟩
  case never =>
    exfalso
    exact lo 0 .int (FunctionOrder.neverProbe _ _ _)
  all_goals simp [EndpointShape.ty,Probe.holdsAt,Probe.step] at called

/-- A nonempty interval bounded by two arrows cannot be closed under
descending into the formal argument. No bound on type size is assumed. -/
private theorem no_invariant_formal_interval (a b d r : EndpointShape)
    (lowUpper : EndpointBelow a (.arrow d r))
    (highLower : EndpointBelow (.arrow a b) d)
    (ordered : EndpointBelow (.arrow a b) (.arrow d r)) : False := by
  let lo : EndpointShape := .arrow a b
  let hi : EndpointShape := .arrow d r
  have descend : ∀ limit (mid : EndpointShape), sizeOf mid < limit →
      EndpointBelow lo mid → EndpointBelow mid hi → False := by
    intro limit
    induction limit with
    | zero => intro mid impossible; omega
    | succ n ih =>
      intro mid fin lower upper
      obtain ⟨f,s,rfl⟩ := endpoint_between_arrows lower upper
      have belowA : EndpointBelow f a := endpoint_below_arrow_arg lower
      have aboveD : EndpointBelow d f := endpoint_below_arrow_arg upper
      exact ih f (by simp at fin; omega)
        (endpoint_below_trans highLower aboveD) (endpoint_below_trans belowA lowUpper)
  exact descend (sizeOf lo+1) lo (Nat.lt_succ_self _) (fun _ _ h => h) ordered

/-- A coherent callable result cannot have its own identity arrow as an
admissible argument if that arrow must itself meet the result demand.
The proof contracts arbitrary closed unions/intersections only at the
empty observation table, then uses finite descent on an interval. -/
theorem no_finite_self_formal_cycle (p returned : MonoTy) (d : Demand)
    (coherent : ∀ k (q : Probe), q.holdsAt CastTable.empty k p → q.holdsAt CastTable.empty k d)
    (self : Accepts CastTable.empty (.arrow d returned) d)
    (called : Accepts CastTable.empty p (.arrow (.arrow d returned) .any)) : False := by
  let P := normalizeDomain p
  let D := normalizeDomain d
  let Ret := normalizeDomain returned
  let A : EndpointShape := .arrow D Ret
  have d_le_p : EndpointBelow D P := by
    intro k q seen
    have transfer : CoversAt k (D.ty .producer) d :=
      (normalizes_all_domain_types d k (D.ty .producer)).mpr (fun _ yes => yes)
    exact transfer q (coherent k q ((normalizes_all_domain_types p k q).mpr seen))
  have a_le_d : EndpointBelow A D := by
    intro k q seen
    have transfer : CoversAt k (.arrow d returned : MonoTy) (D.ty .producer) :=
      (normalizes_all_domain_types d k (.arrow d returned)).mp (self k)
    exact (normalizes_all_domain_types (.arrow d returned : MonoTy) k q).mp (transfer q seen)
  have p_called : EndpointBelow P (.arrow A .any) := by
    intro k q seen
    let R : Demand := .arrow (.arrow d returned) .any
    have transfer : CoversAt k p ((normalizeDomain R).ty .producer) :=
      (normalizes_all_domain_types R k p).mp (called k)
    exact (normalizes_all_domain_types p k q).mp (transfer q seen)
  obtain ⟨F,O,reprP⟩ := endpoint_between_arrows (endpoint_below_trans a_le_d d_le_p) p_called
  obtain ⟨G,R,reprD⟩ : ∃ g r, D = .arrow g r := by
    rw [reprP] at d_le_p
    exact endpoint_between_arrows a_le_d d_le_p
  have a_le_f : EndpointBelow A F := by
    rw [reprP] at p_called
    exact endpoint_below_arrow_arg p_called
  have f_le_g : EndpointBelow F G := by
    rw [reprP,reprD] at d_le_p
    exact endpoint_below_arrow_arg d_le_p
  have g_le_d : EndpointBelow G D := by
    change EndpointBelow (.arrow D Ret) D at a_le_d
    have h : EndpointBelow (.arrow D Ret) (.arrow G R) := by rwa [← reprD]
    exact endpoint_below_arrow_arg h
  have f_le_d := endpoint_below_trans f_le_g g_le_d
  obtain ⟨H,Q,reprF⟩ : ∃ f r, F = .arrow f r := by
    rw [reprD] at f_le_d
    exact endpoint_between_arrows a_le_f f_le_d
  have h_le_d : EndpointBelow H D := by
    change EndpointBelow (.arrow D Ret) F at a_le_f
    rw [reprF] at a_le_f
    exact endpoint_below_arrow_arg a_le_f
  exact no_invariant_formal_interval H Q G R
    (by simpa only [← reprD] using h_le_d)
    (by simpa only [← reprF] using f_le_g)
    (by simpa only [← reprF,← reprD] using f_le_d)

#print axioms no_finite_self_formal_cycle

/-- Descent can follow a sequence of different mutually admitting
slots. Their offered arrows can return arbitrary types, unrelated to
the producer of the calling capability. -/
theorem no_finite_relay_request_chain
    (value returns : Nat → MonoTy) (need : Nat → Demand)
    (coherent : ∀ k depth (q : Probe), q.holdsAt CastTable.empty depth (value k) →
      q.holdsAt CastTable.empty depth (need k))
    (allRelays : ∀ i j, Accepts CastTable.empty (.arrow (need i) (returns i)) (need j))
    (calls : ∀ k, Accepts CastTable.empty (value k) (.arrow (.arrow (need (k+1)) (returns (k+1))) .any)) :
    False := by
  let P : Nat → EndpointShape := fun k => normalizeDomain (value k)
  let D : Nat → EndpointShape := fun k => normalizeDomain (need k)
  let X : Nat → EndpointShape := fun k => .arrow (D k) (normalizeDomain (returns k))
  have dBelowP (k : Nat) : EndpointBelow (D k) (P k) := by
    intro depth q seen
    have transfer : CoversAt depth ((D k).ty .producer) (need k) :=
      (normalizes_all_domain_types (need k) depth ((D k).ty .producer)).mpr (fun _ yes => yes)
    exact transfer q (coherent k depth q ((normalizes_all_domain_types (value k) depth q).mpr seen))
  have xBelowD (i j : Nat) : EndpointBelow (X i) (D j) := by
    let source : MonoTy := .arrow (need i) (returns i)
    intro depth q seen
    have transfer : CoversAt depth source ((D j).ty .producer) :=
      (normalizes_all_domain_types (need j) depth source).mp (allRelays i j depth)
    exact (normalizes_all_domain_types source depth q).mp (transfer q seen)
  have pCallable (k : Nat) : EndpointBelow (P k) (.arrow (X (k+1)) .any) := by
    let target : Demand := .arrow (.arrow (need (k+1)) (returns (k+1))) .any
    intro depth q seen
    have transfer : CoversAt depth (value k) ((normalizeDomain target).ty .producer) :=
      (normalizes_all_domain_types target depth (value k)).mp (calls k depth)
    exact (normalizes_all_domain_types (value k) depth q).mp (transfer q seen)
  have ps (k : Nat) : ∃ f r, P k = EndpointShape.arrow f r :=
    endpoint_between_arrows (endpoint_below_trans (xBelowD k k) (dBelowP k)) (pCallable k)
  have ds (k : Nat) : ∃ f r, D k = EndpointShape.arrow f r := by
    obtain ⟨f,r,e⟩ := ps k
    have upper := dBelowP k
    rw [e] at upper
    exact endpoint_between_arrows (xBelowD k k) upper
  let F : Nat → EndpointShape := fun k => Classical.choose (ps k)
  let G : Nat → EndpointShape := fun k => Classical.choose (ds k)
  have pArrow (k : Nat) : ∃ r, P k = EndpointShape.arrow (F k) r := Classical.choose_spec (ps k)
  have dArrow (k : Nat) : ∃ r, D k = EndpointShape.arrow (G k) r := Classical.choose_spec (ds k)
  have fBelowG (k : Nat) : EndpointBelow (F k) (G k) := by
    obtain ⟨o,p⟩ := pArrow k
    obtain ⟨r,d⟩ := dArrow k
    have both := dBelowP k
    rw [p,d] at both
    exact endpoint_below_arrow_arg both
  have gBelowD (i j : Nat) : EndpointBelow (G i) (D j) := by
    obtain ⟨r,d⟩ := dArrow i
    have bound := xBelowD j i
    rw [d] at bound
    exact endpoint_below_arrow_arg bound
  have fBelowD (i j : Nat) : EndpointBelow (F i) (D j) :=
    endpoint_below_trans (fBelowG i) (gBelowD i j)
  have xBelowF (k : Nat) : EndpointBelow (X (k+1)) (F k) := by
    obtain ⟨o,p⟩ := pArrow k
    have bound := pCallable k
    rw [p] at bound
    exact endpoint_below_arrow_arg bound
  have fs (k : Nat) : ∃ f r, F k = EndpointShape.arrow f r := by
    obtain ⟨r,d⟩ := dArrow k
    have upper := fBelowD k k
    rw [d] at upper
    exact endpoint_between_arrows (xBelowF k) upper
  let H : Nat → EndpointShape := fun k => Classical.choose (fs k)
  have fArrow (k : Nat) : ∃ r, F k = EndpointShape.arrow (H k) r := Classical.choose_spec (fs k)
  have hBelowNextD (i : Nat) : EndpointBelow (H i) (D (i+1)) := by
    obtain ⟨r,f⟩ := fArrow i
    have bound := xBelowF i
    rw [f] at bound
    exact endpoint_below_arrow_arg bound
  have impossible : ∀ fuel (t : EndpointShape) (i j : Nat), sizeOf t < fuel →
      EndpointBelow (F i) t → EndpointBelow t (D j) → False := by
    intro fuel
    induction fuel with
    | zero => intro t i j small; omega
    | succ fuel ih =>
      intro t i j small lower upper
      obtain ⟨x,reprL⟩ := fArrow i
      obtain ⟨y,reprR⟩ := dArrow j
      rw [reprL] at lower
      rw [reprR] at upper
      obtain ⟨m,r,rfl⟩ := endpoint_between_arrows lower upper
      have toLower : EndpointBelow (F j) m :=
        endpoint_below_trans (fBelowG j) (endpoint_below_arrow_arg upper)
      have toUpper : EndpointBelow m (D (i+1)) :=
        endpoint_below_trans (endpoint_below_arrow_arg lower) (hBelowNextD i)
      exact ih m j (i+1) (by simp at small; omega) toLower toUpper
  exact impossible (sizeOf (F 0)+1) (F 0) 0 0 (Nat.lt_succ_self _) (fun _ _ h => h) (fBelowD 0 0)

#print axioms no_finite_relay_request_chain

/-- Identity-return offers are a specialization of the general arrow-input descent. -/
theorem no_finite_identity_request_chain
    (value : Nat → MonoTy) (need : Nat → Demand)
    (coherent : ∀ k depth (q : Probe), q.holdsAt CastTable.empty depth (value k) →
      q.holdsAt CastTable.empty depth (need k))
    (allRelays : ∀ i j, Accepts CastTable.empty (.arrow (need i) (value i)) (need j))
    (calls : ∀ k, Accepts CastTable.empty (value k) (.arrow (.arrow (need (k+1)) (value (k+1))) .any)) :
    False :=
  no_finite_relay_request_chain value value need coherent allRelays calls

#print axioms no_finite_identity_request_chain

/-- Count the internal shape nodes, including the first-visible row
spine. Labels themselves do not contribute to this count. -/
private def EndpointShape.nodes : EndpointShape → Nat
  | .arrow d r => 1+d.nodes+r.nodes
  | .recordField _ v rest => 1+v.nodes+rest.nodes
  | _ => 1

private theorem erasing_nodes_le (a : EndpointShape) (f : Nat) :
    (a.eraseField f).nodes ≤ a.nodes := by
  induction a with
  | recordField label value rest _ ih =>
    by_cases same : label = f
    · simp only [EndpointShape.eraseField,same,ite_true,EndpointShape.nodes]
      omega
    · simp only [EndpointShape.eraseField,same,ite_false,EndpointShape.nodes]
      omega
  | _ => exact Nat.le_refl _

private theorem erased_payload_budget (a : EndpointShape) (f : Nat) (x : EndpointShape)
    (read : a.lookup f = some x) : 1+x.nodes+(a.eraseField f).nodes ≤ a.nodes := by
  induction a with
  | recordField key value rest _ ih =>
    by_cases same : key = f
    · have eq : value = x := by simpa [EndpointShape.lookup,same] using read
      subst x
      simp only [EndpointShape.eraseField,same,ite_true,EndpointShape.nodes]
      have remove := erasing_nodes_le rest f
      omega
    · have smaller := ih (by simpa [EndpointShape.lookup,same] using read)
      simp only [EndpointShape.eraseField,same,ite_false,EndpointShape.nodes]
      omega
  | _ => contradiction

private theorem combined_nodes_le (a : EndpointShape) :
    ∀ b : EndpointShape,
      (a.intersect b).nodes ≤ a.nodes+b.nodes ∧
      (a.conjoin b).nodes ≤ a.nodes+b.nodes ∧
      (a.intersectRow b).nodes ≤ a.nodes+b.nodes ∧
      (a.conjoinRow b).nodes ≤ a.nodes+b.nodes := by
  induction a with
  | recordField key value rest valueIH restIH =>
    intro b
    have small := restIH (b.eraseField key)
    have erasure := erasing_nodes_le b key
    have meetRow : ((EndpointShape.recordField key value rest).intersectRow b).nodes ≤
        (EndpointShape.recordField key value rest).nodes+b.nodes := by
      have tail := small.2.2.1
      cases found : b.lookup key with
      | none =>
        simp only [EndpointShape.intersectRow,found,Option.map_none,addCommon,EndpointShape.nodes]
        omega
      | some right =>
        have head := (valueIH right).1
        have saved := erased_payload_budget b key right found
        simp only [EndpointShape.intersectRow,found,Option.map_some,addCommon,EndpointShape.nodes]
        omega
    have joinRow : ((EndpointShape.recordField key value rest).conjoinRow b).nodes ≤
        (EndpointShape.recordField key value rest).nodes+b.nodes := by
      have tail := small.2.2.2
      cases found : b.lookup key with
      | none =>
        simp only [EndpointShape.conjoinRow,found,Option.map_none,Option.getD_none,EndpointShape.nodes]
        omega
      | some right =>
        have head := (valueIH right).2.1
        have saved := erased_payload_budget b key right found
        simp only [EndpointShape.conjoinRow,found,Option.map_some,Option.getD_some,EndpointShape.nodes]
        omega
    by_cases rows : b.recordHead = true
    · exact ⟨by simpa only [intersect_rows (.recordField key value rest) b rfl rows] using meetRow,
        by simpa only [conjoin_rows (.recordField key value rest) b rfl rows] using joinRow,meetRow,joinRow⟩
    · refine ⟨?_,?_,meetRow,joinRow⟩
      all_goals cases b <;>
        simp_all [EndpointShape.recordHead,EndpointShape.intersect,EndpointShape.conjoin,EndpointShape.nodes] <;> omega
  | arrow d r forD forR =>
    intro b
    cases b with
    | arrow e s =>
      obtain ⟨dm,dj,_,_⟩ := forD e
      obtain ⟨rm,rj,_,_⟩ := forR s
      rw [show ((EndpointShape.arrow d r).intersect (.arrow e s)) =
        .arrow (d.conjoin e) (r.intersect s) from rfl,
        show ((EndpointShape.arrow d r).conjoin (.arrow e s)) =
        .arrow (d.intersect e) (r.conjoin s) from rfl]
      simp only [EndpointShape.nodes,EndpointShape.intersectRow,EndpointShape.conjoinRow]
      omega
    | _ =>
      cases d <;>
        simp [EndpointShape.intersect,EndpointShape.conjoin,EndpointShape.intersectRow,
          EndpointShape.conjoinRow,EndpointShape.nodes] <;> omega
  | _ =>
    intro b
    cases b <;>
      simp [EndpointShape.intersect,EndpointShape.conjoin,EndpointShape.intersectRow,
        EndpointShape.conjoinRow,EndpointShape.nodes,EndpointShape.recordHead,beq_iff_eq] <;>
      repeat (first | omega | (split <;> simp [EndpointShape.nodes]))

private theorem normalized_domain_node_bound {p : Polarity} (t : Ty Empty p) :
    (normalizeDomain t).nodes ≤ GroundCheck.nodeCount t := by
  apply Ty.rec
    (motive_1 := fun _ t => (normalizeDomain t).nodes ≤ GroundCheck.nodeCount t)
    (motive_2 := fun _ r => (normalizeDomainRow r).nodes ≤ GroundCheck.fieldCount r)
    (t := t)
  case param => intro _ impossible; exact nomatch impossible
  case union =>
    intro l r hl hr
    have pair := (combined_nodes_le (normalizeDomain l) (normalizeDomain r)).1
    simp only [normalizeDomain,GroundCheck.nodeCount]
    omega
  case inter =>
    intro l r hl hr
    have pair := (combined_nodes_le (normalizeDomain l) (normalizeDomain r)).2.1
    simp only [normalizeDomain,GroundCheck.nodeCount]
    omega
  case arrow =>
    intro _ d r hd hr
    simp only [normalizeDomain,EndpointShape.nodes,GroundCheck.nodeCount]
    omega
  case record =>
    intro _ r hr
    simp only [normalizeDomain,GroundCheck.nodeCount]
    omega
  case cons =>
    intro _ _ v r hv hr
    simp only [normalizeDomainRow,EndpointShape.nodes,GroundCheck.fieldCount]
    omega
  all_goals intros; exact Nat.le_refl _

#print axioms normalized_domain_node_bound

/-- A finite, additive-free presentation of the empty-table observations
of a closed call domain. The original signed type need not be additive-free. -/
def ClosedCallDomain : Type := EndpointShape

def ClosedCallDomain.normalize (t : MonoTy) : ClosedCallDomain := normalizeDomain t

def ClosedCallDomain.ty (d : ClosedCallDomain) (p : Polarity) : Ty Empty p :=
  (show EndpointShape from d).ty p

def ClosedCallDomain.bottom : ClosedCallDomain := EndpointShape.never

def ClosedCallDomain.common (a b : ClosedCallDomain) : ClosedCallDomain :=
  (show EndpointShape from a).intersect b

/-- Size of the internal tree, not a time bound for normalization. -/
def ClosedCallDomain.nodes (d : ClosedCallDomain) : Nat :=
  (show EndpointShape from d).nodes

theorem ClosedCallDomain.normalize_nodes_le (t : MonoTy) :
    (ClosedCallDomain.normalize t).nodes ≤ GroundCheck.nodeCount t :=
  normalized_domain_node_bound t

theorem ClosedCallDomain.common_nodes_le (a b : ClosedCallDomain) :
    (a.common b).nodes ≤ a.nodes+b.nodes :=
  (combined_nodes_le a b).1

theorem ClosedCallDomain.normalize_observations (t : MonoTy) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k t ↔
      q.holdsAt CastTable.empty k ((ClosedCallDomain.normalize t).ty .producer) :=
  normalizes_all_domain_types t k q

theorem ClosedCallDomain.paired (d : ClosedCallDomain) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (d.ty .producer) ↔ q.holdsAt c k (d.ty .demand) :=
  endpoint_probes d .producer .demand c k q

/-- At the empty cast table, the chosen domain has precisely the
observations available in both original closed arguments. -/
theorem ClosedCallDomain.common_exact (a b : ClosedCallDomain) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k ((a.common b).ty .producer) ↔
    q.holdsAt CastTable.empty k (a.ty .producer) ∧ q.holdsAt CastTable.empty k (b.ty .producer) :=
  (all_closed_shapes a b).1 k q

/-- This replacement is only for argument comparisons. It does not
claim common observations of the inputs at nonempty cast tables. -/
def closedDomainCommon (p q : MonoTy) : Option (MonoTy × Demand) :=
  let out := (ClosedCallDomain.normalize p).common (ClosedCallDomain.normalize q)
  some (out.ty .producer,out.ty .demand)

theorem closed_domain_common_exact (p q value : MonoTy) (mirror : Demand)
    (read : closedDomainCommon p q = some (value,mirror)) :
    (∀ c k (test : Probe), test.holdsAt c k value ↔ test.holdsAt c k mirror) ∧
      ∀ k (test : Probe), test.holdsAt CastTable.empty k value ↔
        test.holdsAt CastTable.empty k p ∧ test.holdsAt CastTable.empty k q := by
  unfold closedDomainCommon at read
  cases read
  refine ⟨ClosedCallDomain.paired _,fun k test => ?_⟩
  exact (ClosedCallDomain.common_exact _ _ k test).trans
    (and_congr (ClosedCallDomain.normalize_observations p k test).symm
      (ClosedCallDomain.normalize_observations q k test).symm)

#print axioms ClosedCallDomain.normalize_observations
#print axioms ClosedCallDomain.normalize_nodes_le
#print axioms ClosedCallDomain.common_nodes_le
#print axioms ClosedCallDomain.paired
#print axioms ClosedCallDomain.common_exact
#print axioms closed_domain_common_exact

private theorem shared_arrow (a b r s d out : EndpointShape)
    (domain : commonDomain a b = some d)
    (result : ∀ source,
      Accepts CastTable.empty source (r.ty .demand) →
      Accepts CastTable.empty source (s.ty .demand) →
      Accepts CastTable.empty source (out.ty .demand))
    (fuel : Nat) (source : MonoTy) (small : GroundCheck.nodeCount source < fuel)
    (left : Accepts CastTable.empty source ((EndpointShape.arrow a r).ty .demand))
    (right : Accepts CastTable.empty source ((EndpointShape.arrow b s).ty .demand)) :
    Accepts CastTable.empty source ((EndpointShape.arrow d out).ty .demand) := by
  induction fuel generalizing source with
  | zero => omega
  | succ fuel ih =>
    have hasOutput := CastExtension.triv CastTable.empty 0 (r.ty .demand)
    have callable := left 0 (.call .never .trivial) ⟨True.intro,hasOutput⟩
    cases source with
    | never => exact Order.never_accepts_all_demands _ _
    | param name => exact nomatch name
    | union l r =>
      have bound : 1 + GroundCheck.nodeCount l + GroundCheck.nodeCount r < fuel+1 := small
      have h := (Order.accepts_union_iff _ _ _ _).mp left
      have g := (Order.accepts_union_iff _ _ _ _).mp right
      exact (Order.accepts_union_iff _ _ _ _).mpr
        ⟨ih l (by omega) h.1 g.1, ih r (by omega) h.2 g.2⟩
    | arrow input output =>
      obtain ⟨first,gotR⟩ := (GraphDemandStructure.arrow_acceptance input output
        (a.ty .producer) (r.ty .demand)).mp left
      obtain ⟨second,gotS⟩ := (GraphDemandStructure.arrow_acceptance input output
        (b.ty .producer) (s.ty .demand)).mp right
      exact (GraphDemandStructure.arrow_acceptance input output
        (d.ty .producer) (out.ty .demand)).mpr
        ⟨common_domain_sound a b d domain input first second,result output gotR gotS⟩
    | _ => simp [Probe.holdsAt,Probe.step] at callable

/-- Prefer an actual written constraint when it already implies the
other. The caller can fall back to recursively merging open choices. -/
private def dominant (a b : EndpointShape) : Option EndpointShape :=
  if GroundCheck.accepts (a.ty .producer) (b.ty .demand) then some a
  else if GroundCheck.accepts (b.ty .producer) (a.ty .demand) then some b
  else none

/-- For arrows do not interchange variance: choose the common domain
first, then merge covariant results. Different rigid outputs force
bottom in the result, not in the function. -/
private def mergeEndpoints : EndpointShape → EndpointShape → Option EndpointShape
  | a,b =>
    if distinctKinds a b then some .never
    else match a,b with
    | .arrow aArg aOut,.arrow bArg bOut => do
      let d ← commonDomain aArg bArg
      let out ← (dominant aOut bOut).orElse (fun _ => mergeEndpoints aOut bOut)
      some (.arrow d out)
    | _,_ => none
termination_by structural a _ => a

private theorem merge_clashing (a b : EndpointShape) (mixed : distinctKinds a b = true) :
    mergeEndpoints a b = some .never := by
  cases a <;> cases b <;> simp [mergeEndpoints,mixed]

private def ExactMerge (a b out : EndpointShape) : Prop :=
  Refines out a ∧ Refines out b ∧ ∀ source : MonoTy,
    Accepts CastTable.empty source (a.ty .demand) →
    Accepts CastTable.empty source (b.ty .demand) →
    Accepts CastTable.empty source (out.ty .demand)

private theorem dominant_exact (a b out : EndpointShape) (read : dominant a b = some out) :
    ExactMerge a b out := by
  unfold dominant at read
  split at read
  · rename_i h
    cases read
    exact ⟨refines_refl _,refines_check h,fun _ ha _ => ha⟩
  · split at read
    · rename_i h
      cases read
      exact ⟨refines_check h,refines_refl _,fun _ _ hb => hb⟩
    · contradiction

private theorem shared_arrow_exact (a b r s d out : EndpointShape)
    (domain : commonDomain a b = some d) (result : ExactMerge r s out) :
    ExactMerge (.arrow a r) (.arrow b s) (.arrow d out) := by
  have fits := common_domain_refined a b d domain
  refine ⟨?_,?_,fun source => shared_arrow a b r s d out domain result.2.2
    (GroundCheck.nodeCount source+1) source (by omega)⟩
  · exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr ⟨fits.1,result.1⟩
  · exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr ⟨fits.2,result.2.1⟩

/-- The combined arrow is not a guess at a helpful search witness: it
expresses exactly both endpoint obligations whenever the merge succeeds. -/
private theorem mergeEndpoints_exact (a b out : EndpointShape)
    (merged : mergeEndpoints a b = some out) : ExactMerge a b out := by
  have clashing (a b out : EndpointShape) (splitKinds : distinctKinds a b = true)
      (valid : mergeEndpoints a b = some out) : ExactMerge a b out := by
    have eq : EndpointShape.never = out := Option.some.inj ((merge_clashing _ _ splitKinds).symm.trans valid)
    subst out
    obtain ⟨x,y,isX,isY,distinct⟩ := distinct_kinds splitKinds
    exact ⟨Order.never_accepts_all_demands _ _,Order.never_accepts_all_demands _ _,
      fun p one two => rigid_collision _ _ x y isX isY distinct
        (GroundCheck.nodeCount p+1) p (by omega) one two⟩
  by_cases splitKinds : distinctKinds a b = true
  · exact clashing a b out splitKinds merged
  induction a generalizing b out with
  | arrow aArg ar _ mergeResult =>
    cases b <;> try (simp [mergeEndpoints,splitKinds] at merged; done)
    rename_i bArg br
    cases found : commonDomain aArg bArg with
    | none => simp [mergeEndpoints,splitKinds,found] at merged
    | some d =>
      have h : ((dominant ar br).orElse (fun _ => mergeEndpoints ar br)).bind (fun h => some (.arrow d h)) =
          some out := by simpa [mergeEndpoints,splitKinds,found] using merged
      cases old : dominant ar br with
      | none =>
        cases read : mergeEndpoints ar br with
        | none => simp [old,read] at h
        | some chosen =>
          have eq : EndpointShape.arrow d chosen = out := by simpa [old,read] using h
          subst out
          apply shared_arrow_exact aArg bArg ar br d chosen found
          by_cases clash : distinctKinds ar br = true
          · exact clashing ar br chosen clash read
          · exact mergeResult br chosen read clash
      | some chosen =>
        have eq : EndpointShape.arrow d chosen = out := by simpa [old] using h
        subst out
        exact shared_arrow_exact aArg bArg ar br d chosen found (dominant_exact ar br chosen old)
  | _ => cases b <;> simp [mergeEndpoints,splitKinds] at merged

private theorem mergeEndpoint_acceptance (a b out : EndpointShape)
    (wrote : mergeEndpoints a b = some out) (src : MonoTy) :
    Accepts CastTable.empty src (out.ty .demand) ↔
      Accepts CastTable.empty src (a.ty .demand) ∧
      Accepts CastTable.empty src (b.ty .demand) := by
  obtain ⟨yesA,yesB,join⟩ := mergeEndpoints_exact a b out wrote
  exact ⟨fun h => ⟨refines_pass yesA h,refines_pass yesB h⟩,fun ⟨l,r⟩ => join src l r⟩


private def mergeShapeList : EndpointShape → List EndpointShape → Option EndpointShape
  | acc,[] => some acc
  | acc,x::xs => (mergeEndpoints acc x).bind (fun joined => mergeShapeList joined xs)

private theorem merge_shape_list_exact (initial : EndpointShape) (rest : List EndpointShape)
    (out : EndpointShape) (found : mergeShapeList initial rest = some out) (source : MonoTy) :
    Accepts CastTable.empty source (out.ty .demand) ↔
    Accepts CastTable.empty source (initial.ty .demand) ∧
      ∀ v ∈ rest, Accepts CastTable.empty source (v.ty .demand) := by
  induction rest generalizing initial with
  | nil =>
    have same := Option.some.inj found
    subst out
    simp
  | cons x xs ih =>
    cases atHead : mergeEndpoints initial x with
    | none => simp [mergeShapeList,atHead] at found
    | some joined =>
      have after : mergeShapeList joined xs = some out := by simpa [mergeShapeList,atHead] using found
      rw [ih joined after,mergeEndpoint_acceptance initial x joined atHead source,List.forall_mem_cons]
      exact and_assoc

private def arrowShape (d : Demand) : Option EndpointShape :=
  match d with
  | .arrow .. => EndpointShape.read d
  | _ => none

/-- Reuse exactly the same contravariant/covariant merge within a cyclic
record path. Non-arrow requirements are handled by the record shape builder. -/
def closedArrowMeet (first : Demand) (rest : List Demand) : Option MonoTy := do
  let init ← arrowShape first
  let ends ← rest.mapM arrowShape
  let result ← mergeShapeList init ends
  some (result.ty .producer)


private theorem arrow_shape_exact (d : Demand) (shape : EndpointShape)
    (seen : arrowShape d = some shape) : d = shape.ty .demand := by
  cases d <;> try contradiction
  rename_i input output
  exact (endpoint_read_same (.arrow input output) shape seen).symm

private theorem arrow_shapes_exact (ds : List Demand) (shapes : List EndpointShape)
    (seen : ds.mapM arrowShape = some shapes) (source : MonoTy) :
    (∀ shape ∈ shapes, Accepts CastTable.empty source (shape.ty .demand)) ↔
      ∀ d ∈ ds, Accepts CastTable.empty source d := by
  induction ds generalizing shapes with
  | nil =>
    have eq : [] = shapes := Option.some.inj seen
    subst shapes
    simp
  | cons d ds ih =>
    cases head : arrowShape d with
    | none => simp [List.mapM_cons,head] at seen
    | some s =>
      cases next : ds.mapM arrowShape with
      | none => simp [List.mapM_cons,head,next] at seen
      | some ss =>
        have eq : s::ss = shapes := by simpa [List.mapM_cons,head,next] using seen
        subst shapes
        exact (List.forall_mem_cons).trans
          ((and_congr (by rw [arrow_shape_exact d s head]) (ih ss next)).trans List.forall_mem_cons.symm)

theorem closed_arrow_meet_exact (first : Demand) (rest : List Demand) (out : MonoTy)
    (checked : closedArrowMeet first rest = some out) (source : MonoTy) :
    Subtype source out ↔ Accepts CastTable.empty source first ∧
      ∀ d ∈ rest, Accepts CastTable.empty source d := by
  unfold closedArrowMeet at checked
  cases initial : arrowShape first with
  | none => simp [initial] at checked
  | some init =>
    cases entries : rest.mapM arrowShape with
    | none => simp [initial,entries] at checked
    | some ds =>
      cases joined : mergeShapeList init ds with
      | none => simp [initial,entries,joined] at checked
      | some candidate =>
        have eq : candidate.ty .producer = out := by simpa [initial,entries,joined] using checked
        subst out
        have read : Subtype source (candidate.ty .producer) ↔
            Accepts CastTable.empty source (candidate.ty .demand) := by
          constructor
          · intro upper
            exact upper CastTable.empty _ (fun k q h => (endpoint_probes _ .demand .producer _ k q).mp h)
          · intro accepts
            apply FunctionOrder.subtype_of_probes
            intro c k q seen
            exact CastExtension.empty_accepts_extends _ _ accepts c k q
              ((endpoint_probes _ .producer .demand c k q).mp seen)
        rw [read,merge_shape_list_exact init ds candidate joined source,← arrow_shape_exact first init initial]
        exact and_congr Iff.rfl (arrow_shapes_exact rest ds entries source)

#print axioms closed_arrow_meet_exact

private theorem accepts_path_merge (a b out : EndpointShape)
    (merged : mergeEndpoints a b = some out) (fuel : Nat) (p : MonoTy) (labels : List Nat)
    (size : GroundCheck.nodeCount p < fuel)
    (ha : Accepts CastTable.empty p (shape .demand a labels))
    (hb : Accepts CastTable.empty p (shape .demand b labels)) :
    Accepts CastTable.empty p (shape .demand out labels) := by
  induction fuel generalizing p labels with
  | zero => omega
  | succ fuel ih =>
    cases labels with
    | nil => exact (mergeEndpoint_acceptance a b out merged p).mpr ⟨ha,hb⟩
    | cons f tail =>
      have root : (Probe.field f .trivial).holdsAt CastTable.empty 0 (shape .demand a (f::tail)) :=
        (CastExtension.holds_field _ _ _ _ _).mpr
          ⟨shape .demand a tail,by simp [CastExtension.fieldAt],CastExtension.triv _ _ _⟩
      have impossibleHead := ha 0 _ root
      cases p with
      | never => exact Order.never_accepts_all_demands _ _
      | param i => exact nomatch i
      | union left right =>
        have sz : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 := size
        have ra := (Order.accepts_union_iff _ _ _ _).mp ha
        have rb := (Order.accepts_union_iff _ _ _ _).mp hb
        exact (Order.accepts_union_iff _ _ _ _).mpr
          ⟨ih left _ (by omega) ra.1 rb.1,ih right _ (by omega) ra.2 rb.2⟩
      | record fields =>
        obtain ⟨child,read,childA⟩ := (RecordOrder.record_acceptance _ _ _).mp ha
          f (shape .demand a tail) (by simp [CastExtension.fieldAt])
        obtain ⟨sameChild,readB,childB⟩ := (RecordOrder.record_acceptance _ _ _).mp hb
          f (shape .demand b tail) (by simp [CastExtension.fieldAt])
        rw [read] at readB
        cases readB
        have short := GroundCheck.fieldNodeCount fields f child read
        have written : 1 + GroundCheck.fieldCount fields < fuel+1 := size
        have this := ih child tail (by omega) childA childB
        change Accepts CastTable.empty (.record fields)
          (.record (.cons f (shape .demand out tail) .nil))
        apply (RecordOrder.record_acceptance _ _ _).mpr
        intro label need binding
        by_cases eq : f = label
        · subst label
          have same : shape .demand out tail = need := by simpa [CastExtension.fieldAt] using binding
          subst need
          exact ⟨child,read,this⟩
        · simp [CastExtension.fieldAt,eq] at binding
      | _ => simp [Probe.holdsAt,Probe.step] at impossibleHead

private def combineAsk (left right : Ask) : Option Ask := do
  if (left.labels == right.labels) && (left.head != right.head) then
    let terminal ← mergeEndpoints left.head right.head
    some ⟨left.labels,terminal⟩
  else none

private def withDerived (paths : List Ask) : List Ask :=
  let rigid := paths.filter (fun a => a.head.kind.isSome)
  paths ++ rigid.filterMap (fun a => rigid.findSome? (combineAsk a))

private theorem derived_needed (paths : List Ask) (p : MonoTy)
    (old : ∀ a ∈ paths, Accepts CastTable.empty p (shape .demand a.head a.labels)) :
    ∀ a ∈ withDerived paths, Accepts CastTable.empty p (shape .demand a.head a.labels) := by
  intro a found
  rcases List.mem_append.mp found with prior | derived
  · exact old a prior
  · obtain ⟨left,one,added⟩ := List.mem_filterMap.mp derived
    obtain ⟨right,two,merged⟩ := List.exists_of_findSome?_eq_some added
    have leftThere := (List.mem_filter.mp one).1
    have rightThere := (List.mem_filter.mp two).1
    unfold combineAsk at merged
    split at merged
    · rename_i read
      have align : left.labels = right.labels := beq_iff_eq.mp (Bool.and_eq_true_iff.mp read).1
      cases rule : mergeEndpoints left.head right.head with
      | none => simp [rule] at merged
      | some out =>
        rw [rule] at merged
        have eq : (⟨left.labels,out⟩ : Ask) = a := Option.some.inj merged
        subst a
        exact accepts_path_merge left.head right.head out rule
          (GroundCheck.nodeCount p+1) p left.labels (by omega) (old _ leftThere)
          (by simpa only [align] using old _ rightThere)
    · contradiction

private def children (paths : List Ask) : List Nat :=
  (paths.filterMap (fun a => a.labels.head?)).eraseDups

private def afterLabel (paths : List Ask) (label : Nat) : List Ask :=
  paths.filterMap (fun a =>
    match a.labels with
    | [] => none
    | k::rest => if k == label then some ⟨rest,a.head⟩ else none)

private theorem children_iff {paths : List Ask} {l : Nat} :
    l ∈ children paths ↔ ∃ t h, (⟨l::t,h⟩ : Ask) ∈ paths := by
  simp only [children,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨⟨path,h⟩,used,got⟩
    cases path with
    | nil => contradiction
    | cons label rest =>
      have eq : label = l := Option.some.inj got
      subst label
      exact ⟨rest,h,used⟩
  · rintro ⟨rest,head,used⟩
    exact ⟨_,used,rfl⟩

private theorem after_iff {paths : List Ask} {l : Nat} {rest : List Nat} {head : EndpointShape} :
    (⟨rest,head⟩ : Ask) ∈ afterLabel paths l ↔ (⟨l::rest,head⟩ : Ask) ∈ paths := by
  simp only [afterLabel,List.mem_filterMap]
  constructor
  · rintro ⟨⟨path,h⟩,used,got⟩
    cases path with
    | nil => contradiction
    | cons label rest' =>
      by_cases same : label = l
      · subst label
        have eq : (⟨rest',h⟩ : Ask) = ⟨rest,head⟩ := by
          apply Option.some.inj; simpa using got
        cases eq
        exact used
      · simp [beq_iff_eq,same] at got
  · intro used
    exact ⟨_,used,by simp⟩

/-- When a later written terminal is at least as demanding, use it as
the candidate. Incomparable terminals are still checked in the original
rows; choosing among them cannot justify a verdict on its own. -/
private def chooseHead : List Ask → Option EndpointShape
  | [] => none
  | ⟨[],.any⟩ :: tail => chooseHead tail
  | ⟨[],head⟩ :: tail =>
    match chooseHead tail with
    | none => some head
    | some next =>
      if GroundCheck.accepts (next.ty .producer) (head.ty .demand) then some next else some head
  | _ :: tail => chooseHead tail

private theorem head_chosen (paths : List Ask) (head : EndpointShape) (chosen : chooseHead paths = some head) :
    (⟨[],head⟩ : Ask) ∈ paths := by
  induction paths with
  | nil => contradiction
  | cons req tail ih =>
    rcases req with ⟨labels,other⟩
    cases labels with
    | nil =>
      cases other
      case any => exact List.mem_cons_of_mem _ (ih chosen)
      all_goals
        simp only [chooseHead] at chosen
        split at chosen
        · cases chosen
          exact List.mem_cons_self
        · rename_i next seen
          split at chosen
          · cases chosen
            exact List.mem_cons_of_mem _ (ih seen)
          · cases chosen
            exact List.mem_cons_self
    | cons l ls => exact List.mem_cons_of_mem _ (ih chosen)

private def pathFields {α : Type} {p : Polarity} (value : Nat → Ty α p) :
    List Nat → RecordTy α p
  | [] => .nil
  | i::tail => .cons i (value i) (pathFields value tail)

private theorem pathFields_found {p : Polarity} (value : Nat → Ty Empty p)
    (labels : List Nat) (l : Nat) :
    CastExtension.fieldAt (pathFields value labels) l =
      if l ∈ labels then some (value l) else none := by
  induction labels with
  | nil => simp [pathFields,CastExtension.fieldAt]
  | cons f tail ih =>
    by_cases same : f = l
    · subst f
      simp [pathFields,CastExtension.fieldAt]
    · have opposite : l ≠ f := Ne.symm same
      simp [pathFields,CastExtension.fieldAt,same,opposite,ih]

private def atBottom (ps : List Ask) : Bool :=
  ps.any (fun a => a.labels.isEmpty && a.head == .never)

private theorem bottom_here (ps : List Ask) (continues : atBottom ps = true) :
    (⟨[],.never⟩ : Ask) ∈ ps := by
  obtain ⟨⟨ls,h⟩,used,ready⟩ := List.any_eq_true.mp continues
  have ⟨empty,head⟩ := Bool.and_eq_true_iff.mp ready
  have eq : h = .never := beq_iff_eq.mp head
  subst h
  cases ls with
  | nil => exact used
  | cons f tail => contradiction

private def forest {α : Type} (p : Polarity) :
    Nat → List Ask → Ty α p
  | 0,ps => if atBottom ps then .never else (chooseHead ps |>.getD .any).ty p
  | n+1,ps =>
    if atBottom ps then .never else
      match children ps with
      | [] => (chooseHead ps |>.getD .any).ty p
      | labels@(_::_) => .record (pathFields (fun l => forest p n (afterLabel ps l)) labels)

private def depthOf (ps : List Ask) : Nat :=
  ps.foldl (fun n path => max n path.labels.length) 0

private theorem forest_subst {n : Nat} {p : Polarity} (a : Assignment n)
    (fuel : Nat) (ps : List Ask) :
    (forest (α := Fin n) p fuel ps).subst a = forest p fuel ps := by
  induction fuel generalizing ps with
  | zero =>
    by_cases bottom : atBottom ps = true
    · simp [forest,bottom,Ty.subst]
    · simpa [forest,bottom] using endpoint_subst (p := p) a (chooseHead ps |>.getD .any)
  | succ fuel ih =>
    by_cases bottom : atBottom ps = true
    · simp [forest,bottom,Ty.subst]
    · have fields (labels : List Nat) :
          (pathFields (fun l => forest p fuel (afterLabel ps l)) labels).subst a =
            pathFields (fun l => forest p fuel (afterLabel ps l)) labels := by
        induction labels with
        | nil => rfl
        | cons f tail rest => simp only [pathFields,RecordTy.subst,ih,rest]
      cases roots : children ps with
      | nil => simpa [forest,bottom,roots] using endpoint_subst (p := p) a (chooseHead ps |>.getD .any)
      | cons f gs =>
        simp only [forest,bottom,roots,Bool.false_eq_true,ite_false]
        exact congrArg Ty.record (fields (f::gs))

private theorem leaf_observation (ps : List Ask) (p : Polarity) (c : CastTable)
    (depth : Nat) (q : Probe)
    (evidence : q.holdsAt c depth ((chooseHead ps |>.getD .any).ty p)) :
    q = .trivial ∨ ∃ path ∈ ps, q.holdsAt c depth (shape p path.head path.labels) := by
  cases read : chooseHead ps with
  | none =>
    left
    rw [read] at evidence
    cases depth <;> cases q <;> first | rfl | exact False.elim evidence
  | some head =>
    exact Or.inr ⟨⟨[],head⟩,head_chosen ps head read,by simpa [read,shape] using evidence⟩

/-- The trie is a representation of necessary observations, not an
oracle. Any field introduced by compilation comes from an actual path;
any chosen terminal comes from an actual requirement. The proof covers
every probe and cast, including when compilation discards a clash. -/
private theorem forest_observation (fuel : Nat) (ps : List Ask) (p : Polarity)
    (casts : CastTable) (depth : Nat) (q : Probe)
    (haveProbe : q.holdsAt casts depth (forest p fuel ps)) :
    q = .trivial ∨ ∃ path ∈ ps, q.holdsAt casts depth (shape p path.head path.labels) := by
  induction fuel generalizing ps q with
  | zero =>
    by_cases bottom : atBottom ps = true
    · exact Or.inr ⟨⟨[],.never⟩,bottom_here ps bottom,FunctionOrder.neverProbe _ _ _⟩
    · exact leaf_observation ps p casts depth q (by simpa [forest,bottom] using haveProbe)
  | succ fuel ih =>
    by_cases bottom : atBottom ps = true
    · exact Or.inr ⟨⟨[],.never⟩,bottom_here ps bottom,FunctionOrder.neverProbe _ _ _⟩
    · cases roots : children ps with
      | nil => exact leaf_observation ps p casts depth q (by simpa [forest,bottom,roots] using haveProbe)
      | cons f rest =>
        simp only [forest,bottom,roots,Bool.false_eq_true,ite_false] at haveProbe
        cases q with
        | trivial => exact Or.inl rfl
        | records =>
          obtain ⟨t,h,seen⟩ : ∃ t h, (⟨f::t,h⟩ : Ask) ∈ ps := children_iff.mp (by simp [roots])
          exact Or.inr ⟨⟨f::t,h⟩,seen,by cases depth <;> trivial⟩
        | field label probe =>
          obtain ⟨child,known,got⟩ := (CastExtension.holds_field _ _ _ _ _).mp haveProbe
          rw [pathFields_found] at known
          by_cases here : label ∈ f::rest
          · have atLabel : forest p fuel (afterLabel ps label) = child := by simpa [here] using known
            subst child
            obtain ⟨path,used,holds⟩ :
                ∃ path ∈ afterLabel ps label, probe.holdsAt casts depth (shape p path.head path.labels) := by
              rcases ih _ _ got with trivial | carried
              · subst probe
                have present : label ∈ children ps := roots.symm ▸ here
                obtain ⟨tail,head,active⟩ := children_iff.mp present
                exact ⟨⟨tail,head⟩,after_iff.mpr active,CastExtension.triv _ _ _⟩
              · exact carried
            refine Or.inr ⟨⟨label::path.labels,path.head⟩,after_iff.mp used,?_⟩
            exact (CastExtension.holds_field _ _ _ _ _).mpr
              ⟨shape p path.head path.labels,by simp [CastExtension.fieldAt],holds⟩
          · simp [here] at known
        | _ => cases depth <;> exact False.elim haveProbe

private theorem forest_polarity (fuel : Nat) (ps : List Ask) (p q : Polarity)
    (casts : CastTable) (depth : Nat) (test : Probe) :
    test.holdsAt casts depth (forest p fuel ps) ↔ test.holdsAt casts depth (forest q fuel ps) := by
  induction fuel generalizing ps test with
  | zero =>
    by_cases bottom : atBottom ps = true
    · simp [forest,bottom,FunctionOrder.neverProbe]
    · simpa [forest,bottom] using endpoint_probes (chooseHead ps |>.getD .any) p q casts depth test
  | succ fuel ih =>
    by_cases bottom : atBottom ps = true
    · simp [forest,bottom,FunctionOrder.neverProbe]
    · cases roots : children ps with
      | nil => simpa [forest,bottom,roots] using endpoint_probes (chooseHead ps |>.getD .any) p q casts depth test
      | cons f rest =>
        simp only [forest,bottom,roots,Bool.false_eq_true,ite_false]
        cases test <;> try (cases depth <;> rfl)
        case field label probe =>
          rw [CastExtension.holds_field,CastExtension.holds_field,pathFields_found,pathFields_found]
          by_cases present : label ∈ f::rest
          · simpa [present] using ih (afterLabel ps label) probe
          · simp [present]

private def treeShape {α : Type} (p : Polarity) (paths : List Ask) : Ty α p :=
  forest p (depthOf (withDerived paths)) (withDerived paths)

private theorem treeShape_subst {n : Nat} {p : Polarity} (a : Assignment n) (paths : List Ask) :
    (treeShape (α := Fin n) p paths).subst a = treeShape p paths :=
  forest_subst a _ _

private theorem tree_same_views (paths : List Ask) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (treeShape .producer paths) ↔ q.holdsAt c k (treeShape .demand paths) :=
  forest_polarity _ _ _ _ _ _ _

/-- An unlabelled edge is a producer subtype; a labelled edge is one
field of an open record upper bound. -/
structure Link (n : Nat) where
  start : Fin n
  into : Fin n
  label : Option Nat

def Link.bound {n : Nat} (e : Link n) : Bound (Fin n) :=
  .subtype (.param e.start) (match e.label with
    | none => .param e.into
    | some f => .record (.cons f (.param e.into) .nil))


private def Link.prepend {n : Nat} (e : Link n) (tail : Ask) : Ask :=
  match e.label with
  | none => tail
  | some f => ⟨f::tail.labels,tail.head⟩

private theorem wrap_accepts (label : Nat) {source : MonoTy} {need : Demand}
    (inside : Accepts CastTable.empty source need) :
    Accepts CastTable.empty (.record (.cons label source .nil)) (.record (.cons label need .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro f w whereFound
  by_cases same : label = f
  · subst f
    have eq : need = w := by simpa [CastExtension.fieldAt] using whereFound
    subst w
    exact ⟨source,by simp [CastExtension.fieldAt],inside⟩
  · simp [CastExtension.fieldAt,same] at whereFound

private theorem path_propagates {n : Nat} (e : Link n) (a : Assignment n) (path : Ask)
    (row : Apply.Holds a e.bound)
    (need : Accepts CastTable.empty (a .producer e.into) (shape .demand path.head path.labels)) :
    Accepts CastTable.empty (a .producer e.start)
      (shape .demand (e.prepend path).head (e.prepend path).labels) := by
  cases e with
  | mk src target label =>
    cases label with
    | none => exact row CastTable.empty _ need
    | some f => exact row CastTable.empty _ (wrap_accepts f need)

/-- A closed ceiling is read only where the two polarities have the same
observations. In particular this does not flip an arbitrary producer union. -/
def closedCeilingDemand {α : Type} (t : Ty α .producer) : Option Demand :=
  (EndpointShape.read t).map (fun shape => shape.ty .demand)

theorem closed_ceiling_observations (t : MonoTy) (d : Demand)
    (read : closedCeilingDemand t = some d) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k t ↔ q.holdsAt c k d := by
  unfold closedCeilingDemand at read
  cases seen : EndpointShape.read t with
  | none => simp [seen] at read
  | some shape =>
    have same : shape.ty .demand = d := by simpa only [seen,Option.map_some,Option.some.injEq] using read
    subst d
    rw [← endpoint_read_same t shape seen]
    exact endpoint_probes _ _ _ _ _ _

theorem closed_ceiling_exact {n : Nat} (t : Ty (Fin n) .producer) (d : Demand)
    (read : closedCeilingDemand t = some d) (a : Assignment n) (source : MonoTy) :
    Subtype source (t.subst a) ↔ Accepts CastTable.empty source d := by
  unfold closedCeilingDemand at read
  cases seen : EndpointShape.read t with
  | none => simp [seen] at read
  | some shape =>
    have same : shape.ty .demand = d := by simpa only [seen,Option.map_some,Option.some.injEq] using read
    subst d
    rw [← endpoint_read_same t shape seen,endpoint_subst]
    constructor
    · intro given
      exact given CastTable.empty _ (fun k q h => (endpoint_probes _ .demand .producer _ k q).mp h)
    · intro given
      apply FunctionOrder.subtype_of_probes
      intro casts k q prior
      exact CastExtension.empty_accepts_extends _ _ given casts k q
        ((endpoint_probes _ .producer .demand casts k q).mp prior)

/-- The original obligation is kept, and remains the final check. An
erased proof connects it to its closed demand and compiled paths. -/
private structure Terminal (n : Nat) where
  slot : Fin n
  bound : Bound (Fin n)
  demand : Demand
  paths : List Ask
  exact : ∀ a : Assignment n, Apply.Holds a bound ↔ Accepts CastTable.empty (a .producer slot) demand
  observes : Observes demand paths

private def Terminal.ofDemand {n : Nat} (i : Fin n) (d : Ty (Fin n) .demand)
    (closed : Demand) (read : CloseWrittenType.close d = some closed)
    (paths : List Ask) (found : readDemandPaths closed = some paths) : Terminal n :=
  ⟨i,.accepts (.param i) d,closed,paths,
    fun a => by simp only [Apply.Holds,Ty.subst,CloseWrittenType.closed_subst d closed read a],
    readDemandPaths_exact closed paths found⟩

private def Terminal.ofCeiling {n : Nat} (i : Fin n) (t : Ty (Fin n) .producer)
    (shape : EndpointShape) (read : EndpointShape.read t = some shape) : Terminal n :=
  ⟨i,.subtype (.param i) t,shape.ty .demand,shape.paths,
    fun a => by
      change Subtype (a .producer i) (t.subst a) ↔ _
      exact closed_ceiling_exact t _ (by simp only [closedCeilingDemand,read,Option.map_some]) a _,
    (endpoint_path_observations shape).1 .demand⟩

private abbrev PathSet := List Ask
abbrev Paths (n : Nat) := List (Fin n × PathSet)

private def find {n : Nat} (memo : Paths n) (i : Fin n) : PathSet :=
  match memo with
  | [] => []
  | (j,paths)::tail => if i.val == j.val then paths else find tail i

private def write {n : Nat} (i : Fin n) (paths : PathSet) : Paths n → Paths n
  | [] => [(i,paths)]
  | (j,old)::tail =>
    if i.val == j.val then (i,paths)::tail else (j,old)::write i paths tail

private theorem find_write {n : Nat} (memo : Paths n) (i j : Fin n) (paths : PathSet) :
    find (write i paths memo) j = if j.val = i.val then paths else find memo j := by
  induction memo with
  | nil => simp [find,write,beq_iff_eq]
  | cons entry tail ih =>
    rcases entry with ⟨key,old⟩
    by_cases yes : i.val = key.val
    · simp only [write,find,beq_iff_eq,yes,ite_true]
      by_cases common : j.val = i.val <;> simp [← yes,common]
    · simp only [write,find,beq_iff_eq,yes,ite_false,ih]
      by_cases matchNew : j.val = i.val
      · simp [matchNew,yes]
      · simp [matchNew]

private def outgoing {n : Nat} (previous : Paths n) (e : Link n) : PathSet :=
  match e.label with
  | none => find previous e.into
  | some f => ⟨[f],.any⟩ :: (find previous e.into).map (Link.prepend e)

/-- Bounded proposal, not a bounded satisfiability verdict. Incomplete
paths cannot manufacture observations, and the reconstructed model
must pass every written edge and terminal check. -/
private def improve {n : Nat} (previous : Paths n) (memo : Paths n) (e : Link n) : Paths n :=
  let candidates := ((find memo e.start ++ outgoing previous e).eraseDups).take 1024
  write e.start candidates memo

private def seed {n : Nat} (memo : Paths n) (c : Terminal n) : Paths n :=
  write c.slot (c.paths ++ find memo c.slot) memo

private def sweep {n : Nat} (links : List (Link n)) (previous : Paths n) : Paths n :=
  links.foldl (improve previous) previous

private def closePaths {n : Nat} (links : List (Link n)) (base : Paths n) : Nat → Paths n
  | 0 => base
  | k+1 => sweep links (closePaths links base k)

private def Necessary {n : Nat} (a : Assignment n) (memo : Paths n) : Prop :=
  ∀ i, ∀ path ∈ find memo i, Accepts CastTable.empty (a .producer i) (shape .demand path.head path.labels)

private theorem outgoing_necessary {n : Nat} (a : Assignment n) (previous : Paths n)
    (e : Link n) (edge : Apply.Holds a e.bound) (prev : Necessary a previous)
    (path : Ask) (seen : path ∈ outgoing previous e) :
    Accepts CastTable.empty (a .producer e.start) (shape .demand path.head path.labels) := by
  cases e with
  | mk i j label =>
    cases label with
    | none => exact path_propagates ⟨i,j,none⟩ a path edge (prev j path seen)
    | some f =>
      rcases List.mem_cons.mp seen with rfl | fromTail
      · exact path_propagates ⟨i,j,some f⟩ a ⟨[],.any⟩ edge (FunctionOrder.acceptsAny _ _)
      · obtain ⟨rest,used,rfl⟩ := List.mem_map.mp fromTail
        exact path_propagates ⟨i,j,some f⟩ a rest edge (prev j rest used)

private theorem improve_preserves {n : Nat} (a : Assignment n)
    (previous memo : Paths n) (e : Link n) (edge : Apply.Holds a e.bound)
    (prev : Necessary a previous) (current : Necessary a memo) :
    Necessary a (improve previous memo e) := by
  intro i path used
  simp only [improve,find_write] at used
  by_cases equal : i.val = e.start.val
  · have eq : i = e.start := Fin.ext equal
    subst i
    simp only [ite_true] at used
    have found := List.mem_eraseDups.mp (List.mem_of_mem_take used)
    rcases List.mem_append.mp found with before | added
    · exact current _ _ before
    · exact outgoing_necessary a previous e edge prev path added
  · have before : path ∈ find memo i := by simpa [equal] using used
    exact current i path before

private theorem fold_preserves {n : Nat} (a : Assignment n) (previous memo : Paths n)
    (prev : Necessary a previous) (current : Necessary a memo)
    (edges : List (Link n)) (trueRows : ∀ e ∈ edges, Apply.Holds a e.bound) :
    Necessary a (edges.foldl (improve previous) memo) := by
  induction edges generalizing memo with
  | nil => exact current
  | cons e tail ih =>
    exact ih (improve previous memo e)
      (improve_preserves a previous memo e (trueRows e List.mem_cons_self) prev current)
      (fun next member => trueRows next (List.mem_cons_of_mem _ member))

private theorem seed_preserves {n : Nat} (a : Assignment n) (memo : Paths n)
    (current : Necessary a memo) (c : Terminal n) (holds : Apply.Holds a c.bound) :
    Necessary a (seed memo c) := by
  intro i path seen
  simp only [seed,find_write] at seen
  by_cases eq : i.val = c.slot.val
  · have same : i = c.slot := Fin.ext eq
    subst i
    simp only [ite_true] at seen
    rcases List.mem_append.mp seen with required | prior
    · exact (observations_required _ _ _ c.observes).mp ((c.exact a).mp holds) _ required
    · exact current _ _ prior
  · exact current _ _ (by simpa [eq] using seen)

private theorem seed_fold_preserves {n : Nat} (a : Assignment n) (memo : Paths n)
    (current : Necessary a memo) (seeds : List (Terminal n))
    (trueRows : ∀ s ∈ seeds, Apply.Holds a s.bound) :
    Necessary a (seeds.foldl seed memo) := by
  induction seeds generalizing memo with
  | nil => exact current
  | cons s tail ih =>
    exact ih (seed memo s) (seed_preserves a memo current s (trueRows s List.mem_cons_self))
      (fun next member => trueRows next (List.mem_cons_of_mem _ member))

private theorem close_paths_necessary {n : Nat} (links : List (Link n)) (a : Assignment n)
    (trueRows : ∀ e ∈ links, Apply.Holds a e.bound) (base : Paths n) (baseGood : Necessary a base)
    (fuel : Nat) : Necessary a (closePaths links base fuel) := by
  induction fuel with
  | zero => exact baseGood
  | succ fuel ih => exact fold_preserves a _ _ ih ih links trueRows

private def plan {n : Nat} (links : List (Link n)) (terminals : List (Terminal n)) : Paths n :=
  closePaths links (terminals.foldl seed []) links.length

private def demandAt {n : Nat} (memo : Paths n) (i : Fin n) : Demand :=
  treeShape .demand (find memo i)

private def producerAt {n : Nat} (memo : Paths n) (i : Fin n) : MonoTy :=
  treeShape .producer (find memo i)

private def edgeType {α : Type} {n : Nat} (e : Link n) {p : Polarity} (arg : Ty α p) : Ty α p :=
  match e.label with
  | none => arg
  | some f => .record (.cons f arg .nil)

private theorem edge_probes {n : Nat} (memo : Paths n) (e : Link n) (c : CastTable)
    (k : Nat) (q : Probe) :
    q.holdsAt c k (edgeType e (producerAt memo e.into)) ↔
      q.holdsAt c k (edgeType e (demandAt memo e.into)) := by
  cases e with
  | mk i j lab =>
    cases lab with
    | none => exact tree_same_views _ _ _ _
    | some l =>
      cases q <;> try (cases k <;> rfl)
      case field wanted probe =>
        have rel := tree_same_views (find memo j) c k probe
        change Probe.holdsAt c k (.record (.cons l (producerAt memo j) .nil)) (.field wanted probe) ↔
          Probe.holdsAt c k (.record (.cons l (demandAt memo j) .nil)) (.field wanted probe)
        rw [CastExtension.holds_field,CastExtension.holds_field]
        by_cases eq : l = wanted
        · subst wanted
          simpa [CastExtension.fieldAt,producerAt,demandAt] using rel
        · simp [CastExtension.fieldAt,eq]

private def checked {n : Nat} (links : List (Link n)) (terminals : List (Terminal n))
    (memo : Paths n) : Bool :=
  links.all (fun e => GroundCheck.accepts (producerAt memo e.start) (edgeType e (demandAt memo e.into))) &&
  terminals.all (fun t => GroundCheck.accepts (producerAt memo t.slot) t.demand)

private theorem plan_necessary {n : Nat} (links : List (Link n)) (terminals : List (Terminal n))
    (a : Assignment n) (valid : ∀ e ∈ links, Apply.Holds a e.bound)
    (seeded : ∀ t ∈ terminals, Apply.Holds a t.bound) (i : Fin n) :
    Accepts CastTable.empty (a .producer i) (demandAt (plan links terminals) i) := by
  intro k q h
  rcases forest_observation _ _ _ _ _ _ h with rfl | ⟨path,seen,probe⟩
  · exact CastExtension.triv _ _ _
  · have roots : Necessary a (terminals.foldl seed []) :=
      seed_fold_preserves a [] (by intro _ _ none; contradiction) terminals seeded
    have necessity := close_paths_necessary links a valid _ roots links.length i
    exact derived_needed _ _ necessity path seen k q probe

private theorem checked_supplies_edges {n : Nat} (links : List (Link n)) (terminals : List (Terminal n))
    (memo : Paths n) (valid : checked links terminals memo = true) (e : Link n) (inLinks : e ∈ links) :
    Apply.Holds (fun p i => treeShape p (find memo i)) e.bound := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 e inLinks
  have accepts := (GroundCheck.accepts_iff _ _).mp row
  suffices Subtype (producerAt memo e.start) (edgeType e (producerAt memo e.into)) by
    cases e with
    | mk i j lab => cases lab <;> exact this
  apply FunctionOrder.subtype_of_probes
  intro c k q seen
  exact CastExtension.empty_accepts_extends _ _ accepts c k q ((edge_probes memo e c k q).mp seen)

private theorem checked_supplies_terminals {n : Nat} (links : List (Link n)) (terminals : List (Terminal n))
    (memo : Paths n) (valid : checked links terminals memo = true)
    (t : Terminal n) (authored : t ∈ terminals) :
    Accepts CastTable.empty (producerAt memo t.slot) t.demand :=
  (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 t authored)

private inductive Use (n : Nat) where
  | edge (written : Link n)
  | terminal (written : Terminal n)
  | accepts (producer : Ty (Fin n) .producer) (slot : Fin n)
  | other (bound : Bound (Fin n))

private def Use.read {n : Nat} : Bound (Fin n) → Use n
  | .subtype (.param i) (.param j) => .edge ⟨i,j,none⟩
  | .subtype (.param i) (.record (.cons f (.param j) .nil)) => .edge ⟨i,j,some f⟩
  | .accepts producer (.param i) => .accepts producer i
  | b@(.accepts (.param i) d) =>
    match read : CloseWrittenType.close d with
    | none => .other b
    | some closed =>
      match compiled : readDemandPaths closed with
      | some paths => .terminal (Terminal.ofDemand i d closed read paths compiled)
      | none => .other b
  | b@(.subtype (.param i) t) =>
    match read : EndpointShape.read t with
    | some head => .terminal (Terminal.ofCeiling i t head read)
    | none => .other b
  | b => .other b

private def Use.original {n : Nat} : Use n → Bound (Fin n)
  | .edge e => e.bound
  | .terminal t => t.bound
  | .accepts p i => .accepts p (.param i)
  | .other b => b


private theorem original_read {n : Nat} (b : Bound (Fin n)) : (Use.read b).original = b := by
  cases b with
  | subtype l r =>
    cases l <;> try rfl
    cases r <;> try rfl
    case arrow input output =>
      simp only [Use.read]
      split <;> rfl
    case record fields =>
      cases fields with
      | nil => rfl
      | cons label value tail =>
        cases value
        case param j =>
          cases tail <;> rfl
        all_goals
          simp only [Use.read]
          split <;> rfl
  | accepts l r =>
    cases l <;> cases r <;> try rfl
    all_goals
      simp only [Use.read]
      split
      · rfl
      · split <;> rfl

private def Use.link {n : Nat} : Use n → Option (Link n)
  | .edge e => some e
  | _ => none

private def Use.stop {n : Nat} : Use n → Option (Terminal n)
  | .terminal t => some t
  | _ => none

private def Use.keys {n : Nat} : Use n → List Nat
  | .edge _ | .terminal _ => []
  | .accepts p _ => GraphFreeDemand.keys p
  | .other (.subtype p q) => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q
  | .other (.accepts p q) => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q

private def Use.freeOf {n : Nat} (pins : List Nat) : Use n → Bool
  | .edge e => !pins.contains e.start.val && !pins.contains e.into.val
  | .terminal t => !pins.contains t.slot.val
  | .accepts _ i => !pins.contains i.val
  | .other _ => true

private def Use.reduced {n : Nat} (table : Paths n) : Use n → Option (Bound (Fin n))
  | .edge _ | .terminal _ => none
  | .accepts p i => some (.accepts p (treeShape .demand (find table i)))
  | .other b => some b

private abbrev program {n : Nat} (rows : List (Bound (Fin n))) := rows.map Use.read

private def linksOf {n : Nat} (rows : List (Use n)) : List (Link n) :=
  rows.filterMap Use.link

private def terminalsOf {n : Nat} (rows : List (Use n)) : List (Terminal n) :=
  rows.filterMap Use.stop

private def pinsOf {n : Nat} (rows : List (Use n)) : List Nat :=
  rows.flatMap Use.keys


/-- A use outside the shape language pins every physical slot it
mentions. An ordinary or labelled link transports a pin in either
direction: neither endpoint is safe to change on its own. -/
private def extendPins {n : Nat} (marked : List Nat) (e : Link n) : List Nat :=
  if marked.contains e.start.val then
    if marked.contains e.into.val then marked else e.into.val :: marked
  else if marked.contains e.into.val then e.start.val :: marked else marked

private def linkPins {n : Nat} (links : List (Link n)) : Nat → List Nat → List Nat
  | 0,marked => marked
  | fuel+1,marked =>
    let next := links.foldl extendPins marked
    if next.length == marked.length then marked else linkPins links fuel next

private def mask {n : Nat} (bounds : List (Bound (Fin n))) : List Nat :=
  let rows := program bounds
  let links := linksOf rows
  linkPins links links.length (pinsOf rows)

private def detach {n : Nat} (marked : List Nat) (u : Use n) : Use n :=
  if u.freeOf marked then u else .other u.original

private theorem detach_original {n : Nat} (marked : List Nat) (b : Bound (Fin n)) :
    (detach marked (Use.read b)).original = b := by
  unfold detach
  split <;> exact original_read b

private def slice {n : Nat} (marked : List Nat) (bounds : List (Bound (Fin n))) : List (Use n) :=
  bounds.map (fun b => detach marked (Use.read b))

private def fill {n : Nat} (pins : List Nat) (table : Paths n) (a : Assignment n) : Assignment n :=
  fun p i => if i.val ∈ pins then a p i else treeShape p (find table i)

private theorem fill_compatible {n : Nat} (pins : List Nat) (table : Paths n)
    (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (fill pins table a) := by
  intro i c depth obs h
  by_cases has : i.val ∈ pins
  · simpa [fill,has] using good i c depth obs (by simpa [fill,has] using h)
  · simp only [fill,has,↓reduceIte] at h ⊢
    exact (tree_same_views (find table i) c depth obs).mp h

private theorem pin_subst {n : Nat} (rows : List (Use n)) (table : Paths n) (a : Assignment n)
    (row : Use n) (seen : row ∈ rows) {p : Polarity} (ty : Ty (Fin n) p)
    (carried : ∀ j ∈ keys ty, j ∈ row.keys) :
    ty.subst (fill (pinsOf rows) table a) = ty.subst a := by
  apply subs_agree
  intro i iMem r
  have kept : i.val ∈ pinsOf rows := List.mem_flatMap.mpr ⟨row,seen,carried _ iMem⟩
  simp [fill,kept]

private theorem original_along {n : Nat} (rows : List (Use n)) (a : Assignment n)
    (holds : ∀ row ∈ rows, Apply.Holds a row.original) :
    ∀ e ∈ linksOf rows, Apply.Holds a e.bound := by
  intro e written
  obtain ⟨origin,prior,decoded⟩ := List.mem_filterMap.mp written
  cases origin with
  | edge f =>
    have same : f = e := Option.some.inj decoded
    subst f
    exact holds _ prior
  | _ => contradiction

private theorem original_terminals {n : Nat} (rows : List (Use n)) (a : Assignment n)
    (holds : ∀ row ∈ rows, Apply.Holds a row.original) :
    ∀ t ∈ terminalsOf rows, Apply.Holds a t.bound := by
  intro t written
  obtain ⟨origin,prior,decoded⟩ := List.mem_filterMap.mp written
  cases origin with
  | terminal seed =>
    have same : seed = t := Option.some.inj decoded
    subst seed
    exact holds _ prior
  | _ => contradiction

/-- No synthesized slot can also appear under a preserved constraint.
Pins refer to the whole physical slot, not to one polarity only. -/
private def eligible {n : Nat} (rows : List (Use n)) : Bool :=
  ((linksOf rows).any (fun e => e.label.isSome) ||
    !(terminalsOf rows).isEmpty) &&
    rows.all (Use.freeOf (pinsOf rows))

private theorem restrict {n : Nat} (rows : List (Use n)) (a : Assignment n)
    (compatible : Intro.Compatible a) (holds : ∀ row ∈ rows, Apply.Holds a row.original) :
    ∀ b ∈ rows.filterMap (Use.reduced (plan (linksOf rows) (terminalsOf rows))), Apply.Holds a b := by
  intro b used
  obtain ⟨row,seen,emitted⟩ := List.mem_filterMap.mp used
  cases row with
  | edge _ | terminal _ => contradiction
  | other old =>
    have eq : old = b := Option.some.inj emitted
    subst old
    exact holds _ seen
  | accepts producer i =>
    have eq : Bound.accepts producer (treeShape .demand (find (plan (linksOf rows) (terminalsOf rows)) i)) = b :=
      Option.some.inj emitted
    subst b
    have accepted : Accepts CastTable.empty (producer.subst a) (a .demand i) := holds _ seen
    have forced := plan_necessary (linksOf rows) (terminalsOf rows) a
      (original_along rows a holds) (original_terminals rows a holds) i
    rw [Apply.Holds,treeShape_subst]
    intro k q h
    exact accepted k q (compatible i CastTable.empty k q (forced k q h))

private theorem reconstruct {n : Nat} (rows : List (Use n)) (table : Paths n)
    (a : Assignment n)
    (free : rows.all (Use.freeOf (pinsOf rows)) = true)
    (checkedRows : checked (linksOf rows) (terminalsOf rows) table = true)
    (reduced : ∀ b ∈ rows.filterMap (Use.reduced table), Apply.Holds a b) :
    ∀ row ∈ rows, Apply.Holds (fill (pinsOf rows) table a) row.original := by
  intro row seen
  have eligible := List.all_eq_true.mp free row seen
  cases row with
  | edge e =>
    have inLinks : e ∈ linksOf rows := List.mem_filterMap.mpr ⟨_,seen,rfl⟩
    have holds := checked_supplies_edges _ _ table checkedRows _ inLinks
    have apart : e.start.val ∉ pinsOf rows ∧ e.into.val ∉ pinsOf rows := by
      simpa [Use.freeOf,List.contains_iff_mem] using eligible
    cases e with
    | mk i j f =>
      cases f <;> simpa [Use.original,Link.bound,Apply.Holds,Ty.subst,RecordTy.subst,
        fill,apart.1,apart.2] using holds
  | terminal t =>
    have inTerms : t ∈ terminalsOf rows := List.mem_filterMap.mpr ⟨_,seen,rfl⟩
    have holds := checked_supplies_terminals _ _ table checkedRows _ inTerms
    have apart : t.slot.val ∉ pinsOf rows := by
      simpa [Use.freeOf,List.contains_iff_mem] using eligible
    apply (t.exact (fill (pinsOf rows) table a)).mpr
    simpa [fill,apart,producerAt] using holds
  | accepts producer i =>
    have apart : i.val ∉ pinsOf rows := by
      simpa [Use.freeOf,List.contains_iff_mem] using eligible
    have left := pin_subst rows table a _ seen producer (fun _ h => h)
    have holds : Apply.Holds a (Bound.accepts producer (treeShape .demand (find table i))) :=
      reduced _ (List.mem_filterMap.mpr ⟨_,seen,rfl⟩)
    simpa [Use.original,Apply.Holds,Ty.subst,treeShape_subst,fill,apart,left] using holds
  | other b =>
    have holds : Apply.Holds a b := reduced _ (List.mem_filterMap.mpr ⟨_,seen,rfl⟩)
    cases b with
    | subtype l r =>
      have left := pin_subst rows table a _ seen l (fun _ h => List.mem_append_left _ h)
      have right := pin_subst rows table a _ seen r (fun _ h => List.mem_append_right _ h)
      simpa [Use.original,Apply.Holds,left,right] using holds
    | accepts l r =>
      have left := pin_subst rows table a _ seen l (fun _ h => List.mem_append_left _ h)
      have right := pin_subst rows table a _ seen r (fun _ h => List.mem_append_right _ h)
      simpa [Use.original,Apply.Holds,left,right] using holds

/-- Projected argument slots can be removed from the finite-model check,
even when both polarities are live. No returned instance family is
rewritten. An unverified shape closure returns none (not false). -/
def prepare (s : Scheme) : Option Scheme :=
  let marked := mask s.bounds
  let rows := slice marked s.bounds
  if eligible rows then
    let table := plan (linksOf rows) (terminalsOf rows)
    if checked (linksOf rows) (terminalsOf rows) table then
      some ⟨s.parameters, rows.filterMap (Use.reduced table), s.body⟩
    else none
  else none

theorem prepare_equisatisfiable (s out : Scheme) (prepared : prepare s = some out) :
    (∃ t, out.Instance t) ↔ ∃ t, s.Instance t := by
  let marked := mask s.bounds
  let rows := slice marked s.bounds
  let table := plan (linksOf rows) (terminalsOf rows)
  change (if eligible rows then
    if checked (linksOf rows) (terminalsOf rows) table then
      some ⟨s.parameters, rows.filterMap (Use.reduced table), s.body⟩ else none
    else none) = some out at prepared
  by_cases admitted : eligible rows = true
  · by_cases ready : checked (linksOf rows) (terminalsOf rows) table = true
    · simp only [admitted,ready,ite_true,Option.some.injEq] at prepared
      subst out
      have permitted := (Bool.and_eq_true_iff.mp admitted).2
      constructor
      · rintro ⟨_,a,good,valid,_⟩
        have reduced : ∀ b ∈ rows.filterMap (Use.reduced table), Apply.Holds a b := by
          intro b mem
          cases b <;> exact valid _ mem
        let complete := fill (pinsOf rows) table a
        refine ⟨s.body.subst complete,complete,fill_compatible _ _ _ good,?_,rfl⟩
        intro b written
        have placed : detach marked (Use.read b) ∈ rows := List.mem_map.mpr ⟨b,written,rfl⟩
        have go := reconstruct rows table a permitted ready reduced _ placed
        rw [detach_original] at go
        cases b <;> exact go
      · rintro ⟨_,a,good,valid,_⟩
        have initial : ∀ row ∈ rows, Apply.Holds a row.original := by
          intro row mem
          obtain ⟨b,seen,rfl⟩ := List.mem_map.mp mem
          rw [detach_original]
          cases b <;> exact valid _ seen
        refine ⟨s.body.subst a,a,good,?_,rfl⟩
        intro b seen
        have go := restrict rows a good initial b seen
        cases b <;> exact go
    · simp [admitted,ready] at prepared
  · simp [admitted] at prepared


end SignedPaths
end Yulang.Goal.ProjectionGraph
