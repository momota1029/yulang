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

/-- This replacement is only for an argument comparison. It never
asserts observation equivalence at a nonempty cast table. -/
private def closedDomainHeadCommon (p q : MonoTy) : Option (MonoTy × Demand) := do
  let a ← EndpointShape.read p
  let b ← EndpointShape.read q
  let c ← commonDomain a b
  some (c.ty .producer,c.ty .demand)

private theorem common_domain_observations (a b choice : EndpointShape)
    (read : commonDomain a b = some choice) (k : Nat) (test : Probe) :
    test.holdsAt CastTable.empty k (choice.ty .producer) ↔
      test.holdsAt CastTable.empty k (a.ty .producer) ∧
      test.holdsAt CastTable.empty k (b.ty .producer) := by
  obtain ⟨inA,inB⟩ := common_domain_refined a b choice read
  constructor
  · intro has
    have usingDemand := (endpoint_probes choice .producer .demand _ k test).mp has
    exact ⟨inA k test usingDemand,inB k test usingDemand⟩
  · rintro ⟨left,right⟩
    unfold commonDomain at read
    split at read
    · cases read; exact left
    · split at read
      · cases read; exact right
      · split at read
        · rename_i distinct
          cases read
          obtain ⟨x,y,hx,hy,hxy⟩ := distinct_kinds distinct
          by_cases trivial : test = .trivial
          · subst test; exact CastExtension.triv _ _ _
          · exact False.elim (hxy (Option.some.inj
              ((probe_kind_matches a x hx k test trivial left).symm.trans
                (probe_kind_matches b y hy k test trivial right))))
        · contradiction

private theorem closed_domain_head_common_exact (p q value : MonoTy) (mirror : Demand)
    (read : closedDomainHeadCommon p q = some (value,mirror)) :
    (∀ c k (test : Probe), test.holdsAt c k value ↔ test.holdsAt c k mirror) ∧
      ∀ k (test : Probe), test.holdsAt CastTable.empty k value ↔
        test.holdsAt CastTable.empty k p ∧ test.holdsAt CastTable.empty k q := by
  unfold closedDomainHeadCommon at read
  cases left : EndpointShape.read p with
  | none => simp [left] at read
  | some a =>
    cases right : EndpointShape.read q with
    | none => simp [left,right] at read
    | some b =>
      cases found : commonDomain a b with
      | none => simp [left,right,found] at read
      | some c =>
        have eq : (c.ty .producer,c.ty .demand) = (value,mirror) := by
          simpa [left,right,found] using read
        cases eq
        refine ⟨endpoint_probes c .producer .demand,fun k test => ?_⟩
        rw [← endpoint_read_same p a left,← endpoint_read_same q b right]
        exact common_domain_observations a b c found k test

private def observedField (value : Option MonoTy) (k : Nat) (q : Probe) : Prop :=
  ∃ ty, value = some ty ∧ q.holdsAt CastTable.empty k ty

private def chooseCommonField : Option MonoTy → Option MonoTy → Option (Option EndpointShape)
  | some p,some q => do
    let a ← EndpointShape.read p
    let b ← EndpointShape.read q
    let c ← commonDomain a b
    some (some c)
  | _,_ => some none

private theorem common_field_correct (p q : Option MonoTy) (selected : Option EndpointShape)
    (chosen : chooseCommonField p q = some selected) (k : Nat) (test : Probe) :
    observedField (selected.map (fun t => t.ty .producer)) k test ↔
      observedField p k test ∧ observedField q k test := by
  cases p with
  | none =>
    cases q <;> have eq : none = selected := Option.some.inj chosen <;> subst selected <;>
      simp [observedField]
  | some p =>
    cases q with
    | none =>
      have eq : none = selected := Option.some.inj chosen
      subst selected; simp [observedField]
    | some q =>
      cases a : EndpointShape.read p with
      | none => simp [chooseCommonField,a] at chosen
      | some left =>
        cases b : EndpointShape.read q with
        | none => simp [chooseCommonField,a,b] at chosen
        | some right =>
          cases meet : commonDomain left right with
          | none => simp [chooseCommonField,a,b,meet] at chosen
          | some shape =>
            have h : some shape = selected := by simpa [chooseCommonField,a,b,meet] using chosen
            subst selected
            simp only [Option.map_some,observedField,Option.some.injEq,exists_eq_left']
            rw [← endpoint_read_same p left a,← endpoint_read_same q right b]
            exact common_domain_observations left right shape meet k test

private def sharedRecordRow (l r : RecordTy Empty .producer) :
    List Nat → Option EndpointShape
  | [] => some .emptyRecord
  | label::tail => do
    let field ← chooseCommonField (CastExtension.fieldAt l label) (CastExtension.fieldAt r label)
    let fields ← sharedRecordRow l r tail
    match field with
    | none => some fields
    | some shape => some (.recordField label shape fields)

private theorem shared_row_observations (l r : RecordTy Empty .producer) (labels : List Nat)
    (out : EndpointShape) (selected : sharedRecordRow l r labels = some out)
    (name k : Nat) (test : Probe) :
    observedField (CastExtension.fieldAt (out.row .producer) name) k test ↔
      name ∈ labels ∧ observedField (CastExtension.fieldAt l name) k test ∧
        observedField (CastExtension.fieldAt r name) k test := by
  induction labels generalizing out with
  | nil =>
    have eq : EndpointShape.emptyRecord = out := Option.some.inj selected
    subst out; simp [observedField,EndpointShape.row,CastExtension.fieldAt]
  | cons label tail ih =>
    cases field : chooseCommonField (CastExtension.fieldAt l label) (CastExtension.fieldAt r label) with
    | none => simp [sharedRecordRow,field] at selected
    | some decision =>
      cases rest : sharedRecordRow l r tail with
      | none => simp [sharedRecordRow,field,rest] at selected
      | some fields =>
        cases decision with
        | none =>
          have eq : fields = out := by simpa [sharedRecordRow,field,rest] using selected
          subst out
          rw [ih fields rest]
          by_cases same : name = label
          · subst name
            have absent := common_field_correct _ _ _ field k test
            simp only [Option.map_none,observedField,reduceCtorEq,false_and,exists_false,false_iff] at absent
            simp only [List.mem_cons,true_or,true_and]
            refine ⟨fun ⟨_,a,b⟩ => ⟨a,b⟩,?_⟩
            intro full
            exact False.elim (absent full)
          · simp [same]
        | some shape =>
          have eq : EndpointShape.recordField label shape fields = out := by
            simpa [sharedRecordRow,field,rest] using selected
          subst out
          by_cases same : name = label
          · subst name
            simpa [EndpointShape.row,CastExtension.fieldAt] using common_field_correct _ _ _ field k test
          · have different : label ≠ name := Ne.symm same
            simpa [EndpointShape.row,CastExtension.fieldAt,same,different] using ih fields rest

private def closedRecordDomainCommon : MonoTy → MonoTy → Option (MonoTy × Demand)
  | .record l,.record r =>
    (sharedRecordRow l r (GroundCheck.labels l)).map (fun out =>
      (.record (out.row .producer),.record (out.row .demand)))
  | _,_ => none

private theorem closed_record_domain_common_exact (p q value : MonoTy) (mirror : Demand)
    (read : closedRecordDomainCommon p q = some (value,mirror)) :
    (∀ c k (test : Probe), test.holdsAt c k value ↔ test.holdsAt c k mirror) ∧
      ∀ k (test : Probe), test.holdsAt CastTable.empty k value ↔
        test.holdsAt CastTable.empty k p ∧ test.holdsAt CastTable.empty k q := by
  unfold closedRecordDomainCommon at read
  split at read
  · rename_i l r
    cases built : sharedRecordRow l r (GroundCheck.labels l) with
    | none => simp [built] at read
    | some shape =>
      have eq : (.record (shape.row .producer),.record (shape.row .demand)) = (value,mirror) :=
        by simpa only [built,Option.map_some,Option.some.injEq] using read
      cases eq
      constructor
      · intro c k test
        cases test <;> try (cases k <;> rfl)
        case field name test => exact (endpoint_probes_with_row shape).2 _ _ _ _ _ _
      · intro k test
        cases test <;> try solve | (cases k <;> simp [Probe.holdsAt,Probe.step])
        case field name test =>
          rw [CastExtension.holds_field,CastExtension.holds_field,CastExtension.holds_field]
          change observedField _ k test ↔ observedField _ k test ∧ observedField _ k test
          rw [shared_row_observations _ _ _ _ built]
          refine ⟨And.right,fun ⟨left,right⟩ => ?_⟩
          obtain ⟨value,comes,seen⟩ := left
          exact ⟨GroundCheck.foundLabel _ _ _ comes,⟨value,comes,seen⟩,right⟩
  · contradiction

/-- Intersect observations used in closed argument comparisons. For
incomparable records, intersect the first-visible field requirements. -/
def closedDomainCommon (p q : MonoTy) : Option (MonoTy × Demand) :=
  (closedDomainHeadCommon p q).orElse (fun _ => closedRecordDomainCommon p q)

theorem closed_domain_common_exact (p q value : MonoTy) (mirror : Demand)
    (read : closedDomainCommon p q = some (value,mirror)) :
    (∀ c k (test : Probe), test.holdsAt c k value ↔ test.holdsAt c k mirror) ∧
      ∀ k (test : Probe), test.holdsAt CastTable.empty k value ↔
        test.holdsAt CastTable.empty k p ∧ test.holdsAt CastTable.empty k q := by
  cases simple : closedDomainHeadCommon p q with
  | none => exact closed_record_domain_common_exact _ _ _ _ (by simpa [closedDomainCommon,simple] using read)
  | some pair =>
    have same : pair = (value,mirror) := by simpa [closedDomainCommon,simple] using read
    subst pair
    exact closed_domain_head_common_exact _ _ _ _ simple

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
