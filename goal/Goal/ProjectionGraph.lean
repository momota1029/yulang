import Goal.FiniteNames
import Goal.ArrowOrderExact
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

/-- If all immediate children already exist, assemble their projections.
The finite table determines which entries can be built; a node count
does not discard a fully specified row. This is a proposal, and still
gets checked against the original constraints before being returned. -/
def shape {n : Nat} (memo : Memo n) (slots : List (Edge n)) : Option MonoTy := do
  let fs ← slots.mapM fun e => (lookup memo e.payload).map (fun t => (e.label,t))
  some (.record (fs.foldr (fun (label,t) rest => .cons label t rest) .nil))

private theorem assembled_children {n : Nat} (memo : Memo n) (slots : List (Edge n)) :
    ((slots.mapM fun e => (lookup memo e.payload).map (fun t => (e.label,t))).isSome = true) ↔
      ∀ e ∈ slots, (lookup memo e.payload).isSome = true := by
  induction slots with
  | nil => simp
  | cons e es ih =>
    rw [List.forall_mem_cons]
    cases known : lookup memo e.payload with
    | none => simp [List.mapM_cons,known]
    | some t =>
      cases rest : es.mapM (fun e => (lookup memo e.payload).map (fun v => (e.label,v))) <;>
        simpa [List.mapM_cons,known,rest] using ih

theorem shape_ready_iff {n : Nat} (memo : Memo n) (slots : List (Edge n)) :
    (shape memo slots).isSome = true ↔ ∀ e ∈ slots, (lookup memo e.payload).isSome = true := by
  have old := assembled_children memo slots
  unfold shape
  cases h : slots.mapM (fun e => (lookup memo e.payload).map (fun t => (e.label,t))) <;>
    simpa [h] using old

private theorem assembled_size (rows : List (Nat × MonoTy)) :
    GroundCheck.fieldCount (rows.foldr (fun (l,t) tail => .cons l t tail) .nil) =
      1 + (rows.map (fun x => 1 + GroundCheck.nodeCount x.2)).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨label,ty⟩
    simp only [List.foldr_cons,GroundCheck.fieldCount,List.map_cons,List.sum_cons,ih]
    omega

/-- Exact size of the deterministic proposal, charged to the actual
entries already in the table. It is not a runtime admission test. -/
theorem shape_has_written_size {n : Nat} (memo : Memo n) (slots : List (Edge n))
    (fs : List (Nat × MonoTy))
    (read : (slots.mapM fun e => (lookup memo e.payload).map (fun t => (e.label,t))) = some fs) :
    ∃ result, shape memo slots = some result ∧
      GroundCheck.nodeCount result = 2 + (fs.map (fun x => 1 + GroundCheck.nodeCount x.2)).sum := by
  refine ⟨.record (fs.foldr (fun (l,t) tail => .cons l t tail) .nil),?_,?_⟩
  · simp [shape,read]
  · rw [GroundCheck.nodeCount,assembled_size]
    omega

#print axioms shape_ready_iff
#print axioms shape_has_written_size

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

private def active {n : Nat} (edges : List (Edge n)) (i : Fin n) : Bool :=
  edges.any (fun e => e.receiver == i || e.payload == i)

private def endpointSupport {n : Nat} (es : List (Edge n)) : List (Fin n) :=
  es.flatMap fun e => [e.receiver,e.payload]

theorem support_bound {n : Nat} (es : List (Edge n)) :
    (endpointSupport es).length ≤ 2*es.length := by
  have h : (es.flatMap fun e => [e.receiver,e.payload]).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  exact Nat.le_of_eq h

theorem support_active {n : Nat} (es : List (Edge n)) (i : Fin n) :
    i ∈ endpointSupport es ↔ active es i = true := by
  simp only [endpointSupport,active,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    List.any_eq_true,Bool.or_eq_true_iff,beq_iff_eq]
  exact exists_congr fun _ => and_congr_right fun _ => or_congr eq_comm eq_comm

private theorem plan_payload_active {n : Nat} (es : List (Edge n)) (i : Fin n)
    (e : Edge n) (seen : e ∈ plan es i) : active es e.payload = true := by
  have present : e ∈ es := (List.mem_filter.mp (List.mem_eraseDups.mp seen)).1
  exact List.any_eq_true.mpr ⟨e,present,by simp⟩

private theorem inactive_has_no_plan {n : Nat} (es : List (Edge n)) (i : Fin n)
    (inactive : active es i = false) : plan es i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e seen
  have mem : e ∈ (es.filter fun e => e.receiver == i) := List.mem_eraseDups.mp seen
  obtain ⟨inside,endpoint⟩ := List.mem_filter.mp mem
  have hit : active es i = true := List.any_eq_true.mpr ⟨e,inside,Bool.or_eq_true_iff.mpr (Or.inl endpoint)⟩
  exact Bool.noConfusion (inactive.symm.trans hit)

private theorem lookup_ofFn {n : Nat} (f : Fin n → Option MonoTy) (i : Fin n) :
    lookup (Array.ofFn f) i = f i := by simp [lookup,Array.getD]

private def Matches {n : Nat} (es : List (Edge n)) (m m' : Memo n) : Prop :=
  m.size = n ∧ m'.size = n ∧ ∀ i,
    (lookup m i).isSome = (lookup m' i).isSome ∧
    (active es i = true → lookup m i = lookup m' i)

private theorem start_matches {n : Nat} (es : List (Edge n)) (f : Fin n → Option MonoTy) :
    Matches es (Array.ofFn f) (Array.ofFn f) := by
  simp only [Matches,Array.size_ofFn,true_and]
  intro i
  intro _
  exact True.intro

private theorem shape_agrees {n : Nat} (m m' : Memo n) (xs : List (Edge n))
    (good : ∀ e ∈ xs, lookup m e.payload = lookup m' e.payload) : shape m xs = shape m' xs := by
  have mapEq :
      (xs.mapM fun e => (lookup m e.payload).map (fun t => (e.label,t))) =
        (xs.mapM fun e => (lookup m' e.payload).map (fun t => (e.label,t))) := by
    induction xs with
    | nil => rfl
    | cons e tail ih =>
      have here := good e (by simp)
      have later := ih (fun e h => good e (by simp [h]))
      simp only [List.mapM_cons,here,later]
  simp only [shape,mapEq]

private theorem fill_matches {n : Nat} (es : List (Edge n)) (m m' : Memo n)
    (seed seed' : Fin n → MonoTy) (good : Matches es m m')
    (onGraph : ∀ i, active es i = true → seed i = seed' i) :
    Matches es (fill es seed m) (fill es seed' m') := by
  refine ⟨by simp [fill],by simp [fill],?_⟩
  intro i
  obtain ⟨presence,liveEq⟩ := good.2.2 i
  unfold fill
  rw [lookup_ofFn,lookup_ofFn]
  cases hit : active es i with
  | true =>
    have eq := liveEq hit
    have whole : (match lookup m i with
        | some ready => some ready
        | none => match plan es i with
          | [] => some (seed i)
          | front::tail => shape m (front::tail)) =
        (match lookup m' i with
        | some ready => some ready
        | none => match plan es i with
          | [] => some (seed' i)
          | front::tail => shape m' (front::tail)) := by
      rw [eq]
      cases lookup m' i with
      | some => rfl
      | none =>
        cases planned : plan es i with
        | nil => rw [onGraph i hit]
        | cons e tail =>
          apply shape_agrees
          intro j seen
          have member : j ∈ plan es i := planned.symm ▸ seen
          exact (good.2.2 j.payload).2 (plan_payload_active es i j member)
    exact ⟨congrArg Option.isSome whole,fun _ => whole⟩
  | false =>
    have nilPlan := inactive_has_no_plan es i hit
    simp [nilPlan]
    cases one : lookup m i <;> cases two : lookup m' i <;> rfl

private theorem lookup_in_array {n : Nat} (m : Memo n) (h : m.size = n) (i : Fin n) :
    lookup m i = m[i.val]'(by simp [h]) := by
  unfold lookup
  simp [Array.getD,show i.val < m.size by simp [h]]

private theorem rank_agrees {n : Nat} (es : List (Edge n)) (a b : Memo n)
    (good : Matches es a b) :
    (a.filter Option.isSome).size = (b.filter Option.isSome).size := by
  have eq : a.map Option.isSome = b.map Option.isSome := by
    apply Array.ext
    · simpa only [Array.size_map] using good.1.trans good.2.1.symm
    · intro i p q
      let k : Fin n := ⟨i,by simpa only [Array.size_map,good.1] using p⟩
      have h := (good.2.2 k).1
      rw [lookup_in_array a good.1 k,lookup_in_array b good.2.1 k] at h
      simpa only [Array.getElem_map] using h
  rw [← Array.countP_eq_size_filter,← Array.countP_eq_size_filter]
  have same := congrArg (Array.countP id) eq
  simpa only [Array.countP_map,Function.comp_def,id] using same

private theorem tables_match {n : Nat} (es : List (Edge n)) (m m' : Memo n)
    (seed seed' : Fin n → MonoTy) (good : Matches es m m')
    (onGraph : ∀ i, active es i = true → seed i = seed' i) (fuel : Nat) :
    Matches es (tables es seed fuel m) (tables es seed' fuel m') := by
  induction fuel generalizing m m' with
  | zero => exact good
  | succ k ih =>
    have next := fill_matches es m m' seed seed' good onGraph
    simp only [tables, ← rank_agrees es _ _ good, ← rank_agrees es _ _ next]
    split
    · exact good
    · exact ih _ _ next

private def givesPlan {n : Nat} (grouping : Partition n) (graph : List (Edge n))
    (seed : Fin n → MonoTy) : Option (Fin n → Option MonoTy) :=
  let memo := tables graph seed (n+1) (Array.ofFn (fun (_ : Fin n) => none))
  if graph.all (fun e => (lookup memo e.receiver).isSome && (lookup memo e.payload).isSome) then
    some fun i =>
      let rep := grouping.rep i
      if active graph rep then lookup memo rep else none
  else none

private theorem givesPlan_seeds_exact {n : Nat} (grouping : Partition n) (graph : List (Edge n))
    (seed seed' : Fin n → MonoTy) (live : ∀ i, active graph i = true → seed i = seed' i) :
    givesPlan grouping graph seed = givesPlan grouping graph seed' := by
  let empty : Memo n := Array.ofFn (fun (_ : Fin n) => none)
  let left := tables graph seed (n+1) empty
  let right := tables graph seed' (n+1) empty
  have rel : Matches graph left right := tables_match graph empty empty seed seed'
    (start_matches _ _) live _
  have eq : graph.all (fun e => (lookup left e.receiver).isSome && (lookup left e.payload).isSome) =
      graph.all (fun e => (lookup right e.receiver).isSome && (lookup right e.payload).isSome) := by
    apply List.all_congr rfl
    intro e
    rw [(rel.2.2 e.receiver).1,(rel.2.2 e.payload).1]
  unfold givesPlan
  change (if graph.all (fun e => (lookup left e.receiver).isSome && (lookup left e.payload).isSome)
      then some (fun i => if active graph (grouping.rep i) then lookup left (grouping.rep i) else none)
      else none) =
    (if graph.all (fun e => (lookup right e.receiver).isSome && (lookup right e.payload).isSome)
      then some (fun i => if active graph (grouping.rep i) then lookup right (grouping.rep i) else none)
      else none)
  rw [eq]
  split
  · congr 1
    funext i
    split
    · rename_i activeRep
      exact (rel.2.2 _).2 activeRep
    · rfl
  · rfl


/-- The only seeds consulted by a relabeled projection graph are its
endpoints. Keep allocated slot indices and record order unchanged. -/
private def restrictSeeds {n : Nat} (graph : List (Edge n)) (seed : Fin n → MonoTy) :
    Fin n → MonoTy :=
  let live := endpointSupport graph
  fun i => if live.contains i then seed i else .any

private theorem restrict_seed_agrees {n : Nat} (edges : List (Edge n)) (seed : Fin n → MonoTy)
    (i : Fin n) (used : active edges.eraseDups i = true) :
    seed i = restrictSeeds edges seed i := by
  obtain ⟨e,present,known⟩ := List.any_eq_true.mp used
  have live : active edges i = true := List.any_eq_true.mpr ⟨e,List.mem_eraseDups.mp present,known⟩
  have mem : i ∈ endpointSupport edges := (support_active edges i).mpr live
  simp [restrictSeeds,mem]

theorem relabeled_support_bound {n : Nat} (edges : List (Edge n)) (grouping : Partition n)
    (budget : edges.length ≤ 48) :
    (endpointSupport (edges.map (relabel grouping))).length ≤ 96 := by
  have size := support_bound (edges.map (relabel grouping))
  rw [List.length_map] at size
  omega

private def proposeFromEdges {n : Nat} (choose : List (Edge n) → (Fin n → MonoTy) → Fin n → MonoTy)
    (edges : List (Edge n)) (seed : Fin n → MonoTy) : Option (Fin n → Option MonoTy) :=
  if hasSharedNestedEdge edges then
    let grouping := saturate edges n (identity n)
    let relabeled := edges.map (relabel grouping)
    let graph := relabeled.eraseDups
    if consistent graph then
      givesPlan grouping graph (choose relabeled seed)
    else none
  else none

private def proposeWith {n : Nat} (choose : List (Edge n) → (Fin n → MonoTy) → Fin n → MonoTy)
    (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) :=
  let edges := bounds.filterMap decode
  if edges.length ≤ 48 then proposeFromEdges choose edges seed else none

/-- The former edge-gated proposal, retained for comparison and proofs.
The live nested witness calls `proposeAllEdges` instead. -/
def propose {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) :=
  proposeWith restrictSeeds bounds seed

/-- The retained record shapes are assembled without an edge or node count
cutoff. A failed plan is still only a failed proposal. -/
def proposeAllEdges {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) :=
  proposeFromEdges restrictSeeds (bounds.filterMap decode) seed

theorem propose_edge_previous_exact {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) :
    propose bounds seed =
      if (bounds.filterMap decode).length ≤ 48 then proposeAllEdges bounds seed else none := by
  rfl

private def previouslyWidthGatedProposal {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) : Option (Fin n → Option MonoTy) :=
  if n ≤ 128 then proposeWith (fun _ x => x) bounds seed else none

private theorem proposed_support_exact {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) :
    proposeWith (fun _ x => x) bounds seed = propose bounds seed := by
  unfold propose proposeWith
  dsimp only
  split
  · unfold proposeFromEdges
    dsimp only
    split
    · split
      · exact givesPlan_seeds_exact _ _ _ _ (restrict_seed_agrees _ _)
      · rfl
    · rfl
  · rfl

/-- A width gate was the only difference, even up to pointwise equality
of the actual returned plan. The original seed values are retained on
all graph endpoints and both tables stop on the same pass. -/
theorem propose_width_previous_exact {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) :
    previouslyWidthGatedProposal bounds seed = (if n ≤ 128 then propose bounds seed else none) := by
  unfold previouslyWidthGatedProposal
  rw [proposed_support_exact]

theorem propose_width_preserves_previous {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) (candidate : Fin n → Option MonoTy)
    (old : previouslyWidthGatedProposal bounds seed = some candidate) :
    propose bounds seed = some candidate := by
  rw [propose_width_previous_exact] at old
  split at old
  · exact old
  · contradiction


namespace CertifiedExpansion

/- Every recorded origin contributes once to this row's unfolded node count.
A leaf charges its seed's actual size; a receiver charges the record and nil
constructors and one cons per written field. Sharing is never certified just
because the actual DAG itself has few distinct slots. -/


structure Sized where
  ty : MonoTy
  nodes : Nat
  exact : nodes = GroundCheck.nodeCount ty

def Sized.of (t : MonoTy) : Sized :=
  ⟨t,GroundCheck.nodeCount t,rfl⟩

private def rowTree (fs : List (Nat × Sized)) : RecordTy Empty .producer :=
  fs.foldr (fun (label,t) rest => .cons label t.ty rest) .nil

private def rowCost (fs : List (Nat × Sized)) (k : Nat) : Nat :=
  fs.foldl (fun count x => count + 1 + x.2.nodes) k

private theorem rowCost_exact (fs : List (Nat × Sized)) (k : Nat) :
    rowCost fs k + 1 = k + GroundCheck.fieldCount (rowTree fs) := by
  induction fs generalizing k with
  | nil => rfl
  | cons h tail ih =>
    rcases h with ⟨lab,t⟩
    have next := ih (k+1+t.nodes)
    change rowCost tail (k+1+t.nodes) + 1 = k + (1+GroundCheck.nodeCount t.ty+GroundCheck.fieldCount (rowTree tail))
    rw [t.exact] at next ⊢
    omega

def Sized.record (parts : List (Nat × Sized)) : Sized :=
  ⟨.record (rowTree parts),rowCost parts 1 + 1,by
    rw [rowCost_exact]
    rfl⟩

def credit {n : Nat} (w : Fin n → Nat) (s : List (Fin n)) : Nat :=
  (s.map w).sum

structure Certified (n : Nat) (w : Fin n → Nat) where
  entry : Sized
  origins : Option (List (Fin n))
  sound : ∀ hs, origins = some hs → hs.Nodup ∧ entry.nodes = credit w hs

abbrev CertMemo (n : Nat) (w : Fin n → Nat) := Array (Option (Certified n w))

def CertMemo.find {n : Nat} {w : Fin n → Nat} (m : CertMemo n w) (i : Fin n) :
    Option (Certified n w) := m.getD i.val none

def itWeight {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) (i : Fin n) : Nat :=
  match plan es i with
  | [] => GroundCheck.nodeCount (seed i)
  | hd::tl => 2 + (hd::tl).length

private def baseCert {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) (i : Fin n)
    (empty : plan es i = []) : Certified n (itWeight es seed) :=
  ⟨Sized.of (seed i),some [i],by
    intro hs known
    have eq := Option.some.inj known
    subst hs
    simp [itWeight,empty,Sized.of,credit]⟩

private def certEntries {n : Nat} {w : Fin n → Nat} (fs : List (Nat × Certified n w)) :
    List (Nat × Sized) :=
  fs.map fun (l,t) => (l,t.entry)

private def allOrigins {n : Nat} {w : Fin n → Nat} (fs : List (Nat × Certified n w)) :
    Option (List (Fin n)) := do
  let used ← fs.mapM (fun f => f.2.origins)
  some used.flatten

private theorem cost_cons (fs : List (Nat × Sized)) (k c : Nat) :
    rowCost fs (k+c) = k + rowCost fs c := by
  induction fs generalizing c with
  | nil => rfl
  | cons h ls ih =>
    rcases h with ⟨l,t⟩
    change rowCost ls (k+c+1+t.nodes) = k + rowCost ls (c+1+t.nodes)
    rw [show k+c+1+t.nodes = k+(c+1+t.nodes) by omega,ih]

private theorem entries_cost {n : Nat} {w : Fin n → Nat} (fs : List (Nat × Certified n w))
    (ls : List (Fin n)) (hist : allOrigins fs = some ls) :
    rowCost (certEntries fs) 0 = fs.length + credit w ls := by
  induction fs generalizing ls with
  | nil =>
    have eq : [] = ls := Option.some.inj hist
    subst ls
    rfl
  | cons x xs ih =>
    cases now : x.2.origins with
    | none => simp [allOrigins,List.mapM_cons,now] at hist
    | some first =>
      cases later : (xs.mapM (fun f => f.2.origins)) with
      | none => simp [allOrigins,List.mapM_cons,now,later] at hist
      | some rest =>
        have htail : allOrigins xs = some rest.flatten := by simp [allOrigins,later]
        have all := ih _ htail
        have root := (x.2.sound _ now).2
        have hls : first ++ rest.flatten = ls := by
          simpa [allOrigins,List.mapM_cons,now,later] using hist
        subst ls
        change rowCost (certEntries xs) (0+1+x.2.entry.nodes) = xs.length+1 + credit w (first ++ rest.flatten)
        rw [←Nat.add_zero (0+1+x.2.entry.nodes),cost_cons,all,root]
        simp only [credit,List.map_append,List.sum_append]
        omega

private theorem joinedCost {n : Nat} {w : Fin n → Nat} (fs : List (Nat × Certified n w))
    (i : Fin n) (weight : w i = 2+fs.length)
    (ls : List (Fin n)) (available : allOrigins fs = some ls) :
    (Sized.record (certEntries fs)).nodes = credit w (i::ls) := by
  change rowCost (certEntries fs) 1 + 1 = w i + credit w ls
  rw [← Nat.add_zero 1,cost_cons,entries_cost _ _ available,weight]
  omega

private def joinedOrigins {n : Nat} {w : Fin n → Nat} (fs : List (Nat × Certified n w))
    (i : Fin n) (weight : w i = 2+fs.length) :
    {o : Option (List (Fin n)) // ∀ hs, o = some hs →
      hs.Nodup ∧ (Sized.record (certEntries fs)).nodes = credit w hs} :=
  match h : allOrigins fs with
  | none => ⟨none,by simp⟩
  | some ls =>
    if nd : (i::ls).Nodup then
      ⟨some (i::ls),by
        intro ts eq
        have same := Option.some.inj eq
        subst ts
        exact ⟨nd,joinedCost fs i weight ls h⟩⟩
    else ⟨none,by simp⟩

private theorem option_map_len {A B : Type} (fs : List A) (f : A → Option B)
    (xs : List B) (read : fs.mapM f = some xs) : xs.length = fs.length := by
  induction fs generalizing xs with
  | nil =>
    have eq : [] = xs := Option.some.inj read
    subst xs
    rfl
  | cons h tail ih =>
    cases head : f h with
    | none => simp [List.mapM_cons,head] at read
    | some x =>
      cases rest : tail.mapM f with
      | none => simp [List.mapM_cons,head,rest] at read
      | some ys =>
        have eq : x::ys = xs := by simpa [List.mapM_cons,head,rest] using read
        subst xs
        simp [ih _ rest]

def certNext {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (i : Fin n) : Option (Certified n (itWeight es seed)) :=
  match h : plan es i with
  | [] => some (baseCert es seed i h)
  | hd::tl =>
    match got : (hd::tl).mapM (fun e => (m.find e.payload).map (fun t => (e.label,t))) with
    | none => none
    | some fs =>
      let capped := rowCost (certEntries fs) 1 ≤ 256
      let provenance := joinedOrigins fs i (by
        calc
          itWeight es seed i = 2+(hd::tl).length := by simp [itWeight,h]
          _ = 2+fs.length := congrArg (2+·) (option_map_len _ _ _ got).symm)
      if capped || provenance.val.isSome then
        some ⟨Sized.record (certEntries fs),provenance.val,provenance.property⟩
      else none

private theorem credit_perm {n : Nat} (w : Fin n → Nat) {ls ts : List (Fin n)} (p : ls.Perm ts) :
    credit w ls = credit w ts := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [credit,List.sum_cons] at ih ⊢; exact ih
  | swap a b tail => simp [credit]; omega
  | trans ab bc h1 h2 => exact h1.trans h2

private theorem credit_bound {n : Nat} (w : Fin n → Nat) (ls ts : List (Fin n))
    (nd : ls.Nodup) (sub : ∀ i ∈ ls, i ∈ ts) : credit w ls ≤ credit w ts := by
  induction ls generalizing ts with
  | nil => simp [credit]
  | cons x xs ih =>
    have old : x ∈ ts := sub x (by simp)
    have well := List.nodup_cons.mp nd
    have away : ∀ i ∈ xs, i ∈ ts.erase x := by
      intro i mem
      have inTs := sub i (by simp [mem])
      by_cases eq : i = x
      · subst i
        exact False.elim (well.1 mem)
      · exact List.mem_erase_of_ne eq |>.mpr inTs
    have less := ih (ts.erase x) well.2 away
    have eq := credit_perm w (List.perm_cons_erase old)
    change w x + credit w xs ≤ _
    rw [eq]
    change w x + credit w xs ≤ w x + credit w (ts.erase x)
    omega

theorem certified_linear_cost {n : Nat} {w : Fin n → Nat} (candidate : Certified n w)
    (h : candidate.origins.isSome = true) :
    GroundCheck.nodeCount candidate.entry.ty ≤ credit w (List.finRange n) := by
  cases read : candidate.origins with
  | none => simp [read] at h
  | some hs =>
    obtain ⟨nodup,exactCost⟩ := candidate.sound _ read
    rw [←candidate.entry.exact,exactCost]
    exact credit_bound w hs _ nodup (fun i _ => by simp)


private theorem plusCount {n : Nat} (is : List (Fin n)) (f g : Fin n → Nat) :
    (is.map (fun x => f x + g x)).sum = (is.map f).sum + (is.map g).sum := by
  induction is with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem one_contains {n : Nat} (is : List (Fin n)) (j : Fin n) (nd : is.Nodup) (mem : j ∈ is) :
    (is.map (fun i => if j = i then 1 else 0)).sum = 1 := by
  have empty_count (xs : List (Fin n)) (none : j ∉ xs) :
      (xs.map (fun i => if j=i then 1 else 0)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have df : j ≠ x := fun eq => none (List.mem_cons.mpr (Or.inl eq))
      have abs : j ∉ xs := fun h => none (List.mem_cons.mpr (Or.inr h))
      simp [df,ih abs]
  induction is with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | has
    · subst x
      simp [empty_count _ no]
    · have non : j ≠ x := fun eq => no (eq ▸ has)
      simp [non,ih nd' has]

private def receiveCount {n : Nat} (es : List (Edge n)) (i : Fin n) : Nat :=
  (es.filter (fun e => e.receiver == i)).length

private theorem receive_count_total {n : Nat} (es : List (Edge n)) :
    ((List.finRange n).map (receiveCount es)).sum = es.length := by
  induction es with
  | nil =>
    change ((List.finRange n).map (fun _ => 0)).sum = 0
    induction List.finRange n with
    | nil => rfl
    | cons x xs ih => simpa using ih
  | cons e tail ih =>
    have split : receiveCount (e::tail) = fun i => (if e.receiver=i then 1 else 0) + receiveCount tail i := by
      funext i
      by_cases same : e.receiver=i <;> simp [receiveCount,same,Nat.add_comm]
    rw [split,plusCount,ih]
    have unique : (List.finRange n).Nodup := List.nodup_finRange n
    have exactly := one_contains (List.finRange n) e.receiver unique (by simp)
    rw [exactly]
    simp [Nat.add_comm]

private theorem sum_le_pointwise {α : Type} (ls : List α) (f g : α → Nat)
    (h : ∀ i ∈ ls, f i ≤ g i) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem dedup_le {α : Type} [BEq α] (ls : List α) : ls.eraseDups.length ≤ ls.length :=
  match ls with
  | [] => by simp
  | x::xs => by
    rw [List.eraseDups_cons]
    simp only [List.length_cons]
    have stage := dedup_le (xs.filter fun b => !b == x)
    have shorter := List.length_filter_le (p := fun b => !b == x) xs
    omega
termination_by ls.length
decreasing_by
  have lower := List.length_filter_le (p := fun b => !b == x) xs
  simp only [List.length_cons]
  omega

theorem linear_gate_input_bound {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) :
    credit (itWeight es seed) (List.finRange n) ≤
      (List.finRange n).length * 2 + es.length + credit (fun i => GroundCheck.nodeCount (seed i)) (List.finRange n) := by
  have each (i : Fin n) :
      itWeight es seed i ≤ 2 + receiveCount es i + GroundCheck.nodeCount (seed i) := by
    cases see : plan es i with
    | nil => simp [itWeight,see]
    | cons f fs =>
      simp only [itWeight,see]
      have le : (plan es i).length ≤ receiveCount es i := by
        unfold plan receiveCount
        exact dedup_le _
      rw [see] at le
      omega
  unfold credit
  calc
    _ ≤ ((List.finRange n).map (fun i => 2 + receiveCount es i + GroundCheck.nodeCount (seed i))).sum :=
      sum_le_pointwise _ _ _ (fun i _ => each i)
    _ = _ := by
      rw [plusCount,plusCount,receive_count_total]
      congr 2
      induction List.finRange n with
      | nil => rfl
      | cons i is ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
        omega


def certFill {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) : CertMemo n (itWeight es seed) :=
  Array.ofFn (fun i => (m.find i).orElse (fun _ => certNext es seed m i))

def certRank {n : Nat} {w : Fin n → Nat} (m : CertMemo n w) :=
  (m.filter Option.isSome).size

def certTables {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) :
    Nat → CertMemo n (itWeight es seed) → CertMemo n (itWeight es seed)
  | 0,m => m
  | k+1,m =>
    let next := certFill es seed m
    if certRank next == certRank m then m else certTables es seed k next

def certPlan {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) := do
  let edges := bounds.filterMap decode
  if !hasSharedNestedEdge edges then none else
    let parts := saturate edges n (identity n)
    let graph := (edges.map (relabel parts)).eraseDups
    if !consistent graph then none else
      let memo := certTables graph (restrictSeeds graph seed) (n+1) (Array.replicate n none)
      if graph.all (fun e => (memo.find e.receiver).isSome && (memo.find e.payload).isSome) then
        some (fun i =>
          let r := parts.rep i
          if active graph r then (memo.find r).map (fun v => v.entry.ty) else none)
      else none

/-- Prefer the existing plan verbatim. Only on failure may a duplicate-free
expansion in the fallback undergo the input-bounded record construction. -/
def oldOrCertPlan {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy) :
    Option (Fin n → Option MonoTy) :=
  (proposeAllEdges bounds seed).orElse (fun _ => certPlan bounds seed)

theorem old_plan_exact {n : Nat} (bounds : List (Bound (Fin n))) (seed : Fin n → MonoTy)
    (old : Fin n → Option MonoTy) (given : proposeAllEdges bounds seed = some old) :
    oldOrCertPlan bounds seed = some old := by simp [oldOrCertPlan,given]

def maxCertCost {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) : Nat :=
  max 257 (credit (itWeight es seed) (List.finRange n))

theorem cert_next_bounded {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (i : Fin n) (x : Certified n (itWeight es seed))
    (h : certNext es seed m i = some x) :
    GroundCheck.nodeCount x.entry.ty ≤ maxCertCost es seed := by
  unfold certNext at h
  split at h
  · have same := Option.some.inj h
    subst x
    exact Nat.le_trans (certified_linear_cost _ rfl) (Nat.le_max_right _ _)
  · rename_i hd tl edgesAt
    split at h
    · contradiction
    · rename_i fs read
      dsimp only at h
      split at h
      · rename_i chosen
        have same := Option.some.inj h
        subst x
        have next := Bool.or_eq_true_iff.mp chosen
        cases next with
        | inl old =>
          have small : rowCost (certEntries fs) 1 ≤ 256 := of_decide_eq_true old
          rw [(Sized.record (certEntries fs)).exact.symm]
          change rowCost (certEntries fs) 1 + 1 ≤ maxCertCost es seed
          exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
        | inr provenance =>
          exact Nat.le_trans (certified_linear_cost _ provenance) (Nat.le_max_right _ _)
      · contradiction

theorem uncertified_record_capped {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (i : Fin n) (x : Certified n (itWeight es seed))
    (row : (plan es i).isEmpty = false) (h : certNext es seed m i = some x)
    (shared : x.origins = none) : GroundCheck.nodeCount x.entry.ty ≤ 257 := by
  unfold certNext at h
  split at h
  · rename_i empty
    simp [empty] at row
  · split at h
    · contradiction
    · rename_i fs read
      dsimp only at h
      split at h
      · rename_i gate
        have same := Option.some.inj h
        subst x
        have casesGate := Bool.or_eq_true_iff.mp gate
        cases casesGate with
        | inl small =>
          have cap : rowCost (certEntries fs) 1 ≤ 256 := of_decide_eq_true small
          rw [(Sized.record (certEntries fs)).exact.symm]
          change rowCost (certEntries fs) 1 + 1 ≤ 257
          omega
        | inr origins =>
          exact Bool.noConfusion (origins.symm.trans (congrArg Option.isSome shared))
      · contradiction

private def Safe {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) (m : CertMemo n (itWeight es seed)) : Prop :=
  ∀ i x, m.find i = some x → GroundCheck.nodeCount x.entry.ty ≤ maxCertCost es seed

private theorem cert_fill_safe {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (h : Safe es seed m) : Safe es seed (certFill es seed m) := by
  intro i x known
  have view : (certFill es seed m).find i = (m.find i).orElse (fun _ => certNext es seed m i) := by
    simp [certFill,CertMemo.find,Array.getD]
  rw [view] at known
  cases current : m.find i with
  | none => exact cert_next_bounded es seed m i x (by simpa [current] using known)
  | some cur =>
    have same : cur=x := by simpa [current] using known
    subst x
    exact h i cur current

private theorem cert_tables_safe {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (h : Safe es seed m) (fuel : Nat) :
    Safe es seed (certTables es seed fuel m) := by
  induction fuel generalizing m with
  | zero => exact h
  | succ k ih =>
    simp only [certTables]
    split
    · exact h
    · exact ih _ (cert_fill_safe es seed m h)

theorem certified_table_bound {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) (fuel : Nat)
    (i : Fin n) (x : Certified n (itWeight es seed))
    (h : (certTables es seed fuel (Array.replicate n none)).find i = some x) :
    GroundCheck.nodeCount x.entry.ty ≤
      257 + 2*n + es.length + credit (fun i => GroundCheck.nodeCount (seed i)) (List.finRange n) := by
  have bounds := cert_tables_safe es seed (Array.replicate n none)
    (fun j y impossible => by simp [CertMemo.find,Array.getD_eq_getD_getElem?,j.isLt] at impossible) fuel i x h
  have linear := linear_gate_input_bound es seed
  rw [List.length_finRange] at linear
  unfold maxCertCost at bounds
  omega


def writtenLabels : RecordTy Empty .producer → List Nat
  | .nil => []
  | .cons label _ tail => label :: writtenLabels tail

private theorem materialized_labels (fs : List (Nat × Sized)) :
    writtenLabels (rowTree fs) = fs.map Prod.fst := by
  induction fs with
  | nil => simp [rowTree,writtenLabels]
  | cons x xs ih =>
    simp only [rowTree] at ih ⊢
    simp only [List.foldr_cons,List.map_cons]
    rw [writtenLabels,ih]

private theorem read_labels {n : Nat} {w : Fin n → Nat} (m : CertMemo n w) (es : List (Edge n))
    (fs : List (Nat × Certified n w))
    (h : (es.mapM fun e => (m.find e.payload).map (fun t => (e.label,t))) = some fs) :
    fs.map Prod.fst = es.map Edge.label := by
  induction es generalizing fs with
  | nil =>
    have eq : [] = fs := Option.some.inj h
    subst fs
    rfl
  | cons x xs ih =>
    cases now : m.find x.payload with
    | none => simp [List.mapM_cons,now] at h
    | some known =>
      cases rest : (xs.mapM fun e => (m.find e.payload).map (fun t => (e.label,t))) with
      | none => simp [List.mapM_cons,now,rest] at h
      | some observed =>
        have eq : (x.label,known)::observed = fs := by simpa [List.mapM_cons,now,rest] using h
        subst fs
        simp [ih _ rest]

theorem cert_label_order {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (i : Fin n) (x : Certified n (itWeight es seed))
    (active : (plan es i).isEmpty = false) (h : certNext es seed m i = some x) :
    ∃ fields, x.entry.ty = .record fields ∧ writtenLabels fields = (plan es i).map Edge.label := by
  unfold certNext at h
  split at h
  · rename_i empty
    simp [empty] at active
  · rename_i hd tl edgesAt
    split at h
    · contradiction
    · rename_i fs read
      dsimp only at h
      split at h
      · have same := Option.some.inj h
        subst x
        refine ⟨rowTree (certEntries fs),?_,?_⟩
        · rfl
        · rw [materialized_labels,edgesAt]
          simpa [certEntries,List.map_map,Function.comp_def] using read_labels m (hd::tl) fs read
      · contradiction


end CertifiedExpansion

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

private theorem endpoint_read_rename {A B : Type} (f : A → B) {p : Polarity} (t : Ty A p) :
    EndpointShape.read (t.subst (fun _ i => .param (f i))) = EndpointShape.read t := by
  apply Ty.rec (motive_1 := fun _ t =>
    EndpointShape.read (t.subst (fun _ i => .param (f i))) = EndpointShape.read t)
    (motive_2 := fun _ r =>
      EndpointShape.readRow (r.subst (fun _ i => .param (f i))) = EndpointShape.readRow r) (t := t)
  all_goals intros <;> simp_all [EndpointShape.read,EndpointShape.readRow,Ty.subst,RecordTy.subst]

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

/-- Descent follows a sequence of coherent slots, each of which admits
its own offer. Cross-admission is a consequence used only inside the
descent; it is not a hypothesis about the supplied terms. -/
theorem no_finite_diagonal_relay_chain
    (value returns : Nat → MonoTy) (need : Nat → Demand)
    (coherent : ∀ k depth (q : Probe), q.holdsAt CastTable.empty depth (value k) →
      q.holdsAt CastTable.empty depth (need k))
    (selfRelay : ∀ k, Accepts CastTable.empty (.arrow (need k) (returns k)) (need k))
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
  have xBelowD (i : Nat) : EndpointBelow (X i) (D i) := by
    let source : MonoTy := .arrow (need i) (returns i)
    intro depth q seen
    have transfer : CoversAt depth source ((D i).ty .producer) :=
      (normalizes_all_domain_types (need i) depth source).mp (selfRelay i depth)
    exact (normalizes_all_domain_types source depth q).mp (transfer q seen)
  have pCallable (k : Nat) : EndpointBelow (P k) (.arrow (X (k+1)) .any) := by
    let target : Demand := .arrow (.arrow (need (k+1)) (returns (k+1))) .any
    intro depth q seen
    have transfer : CoversAt depth (value k) ((normalizeDomain target).ty .producer) :=
      (normalizes_all_domain_types target depth (value k)).mp (calls k depth)
    exact (normalizes_all_domain_types (value k) depth q).mp (transfer q seen)
  have ps (k : Nat) : ∃ f r, P k = EndpointShape.arrow f r :=
    endpoint_between_arrows (endpoint_below_trans (xBelowD k) (dBelowP k)) (pCallable k)
  have ds (k : Nat) : ∃ f r, D k = EndpointShape.arrow f r := by
    obtain ⟨f,r,e⟩ := ps k
    have upper := dBelowP k
    rw [e] at upper
    exact endpoint_between_arrows (xBelowD k) upper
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
  have gBelowD (i : Nat) : EndpointBelow (G i) (D i) := by
    obtain ⟨r,d⟩ := dArrow i
    have bound := xBelowD i
    rw [d] at bound
    exact endpoint_below_arrow_arg bound
  have fBelowD (i : Nat) : EndpointBelow (F i) (D i) :=
    endpoint_below_trans (fBelowG i) (gBelowD i)
  have xBelowF (k : Nat) : EndpointBelow (X (k+1)) (F k) := by
    obtain ⟨o,p⟩ := pArrow k
    have bound := pCallable k
    rw [p] at bound
    exact endpoint_below_arrow_arg bound
  have fs (k : Nat) : ∃ f r, F k = EndpointShape.arrow f r := by
    obtain ⟨r,d⟩ := dArrow k
    have upper := fBelowD k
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
  exact impossible (sizeOf (F 0)+1) (F 0) 0 0 (Nat.lt_succ_self _) (fun _ _ h => h) (fBelowD 0)

/-- Mutually admitting offers are a special case of the diagonal chain. -/
theorem no_finite_relay_request_chain
    (value returns : Nat → MonoTy) (need : Nat → Demand)
    (coherent : ∀ k depth (q : Probe), q.holdsAt CastTable.empty depth (value k) →
      q.holdsAt CastTable.empty depth (need k))
    (allRelays : ∀ i j, Accepts CastTable.empty (.arrow (need i) (returns i)) (need j))
    (calls : ∀ k, Accepts CastTable.empty (value k) (.arrow (.arrow (need (k+1)) (returns (k+1))) .any)) :
    False :=
  no_finite_diagonal_relay_chain value returns need coherent (fun i => allRelays i i) calls

#print axioms no_finite_diagonal_relay_chain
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

/-- With the depth held fixed, an additive-free reference type has an exact
cast transport: covering its empty-table observations is enough to cover
its observations in any table. In an arrow, only the result is transported
recursively. The formal is compared in the empty table at the preceding
depth, where the reference formal itself can be used as the test argument. -/
private theorem rigid_transport_at (s : MonoTy) (shape : EndpointShape) (k : Nat)
    (fit : CoversAt k s (shape.ty .producer)) (c : CastTable) (q : Probe)
    (seen : q.holdsAt c k (shape.ty .producer)) : q.holdsAt c k s := by
  cases s with
  | param i => exact nomatch i
  | never => exact FunctionOrder.neverProbe _ _ _
  | union l r =>
    obtain ⟨hasL,hasR⟩ := (covers_at_union k l r (shape.ty .producer)).mp fit
    have hl := rigid_transport_at l shape k hasL c q seen
    have hr := rigid_transport_at r shape k hasR c q seen
    cases k <;> cases q <;> first | exact True.intro | exact ⟨hl,hr⟩
  | _ =>
    cases shape
    case any =>
      have eq : q = .trivial := by cases k <;> cases q <;> first | rfl | contradiction
      subst q
      exact CastExtension.triv _ _ _
    case never =>
      first
      | have no := fit .records (FunctionOrder.neverProbe _ _ _); cases k <;> contradiction
      | have no := fit .int (FunctionOrder.neverProbe _ _ _); cases k <;> contradiction
    case arrow si so =>
      first
      | rename_i sourceIn sourceOut
        change CoversAt k (.arrow sourceIn sourceOut : MonoTy) ((EndpointShape.arrow si so).ty .producer) at fit
        cases q <;> try solve | (cases k <;> first | exact True.intro | cases seen)
        case call argument obs =>
          cases k with
          | zero =>
            exact ⟨True.intro,rigid_transport_at sourceOut so 0
              ((covers_at_arrow_zero _ _ _ _).mp fit) c obs seen.2⟩
          | succ j =>
            obtain ⟨form,result⟩ := (covers_at_arrow_succ j _ _ _ _).mp fit
            exact ⟨fun z required => seen.1 z
              ((endpoint_probes si .producer .demand CastTable.empty j z).mp (form z required)),
              rigid_transport_at sourceOut so (j+1) result c obs seen.2⟩
      | have no := fit (.call .never .trivial) (sees_head_at (.arrow si so) .function rfl k)
        cases k <;> contradiction
    case emptyRecord =>
      have got := fit .records (sees_head_at .emptyRecord .record rfl k)
      cases k <;> cases q <;> first | exact True.intro | exact got | cases seen
    case recordField key field rest =>
      first
      | rename_i source
        change CoversAt k (.record source : MonoTy)
          (.record ((EndpointShape.recordField key field rest).row .producer)) at fit
        change q.holdsAt c k
          (.record ((EndpointShape.recordField key field rest).row .producer)) at seen
        cases q <;> try solve | (cases k <;> first | exact True.intro | cases seen)
        case field label payload =>
          let shape := EndpointShape.recordField key field rest
          obtain ⟨d,read,holds⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
          obtain ⟨u,loc,hyp⟩ := (covers_at_record k _ _).mp fit label d read
          have readShape : (shape.lookup label).map (EndpointShape.ty .producer) = some d := by
            rw [← lookup_row]; exact read
          cases take : shape.lookup label with
          | none => simp [take] at readShape
          | some sub =>
            simp [take] at readShape
            subst d
            have decreases := GroundCheck.fieldNodeCount _ _ _ loc
            exact (CastExtension.holds_field _ _ _ _ _).mpr
              ⟨u,loc,rigid_transport_at u sub k hyp c payload holds⟩
      | have no := fit .records (sees_head_at (.recordField key field rest) .record rfl k)
        cases k <;> contradiction
    all_goals
      first
      | solve
        | have h := fit .int (sees_head_at .int .int rfl k)
          cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at h <;> exact seen
      | solve
        | have h := fit .bool (sees_head_at .bool .bool rfl k)
          cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at h <;> exact seen
      | solve
        | have h := fit .unit (sees_head_at .unit .unit rfl k)
          cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at h <;> exact seen
      | solve
        | rename_i family
          have h := fit (.nominal family) (sees_head_at (.nominal family) (.nominal family) rfl k)
          cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at h <;> subst_vars <;> exact seen
termination_by GroundCheck.nodeCount s
decreasing_by
  all_goals simp_wf; subst_vars; try simp only [GroundCheck.nodeCount]; omega

/-- Normalize a written argument only on the empty-table side of a call.
The transport conclusion concerns the normalized reference, not the original
type with a nonempty cast table. -/
theorem ClosedCallDomain.transport_at (t s : MonoTy) (k : Nat)
    (fit : ∀ q : Probe, q.holdsAt CastTable.empty k t → q.holdsAt CastTable.empty k s)
    (c : CastTable) (q : Probe) :
    q.holdsAt c k ((ClosedCallDomain.normalize t).ty .producer) → q.holdsAt c k s :=
  rigid_transport_at s (ClosedCallDomain.normalize t) k
    (fun q holds => fit q ((ClosedCallDomain.normalize_observations t k q).mpr holds)) c q

/-- A genuine fixed-table arrow comparison, retaining casts recursively
in both the normalized argument and the result. -/
theorem accepts_cast_arrow_iff (c : CastTable) (pIn : Demand) (pOut : MonoTy)
    (dIn : MonoTy) (dOut : Demand) :
    Accepts c (.arrow pIn pOut) (.arrow dIn dOut) ↔
      Accepts c ((ClosedCallDomain.normalize dIn).ty .producer) pIn ∧ Accepts c pOut dOut := by
  constructor
  · intro all
    refine ⟨?_,FunctionOrder.arrow_output _ _ _ _ _ all⟩
    intro k q seen
    have trivialResult := CastExtension.triv CastTable.empty (k+1) dOut
    exact (all (k+1) (.call ((ClosedCallDomain.normalize dIn).ty .producer) .trivial)
      ⟨fun obs has => (ClosedCallDomain.normalize_observations dIn k obs).mp has,
        trivialResult⟩).1 q seen
  · rintro ⟨fits,out⟩ k q seen
    cases q <;> try solve | (cases k <;> exact seen)
    case call arg obs =>
      cases k with
      | zero => exact ⟨True.intro,out 0 obs seen.2⟩
      | succ k =>
        exact ⟨fun z need => ClosedCallDomain.transport_at dIn arg k seen.1 c z (fits k z need),
          out (k+1) obs seen.2⟩

namespace ClosedCastPlan

/-- A fixed closed comparison either has a structural obstruction or
requires a finite conjunction of directed atomic casts. `none` means
impossible in every table, not that the comparison timed out. -/
abbrev Plan := Option (List (Head × Head))

def Holds (c : CastTable) : Plan → Prop
  | none => False
  | some pairs => ∀ pair ∈ pairs, c pair.1 pair.2

private def both : Plan → Plan → Plan
  | some one,some two => some (one ++ two)
  | _,_ => none

@[simp] theorem holds_both (c : CastTable) (a b : Plan) :
    Holds c (both a b) ↔ Holds c a ∧ Holds c b := by
  cases a <;> cases b <;> try solve | simp [both,Holds]
  case some.some a b =>
    change (∀ p ∈ a++b, c p.1 p.2) ↔ (∀ p ∈ a, c p.1 p.2) ∧ ∀ p ∈ b, c p.1 p.2
    exact List.forall_mem_append

private def noCast : Plan := some []

private theorem holds_noCast (c : CastTable) : Holds c noCast := by simp [Holds,noCast]

private def sameHead : Head → Head → Bool
  | .int,.int | .bool,.bool | .unit,.unit => true
  | .nominal i,.nominal j => i == j
  | _,_ => false

private theorem same_head_exact (i j : Head) : sameHead i j = true ↔ i=j := by
  cases i <;> cases j <;> simp [sameHead]

private def edge (source target : Head) : Plan :=
  if sameHead source target then noCast else some [(source,target)]

private theorem holds_edge (c : CastTable) (source target : Head) :
    Holds c (edge source target) ↔ source=target ∨ c source target := by
  by_cases eq : source=target
  · have yes := (same_head_exact source target).mpr eq
    rw [edge,ite_eq_left yes]
    exact ⟨fun _ => .inl eq,fun _ => holds_noCast _⟩
  · have no : sameHead source target = false := by
      cases h : sameHead source target with
      | false => rfl
      | true => exact False.elim (eq ((same_head_exact source target).mp h))
    simp [edge,no,Holds,eq]

private def atomic {p : Polarity} : Ty Empty p → Option Head
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal f => some (.nominal f)
  | _ => none

private def headTy (p : Polarity) : Head → Ty Empty p
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal f => .nominal f

private def headProbe : Head → Probe
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal f => .nominal f

private theorem sees_atom (c : CastTable) (p : Polarity) (s d : Head) (k : Nat) :
    (headProbe d).holdsAt c k (headTy p s) ↔ s=d ∨ c s d := by
  cases s <;> cases d <;> cases k <;> simp [headProbe,headTy,Probe.holdsAt,Probe.step]

private theorem wants_atom (p : Polarity) (d : Head) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k (headTy p d) ↔ q=.trivial ∨ q=headProbe d := by
  cases d <;> cases k <;> cases q <;> simp [headProbe,headTy,Probe.holdsAt,Probe.step,CastTable.empty,eq_comm]

private theorem atomic_accepts (c : CastTable) (s d : Head) :
    Accepts c (headTy .producer s) (headTy .demand d) ↔ s=d ∨ c s d := by
  refine ⟨fun h => (sees_atom c .producer s d 0).mp
    (h 0 (headProbe d) ((wants_atom .demand d 0 _).mpr (.inr rfl))),?_⟩
  intro fit k q seen
  rcases (wants_atom .demand d k q).mp seen with stub | actual
  · subst q
    exact CastExtension.triv _ _ _
  · subst q
    exact (sees_atom c .producer s d k).mpr fit

mutual
  /-- Record rows count their own wrapper. The comparison measure
  strictly decreases after exposing a field or a call. -/
  private def mass {p : Polarity} : Ty Empty p → Nat
    | .arrow a b => 1+mass a+mass b
    | .union a b => 1+mass a+mass b
    | .inter a b => 1+mass a+mass b
    | .record r => rowMass r
    | _ => 1
  private def rowMass {p : Polarity} : RecordTy Empty p → Nat
    | .nil => 1
    | .cons _ field rest => 1+mass field+rowMass rest
end

private theorem endpoint_mass (s : EndpointShape) :
    (∀ p, mass (s.ty p) ≤ s.nodes) ∧
      (∀ p, rowMass (s.row p) ≤ s.nodes) := by
  induction s with
  | arrow a b ha hb =>
    refine ⟨fun p => ?_,fun p => ?_⟩
    · cases p with
      | producer =>
        have da := ha.1 .demand
        have db := hb.1 .producer
        change 1 + mass (a.ty .demand) + mass (b.ty .producer) ≤ 1 + a.nodes + b.nodes
        omega
      | demand =>
        have da := ha.1 .producer
        have db := hb.1 .demand
        change 1 + mass (a.ty .producer) + mass (b.ty .demand) ≤ 1 + a.nodes + b.nodes
        omega
    · simp only [EndpointShape.row,rowMass,EndpointShape.nodes]; omega
  | recordField f t r ht hr =>
    constructor <;> intro p
    · have x := ht.1 p
      have y := hr.2 p
      simp only [EndpointShape.ty,mass,rowMass,EndpointShape.nodes]; omega
    · have x := ht.1 p
      have y := hr.2 p
      simp only [EndpointShape.row,rowMass,EndpointShape.nodes]; omega
  | _ => exact ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

private theorem normalized_mass {p : Polarity} (t : Ty Empty p) :
    (normalizeDomain t).nodes ≤ mass t := by
  apply Ty.rec
    (motive_1 := fun _ t => (normalizeDomain t).nodes ≤ mass t)
    (motive_2 := fun _ r => (normalizeDomainRow r).nodes ≤ rowMass r)
    (t := t)
  case param => intro _ impossible; exact nomatch impossible
  case union =>
    intro l r hl hr
    have pair := (combined_nodes_le (normalizeDomain l) (normalizeDomain r)).1
    simp only [normalizeDomain,mass]
    omega
  case inter =>
    intro l r hl hr
    have pair := (combined_nodes_le (normalizeDomain l) (normalizeDomain r)).2.1
    simp only [normalizeDomain,mass]
    omega
  case arrow =>
    intro _ d r hd hr
    simp only [normalizeDomain,EndpointShape.nodes,mass]
    omega
  case record =>
    intro _ r hr
    exact hr
  case cons =>
    intro _ _ v r hv hr
    simp only [normalizeDomainRow,EndpointShape.nodes,rowMass]
    omega
  all_goals intros; exact Nat.le_refl _

private theorem normalize_comparison_mass (t : MonoTy) :
    mass ((ClosedCallDomain.normalize t).ty .producer) ≤ mass t :=
  Nat.le_trans ((endpoint_mass (normalizeDomain t)).1 .producer) (normalized_mass t)

private theorem field_mass {p : Polarity} (fields : RecordTy Empty p)
    (label : Nat) (t : Ty Empty p) (found : CastExtension.fieldAt fields label = some t) :
    mass t < rowMass fields := by
  revert label t
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ r => ∀ label t, CastExtension.fieldAt r label = some t → mass t < rowMass r)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ bad; simp [CastExtension.fieldAt] at bad
  case cons =>
    intro mode key val tail _ ih label t found
    by_cases same : key=label
    · simp [CastExtension.fieldAt,same] at found
      subst t
      simp only [rowMass]; omega
    · have smaller := ih label t (by simpa [CastExtension.fieldAt,same] using found)
      simp only [rowMass]; omega

private def collect (get : Nat → Plan) : List Nat → Plan
  | [] => noCast
  | l::rest => both (get l) (collect get rest)

private theorem holds_collect (c : CastTable) (get : Nat → Plan) (ls : List Nat) :
    Holds c (collect get ls) ↔ ∀ l ∈ ls, Holds c (get l) := by
  induction ls with
  | nil => simp [collect,holds_noCast]
  | cons l ls ih => simp [collect,ih]

private def fieldPlan (recurse : MonoTy → Demand → Plan)
    (actual : RecordTy Empty .producer) (required : RecordTy Empty .demand) (label : Nat) :
    Plan :=
  match CastExtension.fieldAt required label with
  | none => noCast
  | some d =>
    match CastExtension.fieldAt actual label with
    | none => none
    | some p => recurse p d

/-- The counter is a strictly decreasing size of the two written
types, including normalized call formals, not a solver resource cap. -/
private def compileAt : Nat → MonoTy → Demand → Plan
  | 0,_,_ => none
  | fuel+1,s,d =>
    match s,d with
    | .never,_ => noCast
    | .union a b,_ => both (compileAt fuel a d) (compileAt fuel b d)
    | _,.any => noCast
    | _,.inter a b => both (compileAt fuel s a) (compileAt fuel s b)
    | .arrow ip op,.arrow id od =>
      both (compileAt fuel ((ClosedCallDomain.normalize id).ty .producer) ip)
        (compileAt fuel op od)
    | .record fs,.record gs =>
      collect (fieldPlan (compileAt fuel) fs gs) (GroundCheck.labels gs)
    | _,_ =>
      match atomic s,atomic d with
      | some a,some b => edge a b
      | _,_ => none

private def FieldChecks (c : CastTable) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand) : Prop :=
  ∀ label needed, CastExtension.fieldAt d label = some needed →
    ∃ got, CastExtension.fieldAt s label = some got ∧ Accepts c got needed

private theorem cast_record_iff (c : CastTable) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand) :
    Accepts c (.record s) (.record d) ↔ FieldChecks c s d := by
  constructor
  · intro whole f needed appears
    have someProbe := whole 0 (.field f .trivial)
      ((CastExtension.holds_field _ _ _ _ _).mpr ⟨needed,appears,CastExtension.triv _ _ _⟩)
    obtain ⟨got,read,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp someProbe
    refine ⟨got,read,?_⟩
    intro k q seen
    obtain ⟨again,located,seenWithCast⟩ := (CastExtension.holds_field _ _ _ _ _).mp
      (whole k (.field f q) ((CastExtension.holds_field _ _ _ _ _).mpr ⟨needed,appears,seen⟩))
    rw [read] at located
    cases located
    exact seenWithCast
  · intro field k q seen
    cases q <;> try (cases k <;> exact seen)
    case field name test =>
      obtain ⟨needed,listed,pass⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
      obtain ⟨got,read,works⟩ := field name needed listed
      exact (CastExtension.holds_field _ _ _ _ _).mpr ⟨got,read,works k test pass⟩

private theorem record_compiles (c : CastTable) (fuel : Nat) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand)
    (ih : ∀ a b, mass a+mass b < fuel → (Holds c (compileAt fuel a b) ↔ Accepts c a b))
    (room : rowMass s+rowMass d < fuel+1) :
    Holds c (collect (fieldPlan (compileAt fuel) s d) (GroundCheck.labels d)) ↔
      FieldChecks c s d := by
  rw [holds_collect]
  constructor
  · intro all label needed read
    have h := all label (GroundCheck.foundLabel d label needed read)
    cases got : CastExtension.fieldAt s label with
    | none => simp [fieldPlan,read,got,Holds] at h
    | some a =>
      have x := field_mass s label a got
      have y := field_mass d label needed read
      exact ⟨a,rfl,(ih a needed (by omega)).mp (by simpa only [fieldPlan,read,got] using h)⟩
  · intro all label _
    cases read : CastExtension.fieldAt d label with
    | none => simpa only [fieldPlan,read] using holds_noCast c
    | some needed =>
      obtain ⟨a,got,h⟩ := all label needed read
      have x := field_mass s label a got
      have y := field_mass d label needed read
      simpa only [fieldPlan,read,got] using (ih a needed (by omega)).mpr h

private theorem reject_probe (c : CastTable) {s : MonoTy} {d : Demand} (q : Probe)
    (asked : q.holdsAt CastTable.empty 0 d) (absent : ¬ q.holdsAt c 0 s) : ¬ Accepts c s d :=
  fun yes => absent (yes 0 q asked)

set_option linter.unusedSimpArgs false in
private theorem compile_depth_exact (c : CastTable) (fuel : Nat) (s : MonoTy) (d : Demand)
    (room : mass s+mass d < fuel) :
    Holds c (compileAt fuel s d) ↔ Accepts c s d := by
  induction fuel generalizing s d with
  | zero => omega
  | succ fuel ih =>
    cases s
    case never =>
      exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => holds_noCast _⟩
    case param empty => exact nomatch empty
    case union a b =>
      simp only [mass] at room
      rw [compileAt,holds_both,ih a d (by omega),ih b d (by omega),Order.accepts_union_iff]
    all_goals cases d
    all_goals try (rename_i impossible; exact Empty.elim impossible)
    all_goals try solve
      | exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => holds_noCast _⟩
    all_goals try solve
      | have split (s : MonoTy) (a b : Demand)
          (eq : compileAt (fuel+1) s (.inter a b) = both (compileAt fuel s a) (compileAt fuel s b))
          (room : mass s + mass (.inter a b) < fuel+1) :
          Holds c (compileAt (fuel+1) s (.inter a b)) ↔ Accepts c s (.inter a b) := by
           simp only [mass] at room
           rw [eq,holds_both,ih s a (by omega),ih s b (by omega),Order.accepts_inter_iff]
        apply split
        · rfl
        · assumption
    case arrow.arrow a b x y =>
      change Demand at a
      change MonoTy at x
      have shrink := normalize_comparison_mass x
      change (1 + @mass .demand a + @mass .producer b) +
        (1 + @mass .producer x + @mass .demand y) < fuel+1 at room
      have left := ih ((ClosedCallDomain.normalize x).ty .producer) a (by omega)
      have right := ih b y (by omega)
      exact (holds_both c _ _).trans ((and_congr left right).trans (accepts_cast_arrow_iff _ _ _ _ _).symm)
    case record.record fs gs =>
      simp only [compileAt,cast_record_iff]
      exact record_compiles _ _ _ _ ih (by exact room)
    all_goals first
      | exact (holds_edge _ _ _).trans (atomic_accepts _ _ _).symm
      | change False ↔ Accepts c _ _
        refine ⟨False.elim,?_⟩
        first
        | solve
          | apply reject_probe c .records <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply reject_probe c .int <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply reject_probe c .bool <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply reject_probe c .unit <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply reject_probe c (.call .never .trivial)
            · exact ⟨True.intro,CastExtension.triv CastTable.empty 0 _⟩
            · simp [Probe.holdsAt,Probe.step]
        | solve
          | rename_i i
            apply reject_probe c (.nominal i) <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]

/-- Compile every closed producer/demand pair, including nested additive
formals. The plan does not read a cast table or enumerate candidates. -/
def compile (s : MonoTy) (d : Demand) : Plan :=
  compileAt (mass s+mass d+1) s d

theorem exact_in_table (c : CastTable) (s : MonoTy) (d : Demand) :
    Holds c (compile s d) ↔ Accepts c s d :=
  compile_depth_exact _ _ _ _ (Nat.lt_succ_self _)

/-- Returning none is an actual universal obstruction; otherwise the
listed relation is itself a witnessing and least cast table. -/
theorem no_plan_iff (s : MonoTy) (d : Demand) :
    compile s d = none ↔ ∀ c : CastTable, ¬ Accepts c s d := by
  constructor
  · intro shape c fits
    have h := (exact_in_table c s d).mpr fits
    rw [shape] at h
    exact h
  · intro fails
    cases list : compile s d with
    | none => rfl
    | some edges =>
      exact False.elim (fails (fun a b => (a,b) ∈ edges)
        ((exact_in_table _ _ _).mp (by
          rw [list]; rintro ⟨a,b⟩ m; exact m)))

private def sameEdge (a b : Head × Head) : Bool :=
  sameHead a.1 b.1 && sameHead a.2 b.2

private theorem same_edge_exact (a b : Head × Head) :
    sameEdge a b = true ↔ a=b := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  simp [sameEdge,same_head_exact]

private theorem member_test (edges : List (Head × Head)) (e : Head × Head) :
    edges.any (sameEdge e) = true ↔ e ∈ edges := by
  simp only [List.any_eq_true,same_edge_exact]
  constructor
  · rintro ⟨_,seen,rfl⟩
    exact seen
  · intro seen
    exact ⟨_,seen,rfl⟩

/-- A single finite membership comparison tests implication across *all*
tables. If the premise has a plan, its own edge relation is the smallest
table making it true. The direction of the arguments is logical implication. -/
def implies : Plan → Plan → Bool
  | none,_ => true
  | some _,none => false
  | some premise,some conclusion =>
    conclusion.all (fun e => premise.any (sameEdge e))

theorem implies_exact (premise conclusion : Plan) :
    implies premise conclusion = true ↔
      ∀ c : CastTable, Holds c premise → Holds c conclusion := by
  cases premise with
  | none =>
    simp [implies,Holds]
  | some p =>
    cases conclusion with
    | none =>
      refine ⟨fun no => False.elim (Bool.false_ne_true no),fun h => ?_⟩
      exact False.elim (h (fun a b => (a,b) ∈ p) (fun ⟨_,_⟩ found => found))
    | some q =>
      simp only [implies,List.all_eq_true,member_test]
      constructor
      · intro included table seen e listed
        exact seen e (included e listed)
      · intro transfer e listed
        exact transfer (fun a b => (a,b) ∈ p) (fun ⟨_,_⟩ present => present) e listed

theorem subtype_via_plans (source target : MonoTy) :
    Subtype source target ↔
      ∀ d : Demand, implies (compile target d) (compile source d) = true := by
  constructor
  · intro sub d
    apply (implies_exact _ _).mpr
    intro c plan
    exact (exact_in_table _ _ _).mpr (sub c d ((exact_in_table _ _ _).mp plan))
  · intro all c d haveTarget
    exact (exact_in_table _ _ _).mp
      ((implies_exact _ _).mp (all d) c ((exact_in_table _ _ _).mpr haveTarget))

/-- Applying the call-argument normalization to a rigid type changes
neither of its cast observations. This says nothing corresponding about
an arbitrary producer whose original form contains additions. -/
theorem rigid_normalize_cast (r : ClosedCallDomain) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k ((ClosedCallDomain.normalize (r.ty .producer)).ty .producer) ↔
      q.holdsAt c k (r.ty .producer) := by
  constructor
  · exact ClosedCallDomain.transport_at (r.ty .producer) (r.ty .producer) k (fun _ h => h) c q
  · exact rigid_transport_at _ r k (fun obs h => (ClosedCallDomain.normalize_observations _ k obs).mp h) c q

private def Satisfies (c : CastTable) (p : MonoTy) (pieces : List EndpointShape) : Prop :=
  ∀ r ∈ pieces, Accepts c p (r.ty .demand)

private theorem satisfies_union (c : CastTable) (l r : MonoTy) (pieces : List EndpointShape) :
    Satisfies c (.union l r) pieces ↔ Satisfies c l pieces ∧ Satisfies c r pieces := by
  simp [Satisfies,Order.accepts_union_iff,forall_and]

private def arrowPieces (arg : EndpointShape) (pieces : List EndpointShape) : List EndpointShape :=
  .arrow arg .any :: pieces.map (EndpointShape.arrow arg)

private theorem arrow_retention (c : CastTable) (a : Demand) (b : MonoTy)
    (arg out : EndpointShape) :
    Accepts c (.arrow a b) ((EndpointShape.arrow arg out).ty .demand) ↔
      Accepts c (arg.ty .producer) a ∧ Accepts c b (out.ty .demand) := by
  change Accepts c (.arrow a b) (.arrow (arg.ty .producer) (out.ty .demand)) ↔ _
  rw [accepts_cast_arrow_iff]
  constructor
  · rintro ⟨input,result⟩
    exact ⟨fun k q asked => (rigid_normalize_cast arg c k q).mp (input k q asked),result⟩
  · rintro ⟨input,result⟩
    exact ⟨fun k q asked => (rigid_normalize_cast arg c k q).mpr (input k q asked),result⟩

private theorem factor_arrow (c : CastTable) (s arg : MonoTy) (out : Demand)
    (pieces : List EndpointShape)
    (output : ∀ p, Accepts c p out ↔ Satisfies c p pieces) :
    Accepts c s (.arrow arg out) ↔ Satisfies c s (arrowPieces (normalizeDomain arg) pieces) := by
  have compare : ∀ fuel (s : MonoTy), GroundCheck.nodeCount s < fuel →
      (Accepts c s (.arrow arg out) ↔ Satisfies c s (arrowPieces (normalizeDomain arg) pieces)) := by
    intro fuel
    induction fuel with
    | zero => intro s impossible; omega
    | succ fuel ih =>
      intro s small
      cases s with
      | param name => exact nomatch name
      | never => exact ⟨fun _ _ _ => Order.never_accepts_all_demands _ _,fun _ => Order.never_accepts_all_demands _ _⟩
      | union l r =>
        simp only [GroundCheck.nodeCount] at small
        rw [Order.accepts_union_iff,satisfies_union,ih l (by omega),ih r (by omega)]
      | arrow a b =>
        apply Iff.trans (accepts_cast_arrow_iff c a b arg out)
        rw [output b]
        constructor
        · rintro ⟨input,result⟩ r mem
          rcases List.mem_cons.mp mem with hit | tail
          · subst r
            exact (arrow_retention _ _ _ _ _).mpr ⟨input,FunctionOrder.acceptsAny _ _⟩
          · obtain ⟨d,used,rfl⟩ := List.mem_map.mp tail
            exact (arrow_retention _ _ _ _ _).mpr ⟨input,result d used⟩
        · intro all
          refine ⟨((arrow_retention _ _ _ _ _).mp (all _ List.mem_cons_self)).1,?_⟩
          intro r used
          exact ((arrow_retention _ _ _ _ _).mp
            (all _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,used,rfl⟩)))).2
      | _ =>
        constructor
        · intro h
          have impossible := h 0 (.call .never .trivial)
            ⟨True.intro,CastExtension.triv CastTable.empty 0 out⟩
          cases impossible
        · intro h
          have impossible := h _ List.mem_cons_self 0 (.call .never .trivial) ⟨True.intro,True.intro⟩
          cases impossible
  exact compare (GroundCheck.nodeCount s+1) s (Nat.lt_succ_self _)

private def oneField (l : Nat) (r : EndpointShape) : EndpointShape := .recordField l r .emptyRecord

private def atLabel (recur : Demand → List EndpointShape) (d : RecordTy Empty .demand) (l : Nat) :
    List EndpointShape :=
  match CastExtension.fieldAt d l with
  | none => []
  | some v => (recur v).map (oneField l)

private def recordPieces (recur : Demand → List EndpointShape) (d : RecordTy Empty .demand) :
    List EndpointShape :=
  .emptyRecord :: (GroundCheck.labels d).flatMap (atLabel recur d)

private theorem one_field_iff (c : CastTable) (s : RecordTy Empty .producer) (l : Nat) (r : EndpointShape) :
    Accepts c (.record s) ((oneField l r).ty .demand) ↔
      ∃ p, CastExtension.fieldAt s l = some p ∧ Accepts c p (r.ty .demand) := by
  change Accepts c (.record s) (.record (.cons l (r.ty .demand) .nil)) ↔ _
  rw [cast_record_iff]
  constructor
  · intro h
    exact h l _ (by simp [CastExtension.fieldAt])
  · rintro ⟨p,located,seen⟩ f need read
    by_cases actual : l=f
    · subst f
      simp [CastExtension.fieldAt] at read
      subst need
      exact ⟨p,located,seen⟩
    · simp [CastExtension.fieldAt,actual] at read

private theorem factor_record (c : CastTable) (s : MonoTy) (d : RecordTy Empty .demand)
    (recur : Demand → List EndpointShape)
    (parts : ∀ l v, CastExtension.fieldAt d l = some v →
      (∃ piece, piece ∈ recur v) ∧
        ∀ p, Accepts c p v ↔ Satisfies c p (recur v)) :
    Accepts c s (.record d) ↔ Satisfies c s (recordPieces recur d) := by
  have compare : ∀ fuel (s : MonoTy), GroundCheck.nodeCount s < fuel →
      (Accepts c s (.record d) ↔ Satisfies c s (recordPieces recur d)) := by
    intro fuel
    induction fuel with
    | zero => intro s impossible; omega
    | succ fuel ih =>
      intro s small
      cases s with
      | param name => exact nomatch name
      | never => exact ⟨fun _ _ _ => Order.never_accepts_all_demands _ _,fun _ => Order.never_accepts_all_demands _ _⟩
      | union l r =>
        simp only [GroundCheck.nodeCount] at small
        rw [Order.accepts_union_iff,satisfies_union,ih l (by omega),ih r (by omega)]
      | record fs =>
        rw [cast_record_iff]
        constructor
        · intro all sh member
          rcases List.mem_cons.mp member with early | late
          · subst sh
            apply (cast_record_iff _ _ .nil).mpr
            intro f need impossible
            simp [CastExtension.fieldAt] at impossible
          · obtain ⟨l,_,listed⟩ := List.mem_flatMap.mp late
            cases get : CastExtension.fieldAt d l with
            | none => simp [atLabel,get] at listed
            | some v =>
              rw [atLabel,get] at listed
              obtain ⟨r,part,rfl⟩ := List.mem_map.mp listed
              obtain ⟨a,loc,valid⟩ := all l v get
              exact (one_field_iff _ _ _ _).mpr ⟨a,loc,((parts l v get).2 a).mp valid r part⟩
        · intro all l v found
          obtain ⟨⟨w,written⟩,exactParts⟩ := parts l v found
          have test (r : EndpointShape) (hit : r ∈ recur v) :
              ∃ p, CastExtension.fieldAt fs l = some p ∧ Accepts c p (r.ty .demand) := by
            apply (one_field_iff _ _ _ _).mp
            apply all
            apply List.mem_cons_of_mem
            apply List.mem_flatMap.mpr
            refine ⟨l,GroundCheck.foundLabel d l v found,?_⟩
            rw [atLabel,found]
            exact List.mem_map.mpr ⟨r,hit,rfl⟩
          obtain ⟨p,read,_⟩ := test w written
          refine ⟨p,read,(exactParts p).mpr ?_⟩
          intro r hit
          obtain ⟨again,loc,valid⟩ := test r hit
          rw [read] at loc
          cases loc
          exact valid
      | _ =>
        constructor
        · intro h
          have no := h 0 .records True.intro
          cases no
        · intro h
          have no := h _ List.mem_cons_self 0 .records True.intro
          cases no
  exact compare (GroundCheck.nodeCount s+1) s (Nat.lt_succ_self _)

/-- Every written demand is equivalent, for every cast table and
source producer, to a finite nonempty conjunction of rigid demand
tests. A record marker is retained even when the row has no fields. -/
private def piecesAt : Nat → Demand → List EndpointShape
  | 0,_ => [.never]
  | k+1,d =>
    match d with
    | .param i => nomatch i
    | .any => [.any]
    | .never => [.never]
    | .int => [.int]
    | .bool => [.bool]
    | .unit => [.unit]
    | .nominal f => [.nominal f]
    | .inter a b => piecesAt k a ++ piecesAt k b
    | .record fields => recordPieces (piecesAt k) fields
    | .arrow d r => arrowPieces (normalizeDomain d) (piecesAt k r)

private theorem pieces_nonempty (k : Nat) (d : Demand) :
    ∃ piece, piece ∈ piecesAt k d := by
  induction k generalizing d with
  | zero => exact ⟨.never,List.mem_cons_self⟩
  | succ k ih =>
    cases d with
    | param i => exact nomatch i
    | inter a b =>
      obtain ⟨p,got⟩ := ih a
      exact ⟨p,List.mem_append_left _ got⟩
    | _ => exact ⟨_,List.mem_cons_self⟩

private theorem satisfies_single (c : CastTable) (p : MonoTy) (r : EndpointShape) :
    Satisfies c p [r] ↔ Accepts c p (r.ty .demand) := by
  simp [Satisfies]

private theorem basis_depth_exact (c : CastTable) (k : Nat) (d : Demand)
    (small : GroundCheck.nodeCount d < k) (p : MonoTy) :
    Accepts c p d ↔ Satisfies c p (piecesAt k d) := by
  induction k generalizing d p with
  | zero => omega
  | succ k ih =>
    cases d with
    | param i => exact nomatch i
    | inter a b =>
      simp only [GroundCheck.nodeCount] at small
      simp only [Order.accepts_inter_iff,piecesAt,Satisfies,List.forall_mem_append]
      exact and_congr (ih a (by omega) p) (ih b (by omega) p)
    | arrow a b =>
      simp only [GroundCheck.nodeCount] at small
      exact factor_arrow c p a b (piecesAt k b) (fun want => ih b (by omega) want)
    | record row =>
      apply factor_record
      intro l v found
      have below := GroundCheck.fieldNodeCount row l v found
      simp only [GroundCheck.nodeCount] at small
      exact ⟨pieces_nonempty k v,fun p => ih v (by omega) p⟩
    | int => exact (satisfies_single c p .int).symm
    | bool => exact (satisfies_single c p .bool).symm
    | unit => exact (satisfies_single c p .unit).symm
    | any => exact (satisfies_single c p .any).symm
    | never => exact (satisfies_single c p .never).symm
    | nominal f => exact (satisfies_single c p (.nominal f)).symm

def basis (d : Demand) : List ClosedCallDomain :=
  piecesAt (GroundCheck.nodeCount d+1) d

theorem basis_exact (c : CastTable) (p : MonoTy) (d : Demand) :
    Accepts c p d ↔ ∀ r ∈ basis d, Accepts c p (r.ty .demand) :=
  basis_depth_exact c _ d (Nat.lt_succ_self _) p

/-- A counterexample to the frozen subtyping relation needs only one
additive-free demand and the finite minimal table compiled for the target.
This characterization still quantifies over arbitrary rigid demands. -/
theorem subtype_via_rigid_plans (source target : MonoTy) :
    Subtype source target ↔ ∀ d : ClosedCallDomain,
      implies (compile target (d.ty .demand)) (compile source (d.ty .demand)) = true := by
  constructor
  · intro sub d
    exact (subtype_via_plans source target).mp sub (d.ty .demand)
  · intro test c d all
    apply (basis_exact c source d).mpr
    intro r selected
    have passed := (basis_exact c target d).mp all r selected
    apply (exact_in_table c source (r.ty .demand)).mp
    apply (implies_exact _ _).mp (test r) c
    exact (exact_in_table c target (r.ty .demand)).mpr passed

/-- The only cast tests needed by an implication between finite plans:
either permit every direct conversion, or allExcept one directed pair. -/
def allExcept (hole : Option (Head × Head)) : CastTable :=
  match hole with
  | none => fun _ _ => True
  | some e => fun a b => (a,b) ≠ e

theorem implies_one_hole_iff (p q : Plan) :
    implies p q = true ↔ ∀ hole, Holds (allExcept hole) p → Holds (allExcept hole) q := by
  constructor
  · intro ordered hole
    exact (implies_exact p q).mp ordered (allExcept hole)
  · intro entails
    cases p with
    | none => rfl
    | some prem =>
      cases q with
      | none =>
        exact False.elim (entails none (fun _ _ => True.intro))
      | some out =>
        apply List.all_eq_true.mpr
        rintro ⟨a,b⟩ used
        let e := (a,b)
        apply (member_test prem e).mpr
        cases seen : prem.any (sameEdge e) with
        | true => exact (member_test prem e).mp seen
        | false =>
          exfalso
          have missing : e ∉ prem := fun h => Bool.false_ne_true
            (seen ▸ (member_test prem e).mpr h)
          have pass : Holds (allExcept (some e)) (some prem) := by
            rintro ⟨s,t⟩ member same
            exact missing (same ▸ member)
          have fail := entails (some e) pass e used
          exact fail rfl

theorem subtype_rigid_one_hole (source target : MonoTy) :
    Subtype source target ↔ ∀ (d : ClosedCallDomain) (hole : Option (Head × Head)),
      Accepts (allExcept hole) target (d.ty .demand) → Accepts (allExcept hole) source (d.ty .demand) := by
  rw [subtype_via_rigid_plans]
  constructor
  · intro sub d hole accepted
    exact (exact_in_table _ _ _).mp
      ((implies_one_hole_iff _ _).mp (sub d) hole ((exact_in_table _ _ _).mpr accepted))
  · intro passes d
    apply (implies_one_hole_iff _ _).mpr
    intro hole accepted
    exact (exact_in_table _ _ _).mpr (passes d hole ((exact_in_table _ _ _).mp accepted))

/-- Remove arbitrary types from the *written* argument of a domain
comparison: each rigid argument uses two finite plans, with no cast table
enumeration. The quantifier over rigid arguments is still essential here. -/
theorem domain_via_rigid_plans (source target : Demand) :
    ArrowOrderExact.DomainOrder source target ↔ ∀ a : ClosedCallDomain,
      implies (compile (a.ty .producer) target) (compile (a.ty .producer) source) = true := by
  constructor
  · intro order a
    apply (implies_exact _ _).mpr
    intro c accepted
    have input : Accepts c (a.ty .producer) target := (exact_in_table _ _ _).mp accepted
    have targetArrow : Accepts c (.arrow target .unit) (.arrow (a.ty .producer) .any) :=
      (arrow_retention c target .unit a .any).mpr ⟨input,FunctionOrder.acceptsAny _ _⟩
    have sourceArrow := order c (a.ty .producer) targetArrow
    exact (exact_in_table _ _ _).mpr ((arrow_retention c source .unit a .any).mp sourceArrow).1
  · intro order c argument targetArrow
    have input := ((accepts_cast_arrow_iff c target .unit argument .any).mp targetArrow).1
    let a := ClosedCallDomain.normalize argument
    have plans := (implies_exact _ _).mp (order a) c ((exact_in_table c _ _).mpr input)
    exact (accepts_cast_arrow_iff _ _ _ _ _).mpr
      ⟨(exact_in_table c _ _).mp plans,FunctionOrder.acceptsAny _ _⟩

private theorem lookup_row_all (p : Polarity) (r : EndpointShape) (l : Nat) :
    CastExtension.fieldAt (r.row p) l = (r.lookup l).map (EndpointShape.ty p) := by
  induction r with
  | recordField l' v rest hV hR =>
    simp only [EndpointShape.row,CastExtension.fieldAt,EndpointShape.lookup]
    split <;> simp_all
  | _ => rfl

private theorem accepts_neither (c : CastTable) {p q : MonoTy} {d e : Demand} (t : Probe)
    (wantD : t.holdsAt CastTable.empty 0 d) (wantE : t.holdsAt CastTable.empty 0 e)
    (missP : ¬ t.holdsAt c 0 p) (missQ : ¬ t.holdsAt c 0 q) :
    Accepts c p d ↔ Accepts c q e :=
  ⟨fun h => False.elim (missP (h 0 t wantD)), fun h => False.elim (missQ (h 0 t wantE))⟩

private theorem mass_positive {p : Polarity} (t : Ty Empty p) : 0 < mass t := by
  cases t
  case record r => cases r <;> simp only [mass,rowMass] <;> omega
  all_goals simp only [mass] <;> omega

def comparisonDepth (p q : MonoTy) : Nat := max (mass p) (mass q)

private def Below (cut : Nat) (names : List Nat) : Prop :=
  ∀ name ∈ names, name < cut

@[simp] private theorem below_append (cut : Nat) (a b : List Nat) :
    Below cut (a++b) ↔ Below cut a ∧ Below cut b := by
  unfold Below
  rw [List.forall_mem_append]

@[simp] private theorem below_cons (cut head : Nat) (b : List Nat) :
    Below cut (head::b) ↔ head<cut ∧ Below cut b := by simp [Below]

private def Within (cut : Nat) : EndpointShape → Prop
  | .nominal l => l < cut
  | .arrow a b => Within cut a ∧ Within cut b
  | .recordField l v r => l < cut ∧ Within cut v ∧ Within cut r
  | _ => True

private theorem within_read {cut : Nat} (r : EndpointShape) (l : Nat) (u : EndpointShape)
    (safe : Within cut r) (found : r.lookup l = some u) : l < cut ∧ Within cut u := by
  induction r with
  | recordField key value rest _ ih =>
    by_cases here : key=l
    · subst l
      have equal : value = u := by simpa [EndpointShape.lookup] using found
      subst u
      exact ⟨safe.1,safe.2.1⟩
    · exact ih safe.2.2 (by simpa [EndpointShape.lookup,here] using found)
  | _ => cases found

private theorem within_erase {cut : Nat} (r : EndpointShape) (label : Nat)
    (safe : Within cut r) : Within cut (r.eraseField label) := by
  induction r with
  | recordField l v r _ tail =>
    by_cases same : l=label
    · simpa only [EndpointShape.eraseField,ite_eq_left same] using tail safe.2.2
    · rw [EndpointShape.eraseField,ite_eq_right same]
      exact ⟨safe.1,safe.2.1,tail safe.2.2⟩
  | _ => exact safe

set_option maxHeartbeats 900000 in
private theorem within_combined (cut : Nat) (a : EndpointShape) :
    ∀ b, Within cut a → Within cut b →
      Within cut (a.intersect b) ∧ Within cut (a.conjoin b) ∧
      Within cut (a.intersectRow b) ∧ Within cut (a.conjoinRow b) := by
  induction a with
  | recordField key value rest valueIH restIH =>
    intro b hA hB
    obtain ⟨label,height,tail⟩ := hA
    have keepTail := restIH (b.eraseField key) tail (within_erase b key hB)
    have bothRows : Within cut ((EndpointShape.recordField key value rest).intersectRow b) ∧
        Within cut ((EndpointShape.recordField key value rest).conjoinRow b) := by
      cases found : b.lookup key with
      | none =>
        exact ⟨by simpa only [EndpointShape.intersectRow,found,Option.map_none,addCommon] using keepTail.2.2.1,
          by simpa only [EndpointShape.conjoinRow,found,Option.map_none,Option.getD_none] using
            (show Within cut (.recordField key value (rest.conjoinRow (b.eraseField key))) from
              ⟨label,height,keepTail.2.2.2⟩)⟩
      | some other =>
        have merged := valueIH other height (within_read b key other hB found).2
        constructor
        · simp only [EndpointShape.intersectRow,found,Option.map_some,addCommon]
          exact ⟨label,merged.1,keepTail.2.2.1⟩
        · simp only [EndpointShape.conjoinRow,found,Option.map_some,Option.getD_some]
          exact ⟨label,merged.2.1,keepTail.2.2.2⟩
    by_cases rows : b.recordHead = true
    · rw [intersect_rows _ _ rfl rows,conjoin_rows _ _ rfl rows]
      exact ⟨bothRows.1,bothRows.2,bothRows⟩
    · exact ⟨by cases b <;> simp_all [EndpointShape.intersect,EndpointShape.recordHead,Within],
        by cases b <;> simp_all [EndpointShape.conjoin,EndpointShape.recordHead,Within],bothRows⟩
  | arrow a b ia ib =>
    intro x left right
    cases x with
    | arrow c d =>
      have one := ia c left.1 right.1
      have two := ib d left.2 right.2
      exact ⟨⟨one.2.1,two.1⟩,⟨one.1,two.2.1⟩,True.intro,right⟩
    | _ =>
      clear ia ib
      cases a <;> simp_all [Within,EndpointShape.intersect,EndpointShape.conjoin,
        EndpointShape.intersectRow,EndpointShape.conjoinRow]
  | _ =>
    intro b left right
    cases b <;> simp_all [Within,EndpointShape.intersect,EndpointShape.conjoin,EndpointShape.intersectRow,
      EndpointShape.conjoinRow,EndpointShape.recordHead,beq_iff_eq] <;>
      try (split <;> simp_all [Within])

private theorem normalize_within (cut : Nat) {p : Polarity} (t : Ty Empty p)
    (bound : Below cut (TypeRelabel.names t)) : Within cut (normalizeDomain t) := by
  revert bound
  apply Ty.rec
    (motive_1 := fun _ t => Below cut (TypeRelabel.names t) → Within cut (normalizeDomain t))
    (motive_2 := fun _ r => Below cut (TypeRelabel.rowNames r) → Within cut (normalizeDomainRow r)) (t := t)
  case param => intro _ i; exact nomatch i
  case nominal =>
    intro p f safe
    exact safe f List.mem_cons_self
  case arrow =>
    intro p a b ha hb safe
    obtain ⟨one,two⟩ := (below_append _ _ _).mp safe
    exact ⟨ha one,hb two⟩
  case union =>
    intro a b ha hb safe
    obtain ⟨one,two⟩ := (below_append _ _ _).mp safe
    exact (within_combined cut _ _ (ha one) (hb two)).1
  case inter =>
    intro a b ha hb safe
    obtain ⟨one,two⟩ := (below_append _ _ _).mp safe
    exact (within_combined cut _ _ (ha one) (hb two)).2.1
  case record =>
    intro p r ih h
    exact ih h
  case cons =>
    intro p label v r iv ir bounded
    have safe : label < cut ∧ Below cut (TypeRelabel.names v) ∧ Below cut (TypeRelabel.rowNames r) := by
      simpa only [TypeRelabel.rowNames,below_cons,below_append] using bounded
    exact ⟨safe.1,iv safe.2.1,ir safe.2.2⟩
  all_goals intros; exact True.intro

private theorem read_names_within (cut : Nat) (r : EndpointShape) (safe : Within cut r) :
    (∀ p, Below cut (TypeRelabel.names (r.ty (α := Empty) p))) ∧
    (∀ p, Below cut (TypeRelabel.rowNames (r.row (α := Empty) p))) := by
  induction r with
  | nominal f =>
    exact ⟨fun p => (below_cons _ _ _).mpr ⟨safe,by simp [Below]⟩,by intro p; simp [Below,EndpointShape.row,TypeRelabel.rowNames]⟩
  | arrow a b ha hb =>
    refine ⟨?_,?_⟩
    · intro p
      cases p
      · exact (below_append _ _ _).mpr ⟨(ha safe.1).1 .demand,(hb safe.2).1 .producer⟩
      · exact (below_append _ _ _).mpr ⟨(ha safe.1).1 .producer,(hb safe.2).1 .demand⟩
    · intro p
      simp [Below,EndpointShape.row,TypeRelabel.rowNames]
  | recordField name val tail iv ir =>
    have bound (p : Polarity) : Below cut (name::(TypeRelabel.names (val.ty (α:=Empty) p)++
        TypeRelabel.rowNames (tail.row (α:=Empty) p))) :=
      (below_cons _ _ _).mpr ⟨safe.1,(below_append _ _ _).mpr ⟨(iv safe.2.1).1 p,(ir safe.2.2).2 p⟩⟩
    exact ⟨fun p => bound p,fun p => bound p⟩
  | _ => exact ⟨by intro p; simp [Below,EndpointShape.ty,TypeRelabel.names,TypeRelabel.rowNames],
      by intro p; simp [Below,EndpointShape.row,TypeRelabel.rowNames]⟩

private theorem normalize_names_below (cut : Nat) (p : MonoTy)
    (before : Below cut (TypeRelabel.names p)) :
    Below cut (TypeRelabel.names ((ClosedCallDomain.normalize p).ty .producer)) :=
  (read_names_within cut _ (normalize_within cut p before)).1 .producer

private theorem field_names_below {cut : Nat} {p : Polarity} (r : RecordTy Empty p)
    (safe : Below cut (TypeRelabel.rowNames r)) {l : Nat} {v : Ty Empty p}
    (read : CastExtension.fieldAt r l = some v) : l<cut ∧ Below cut (TypeRelabel.names v) := by
  revert safe l v
  apply RecordTy.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun p r => Below cut (TypeRelabel.rowNames r) →
      ∀ l (v : Ty Empty p), CastExtension.fieldAt r l = some v → l<cut ∧ Below cut (TypeRelabel.names v))
    (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro p _ _ _ absurd; cases absurd
  case cons =>
    intro p key val rest _ ih safe l v located
    have bound : key<cut ∧ Below cut (TypeRelabel.names val) ∧ Below cut (TypeRelabel.rowNames rest) := by
      simpa only [TypeRelabel.rowNames,below_cons,below_append] using safe
    by_cases same : key=l
    · subst l
      have equal : val=v := by simpa [CastExtension.fieldAt] using located
      subst v
      exact ⟨bound.1,bound.2.1⟩
    · exact ih bound.2.2 l v (by simpa [CastExtension.fieldAt,same] using located)

private def outside (cut : Nat) : EndpointShape → Bool
  | .recordField l _ r => decide (cut ≤ l) || outside cut r
  | _ => false

private theorem outside_exact (cut : Nat) (r : EndpointShape) :
    outside cut r = true ↔ ∃ l u, cut ≤ l ∧ r.lookup l = some u := by
  induction r with
  | recordField k v rs _ ih =>
    constructor
    · intro flag
      rcases Bool.or_eq_true_iff.mp flag with here | there
      · exact ⟨k,v,of_decide_eq_true here,by simp [EndpointShape.lookup]⟩
      · obtain ⟨label,u,larger,read⟩ := ih.mp there
        by_cases same : k=label
        · exact ⟨label,v,larger,by simp [EndpointShape.lookup,same]⟩
        · exact ⟨label,u,larger,by simp [EndpointShape.lookup,same,read]⟩
    · rintro ⟨label,u,big,read⟩
      apply Bool.or_eq_true_iff.mpr
      by_cases same : k=label
      · subst label
        exact .inl (decide_eq_true big)
      · exact .inr (ih.mpr ⟨label,u,big,by simpa [EndpointShape.lookup,same] using read⟩)
  | _ => simp [outside,EndpointShape.lookup]

private def frameRow (get : Nat → Option EndpointShape) : List Nat → EndpointShape
  | [] => .emptyRecord
  | key::rest => addCommon key (get key) (frameRow get rest)

private theorem frame_row (get : Nat → Option EndpointShape) (keys : List Nat) :
    (frameRow get keys).recordHead = true := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    cases found : get key with
    | none => exact (by simpa only [frameRow,found,addCommon] using ih)
    | some v => simp [frameRow,found,addCommon,EndpointShape.recordHead]

private theorem frame_lookup (get : Nat → Option EndpointShape) (keys : List Nat) (label : Nat) :
    (frameRow get keys).lookup label = if label ∈ keys then get label else none := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    by_cases same : key=label
    · subst key
      cases found : get label with
      | none => simp [frameRow,addCommon,found,ih]
      | some v => simp [frameRow,addCommon,found,EndpointShape.lookup]
    · cases value : get key <;>
        simp [frameRow,addCommon,EndpointShape.lookup,same,Ne.symm same,value,ih]

private def frameChoice (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape) (label : Nat) :
    Option EndpointShape :=
  if label < cut then (r.lookup label).map f
  else if (label == cut) && outside cut r then some .any else none

private def reframe (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape) : EndpointShape :=
  frameRow (frameChoice cut f r) (List.range (cut+1))

private theorem reframe_small (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape)
    {l : Nat} (h : l < cut) :
    (reframe cut f r).lookup l = (r.lookup l).map f := by
  have top : l < cut+1 := by omega
  simp [reframe,frame_lookup,frameChoice,h,top]

private theorem reframe_marker (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape) :
    (reframe cut f r).lookup cut = if outside cut r then some .any else none := by
  simp [reframe,frame_lookup,frameChoice]

private theorem reframe_no_outside (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape)
    (no : outside cut r = false) {l : Nat} {v : EndpointShape}
    (found : (reframe cut f r).lookup l = some v) : l < cut := by
  by_cases bigger : l < cut
  · exact bigger
  have absent : (reframe cut f r).lookup l = none := by
    simp [reframe,frame_lookup,frameChoice,bigger,no]
  rw [absent] at found
  cases found

private theorem no_outside_found (cut : Nat) (r : EndpointShape) (no : outside cut r = false)
    {l : Nat} {v : EndpointShape} (found : r.lookup l = some v) : l<cut := by
  by_cases big : l < cut
  · exact big
  have actual : outside cut r = true := (outside_exact cut r).mpr ⟨l,v,by omega,found⟩
  rw [no] at actual
  cases actual

private theorem reframe_is_record (cut : Nat) (f : EndpointShape → EndpointShape) (r : EndpointShape) :
    (reframe cut f r).recordHead = true := frame_row _ _

private theorem all_record_shape_eq (r : EndpointShape) (p : Polarity) (seen : r.recordHead = true) :
    r.ty (α:=Empty) p = .record (r.row p) := by
  cases r <;> first | rfl | contradiction

@[simp] private theorem reframed_ty (cut : Nat) (f : EndpointShape → EndpointShape)
    (r : EndpointShape) (p : Polarity) :
    (reframe cut f r).ty (α:=Empty) p = .record ((reframe cut f r).row p) :=
  all_record_shape_eq _ _ (reframe_is_record cut f r)

private theorem field_small_reframe (cut : Nat) (f : EndpointShape → EndpointShape)
    (r : EndpointShape) (p : Polarity) {l : Nat} (inside : l < cut) :
    CastExtension.fieldAt ((reframe cut f r).row p) l =
      (r.lookup l).map (fun v => (f v).ty p) := by
  rw [lookup_row_all,reframe_small _ _ _ inside,Option.map_map]
  rfl

private def pruneShape (cut : Nat) : Nat → EndpointShape → EndpointShape
  | 0,_ => .any
  | k+1,r =>
    match r with
    | .arrow a b => .arrow (pruneShape cut k a) (pruneShape cut k b)
    | .recordField l value rest => reframe cut (pruneShape cut k) (.recordField l value rest)
    | _ => r

private theorem reframe_left (c : CastTable) (cut : Nat) (map : EndpointShape → EndpointShape)
    (r : EndpointShape) (seen : r.recordHead = true)
    (d : RecordTy Empty .demand)
    (known : Below cut (TypeRelabel.rowNames d))
    (recurse : ∀ l v, CastExtension.fieldAt d l = some v → ∀ u : EndpointShape,
      (Accepts c ((map u).ty .producer) v ↔ Accepts c (u.ty .producer) v)) :
    Accepts c ((reframe cut map r).ty .producer) (.record d) ↔ Accepts c (r.ty .producer) (.record d) := by
  rw [all_record_shape_eq _ _ (reframe_is_record cut map r),all_record_shape_eq _ _ seen,
    cast_record_iff,cast_record_iff]
  unfold FieldChecks
  constructor <;> intro table l v read
  · have inside := (field_names_below d known read).1
    obtain ⟨x,loc,pass⟩ := table l v read
    rw [field_small_reframe cut map r .producer inside] at loc
    cases got : r.lookup l with
    | none => simp [got] at loc
    | some u =>
      simp [got] at loc
      subst x
      exact ⟨u.ty .producer,by rw [lookup_row_all,got]; rfl,(recurse l v read u).mp pass⟩
  · have inside := (field_names_below d known read).1
    obtain ⟨x,loc,pass⟩ := table l v read
    rw [lookup_row_all] at loc
    cases got : r.lookup l with
    | none => simp [got] at loc
    | some u =>
      simp [got] at loc
      subst x
      exact ⟨(map u).ty .producer,by rw [field_small_reframe cut map r .producer inside,got]; rfl,
        (recurse l v read u).mpr pass⟩

private theorem reframe_right (c : CastTable) (cut : Nat) (map : EndpointShape → EndpointShape)
    (r : EndpointShape) (seen : r.recordHead = true)
    (s : RecordTy Empty .producer)
    (known : Below cut (TypeRelabel.rowNames s))
    (recurse : ∀ l v, CastExtension.fieldAt s l = some v → ∀ u : EndpointShape,
      (Accepts c v ((map u).ty .demand) ↔ Accepts c v (u.ty .demand))) :
    Accepts c (.record s) ((reframe cut map r).ty .demand) ↔ Accepts c (.record s) (r.ty .demand) := by
  rw [all_record_shape_eq _ _ (reframe_is_record cut map r),all_record_shape_eq _ _ seen,
    cast_record_iff,cast_record_iff]
  cases h : outside cut r with
  | true =>
    obtain ⟨key,u,large,old⟩ := (outside_exact cut r).mp h
    have new : CastExtension.fieldAt ((reframe cut map r).row .demand) cut = some .any := by
      rw [lookup_row_all,reframe_marker,h]
      rfl
    have prior : CastExtension.fieldAt (r.row .demand) key = some (u.ty .demand) := by
      rw [lookup_row_all,old]
      rfl
    constructor
    · intro accepted
      obtain ⟨got,visible,_⟩ := accepted cut _ new
      have contra := (field_names_below s known visible).1
      exact False.elim (Nat.lt_irrefl _ contra)
    · intro accepted
      obtain ⟨got,visible,_⟩ := accepted key _ prior
      have contra := (field_names_below s known visible).1
      omega
  | false =>
    constructor <;> intro accepted label wanted lookup
    · rw [lookup_row_all] at lookup
      cases old : r.lookup label with
      | none => simp [old] at lookup
      | some u =>
        simp [old] at lookup
        subst wanted
        have inside := no_outside_found cut r h old
        obtain ⟨got,read,pass⟩ := accepted label ((map u).ty .demand) (by
          rw [field_small_reframe cut map r .demand inside,old]; rfl)
        exact ⟨got,read,(recurse label got read u).mp pass⟩
    · rw [lookup_row_all] at lookup
      cases new : (reframe cut map r).lookup label with
      | none => simp [new] at lookup
      | some z =>
        simp [new] at lookup
        subst wanted
        have inside := reframe_no_outside cut map r h new
        rw [reframe_small cut map r inside] at new
        cases prior : r.lookup label with
        | none => simp [prior] at new
        | some u =>
          simp [prior] at new
          subst z
          obtain ⟨got,read,pass⟩ := accepted label (u.ty .demand) (by rw [lookup_row_all,prior]; rfl)
          exact ⟨got,read,(recurse label got read u).mpr pass⟩

set_option linter.unusedSimpArgs false in
/-- Closure under finite record apertures and finite comparison depth,
simultaneously in both directions of a contravariant boundary. -/
private theorem prune_in_comparisons (c : CastTable) (cut n : Nat) :
    (∀ d : Demand, mass d ≤ n → Below cut (TypeRelabel.names d) → ∀ r : EndpointShape,
      (Accepts c ((pruneShape cut n r).ty .producer) d ↔ Accepts c (r.ty .producer) d)) ∧
    (∀ s : MonoTy, mass s ≤ n → Below cut (TypeRelabel.names s) → ∀ r : EndpointShape,
      (Accepts c s ((pruneShape cut n r).ty .demand) ↔ Accepts c s (r.ty .demand))) := by
  induction n with
  | zero =>
    exact ⟨fun d small => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (mass_positive d) small)),
      fun s small => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (mass_positive s) small))⟩
  | succ n previous =>
    obtain ⟨prevL,prevR⟩ := previous
    constructor
    · have loop : ∀ fuel (d : Demand), mass d < fuel → mass d ≤ n+1 → Below cut (TypeRelabel.names d) → ∀ r,
        (Accepts c ((pruneShape cut (n+1) r).ty .producer) d ↔ Accepts c (r.ty .producer) d) := by
        intro fuel
        induction fuel with
        | zero => intro d impossible; omega
        | succ fuel ih =>
          intro d width small known r
          cases d with
          | param name => exact nomatch name
          | any => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => FunctionOrder.acceptsAny _ _⟩
          | nominal f =>
            cases r <;> try rfl
            all_goals apply accepts_neither c (.nominal f) <;>
              simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
          | inter a b =>
            simp only [mass] at small width
            obtain ⟨na,nb⟩ := (below_append _ _ _).mp known
            rw [Order.accepts_inter_iff,Order.accepts_inter_iff,
              ih a (by omega) (by omega) na,ih b (by omega) (by omega) nb]
          | _ =>
            cases r <;> try rfl
            all_goals try solve
              | rename_i ri ro ai ao
                change Accepts c (.arrow ((pruneShape cut n ai).ty .demand) ((pruneShape cut n ao).ty .producer)) (.arrow ri ro) ↔
                  Accepts c (.arrow (ai.ty .demand) (ao.ty .producer)) (.arrow ri ro)
                change MonoTy at ri
                change 1 + @mass .producer ri + @mass .demand ro ≤ n+1 at small
                simp only [accepts_cast_arrow_iff]
                have normalSize := normalize_comparison_mass ri
                obtain ⟨inputNames,outputNames⟩ := (below_append _ _ _).mp known
                exact and_congr (prevR _ (by omega) (normalize_names_below cut ri inputNames) ai)
                  (prevL ro (by omega) outputNames ao)
            all_goals try solve
              | apply reframe_left c cut _ _ rfl _ known
                intro key dst has u
                have byField := field_mass _ key dst has
                have byName := (field_names_below _ known has).2
                simp only [mass] at small
                exact prevL dst (by omega) byName u
            all_goals
              first
              | solve
                | apply accepts_neither c .records <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply accepts_neither c .int <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply accepts_neither c .bool <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply accepts_neither c .unit <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply accepts_neither c (.call .never .trivial)
                  all_goals first | exact ⟨True.intro,CastExtension.triv CastTable.empty 0 _⟩ |
                    simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
      exact fun d small => loop (mass d+1) d (Nat.lt_succ_self _) small
    · have loop : ∀ fuel (s : MonoTy), mass s < fuel → mass s ≤ n+1 → Below cut (TypeRelabel.names s) → ∀ r,
        (Accepts c s ((pruneShape cut (n+1) r).ty .demand) ↔ Accepts c s (r.ty .demand)) := by
        intro fuel
        induction fuel with
        | zero => intro s impossible; omega
        | succ fuel ih =>
          intro s width small known r
          cases s with
          | param name => exact nomatch name
          | never => exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => Order.never_accepts_all_demands _ _⟩
          | union a b =>
            simp only [mass] at small width
            obtain ⟨na,nb⟩ := (below_append _ _ _).mp known
            rw [Order.accepts_union_iff,Order.accepts_union_iff,
              ih a (by omega) (by omega) na,ih b (by omega) (by omega) nb]
          | _ =>
            cases r <;> try rfl
            all_goals try solve
              | rename_i form out left right
                change Demand at form
                change 1 + @mass .demand form + @mass .producer out ≤ n+1 at small
                obtain ⟨inputNames,outputNames⟩ := (below_append _ _ _).mp known
                exact (arrow_retention c form out (pruneShape cut n left) (pruneShape cut n right)).trans
                  ((and_congr (prevL form (by omega) inputNames left)
                    (prevR out (by omega) outputNames right)).trans
                    (arrow_retention c form out left right).symm)
            all_goals try solve
              | apply reframe_right c cut _ _ rfl _ known
                intro key src has u
                have byField := field_mass _ key src has
                have byName := (field_names_below _ known has).2
                simp only [mass] at small
                exact prevR src (by omega) byName u
            all_goals
              first
              | solve
                | apply accepts_neither c .records <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply accepts_neither c (.call .never .trivial)
                  all_goals first | exact ⟨True.intro,CastExtension.triv CastTable.empty 0 _⟩ |
                    simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
      exact fun s small => loop (mass s+1) s (Nat.lt_succ_self _) small
private theorem bounded_frame_nodes (get : Nat → Option EndpointShape) (keys : List Nat) (B : Nat)
    (size : ∀ l ∈ keys, ∀ v : EndpointShape, get l = some v → v.nodes ≤ B) :
    (frameRow get keys).nodes ≤ 1 + keys.length * (1+B) := by
  induction keys with
  | nil => simp [frameRow,EndpointShape.nodes]
  | cons l ls ih =>
    have tail := ih (fun k used v has => size k (List.mem_cons_of_mem _ used) v has)
    cases found : get l with
    | none =>
      simp only [frameRow,found,addCommon,List.length_cons,Nat.add_mul]
      omega
    | some v =>
      have here := size l List.mem_cons_self v found
      simp only [frameRow,found,addCommon,EndpointShape.nodes,List.length_cons,Nat.add_mul]
      omega

private def treeBound (cut : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let earlier := treeBound cut k
    max (1+2*earlier) (1+(cut+1)*(1+earlier))

private theorem tree_bound_pos (cut n : Nat) : 1 ≤ treeBound cut n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ k =>
    exact Nat.le_trans (by omega : 1 ≤ 1+2*treeBound cut k) (Nat.le_max_left _ _)

private theorem prune_size (cut n : Nat) (r : EndpointShape) :
    (pruneShape cut n r).nodes ≤ treeBound cut n := by
  induction n generalizing r with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases r with
    | arrow l r =>
      have boundL := ih l
      have boundR := ih r
      have both : (pruneShape cut (k+1) (.arrow l r)).nodes ≤ 1+2*treeBound cut k := by
        simp only [pruneShape,EndpointShape.nodes]
        omega
      exact Nat.le_trans both (Nat.le_max_left _ _)
    | recordField l v rest =>
      change (reframe cut (pruneShape cut k) (.recordField l v rest)).nodes ≤ _
      have frame := bounded_frame_nodes (frameChoice cut (pruneShape cut k) (.recordField l v rest))
        (List.range (cut+1)) (treeBound cut k) (by
          intro label _ payload found
          unfold frameChoice at found
          split at found
          · cases h : (EndpointShape.recordField l v rest).lookup label with
            | none => simp [h] at found
            | some old =>
              simp [h] at found
              subst payload
              exact ih old
          · split at found
            · cases found
              exact tree_bound_pos cut k
            · cases found)
      simp only [List.length_range] at frame
      exact Nat.le_trans frame (Nat.le_max_right _ _)
    | _ => exact tree_bound_pos cut (k+1)

private theorem node_count_rigid (r : EndpointShape) :
    (∀ p, GroundCheck.nodeCount (r.ty (α:=Empty) p) ≤ 2*r.nodes) ∧
      (∀ p, GroundCheck.fieldCount (r.row (α:=Empty) p) ≤ 2*r.nodes) := by
  induction r with
  | arrow a b ia ib =>
    refine ⟨?_,?_⟩
    · intro p
      cases p
      · have l := ia.1 .demand
        have r := ib.1 .producer
        change 1+GroundCheck.nodeCount (a.ty .demand : Demand)+GroundCheck.nodeCount (b.ty .producer : MonoTy)
          ≤ 2*(1+a.nodes+b.nodes)
        omega
      · have l := ia.1 .producer
        have r := ib.1 .demand
        change 1+GroundCheck.nodeCount (a.ty .producer : MonoTy)+GroundCheck.nodeCount (b.ty .demand : Demand)
          ≤ 2*(1+a.nodes+b.nodes)
        omega
    · intro p
      simp only [EndpointShape.row,GroundCheck.fieldCount,EndpointShape.nodes]
      omega
  | recordField key val rest iv ir =>
    constructor <;> intro p
    · have left := iv.1 p
      have right := ir.2 p
      change 1+(1+GroundCheck.nodeCount (val.ty (α:=Empty) p)+GroundCheck.fieldCount (rest.row (α:=Empty) p))
        ≤ 2*(1+val.nodes+rest.nodes)
      omega
    · have left := iv.1 p
      have right := ir.2 p
      change 1+GroundCheck.nodeCount (val.ty (α:=Empty) p)+GroundCheck.fieldCount (rest.row (α:=Empty) p)
        ≤ 2*(1+val.nodes+rest.nodes)
      omega
  | _ =>
    constructor <;> intro p <;> cases p <;>
      simp only [EndpointShape.ty,EndpointShape.row,GroundCheck.nodeCount,GroundCheck.fieldCount,EndpointShape.nodes] <;>
      omega

private def ceilNames : List Nat → Nat
  | [] => 0
  | h::ts => max (h+1) (ceilNames ts)

private theorem names_below_ceil (ns : List Nat) : Below (ceilNames ns) ns := by
  induction ns with
  | nil => simp [Below]
  | cons x ns ih =>
    intro j member
    rcases List.mem_cons.mp member with rfl | remainder
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih j remainder) (Nat.le_max_right _ _)

private def sharedNames (s t : MonoTy) : Nat := ceilNames (TypeRelabel.names s++TypeRelabel.names t)

def demandSizeBound (s t : MonoTy) : Nat :=
  2*treeBound (sharedNames s t) (comparisonDepth s t)

def demandNameBound (s t : MonoTy) : Nat :=
  sharedNames s t + demandSizeBound s t

/-- A finite upper bound on *distinguishing tests*, not a guessed cap on
types assigned to inference variables. Reframe every test to the labels
available in the two compared types, keep one missing-label marker,
then pack its finite remaining nominal names by a proved permutation. -/
theorem subtype_via_bounded_demands (s t : MonoTy) :
    Subtype s t ↔ ∀ d : Demand,
      GroundCheck.nodeCount d ≤ demandSizeBound s t →
      (∀ l ∈ TypeRelabel.names d, l < demandNameBound s t) →
      implies (compile t d) (compile s d) = true := by
  constructor
  · intro sub d _ _
    exact (subtype_via_plans s t).mp sub d
  · intro tests
    apply (subtype_via_rigid_plans s t).mpr
    intro r
    apply (implies_exact _ _).mpr
    intro c yes
    let cut := sharedNames s t
    let dep := comparisonDepth s t
    have sourceMass : mass s ≤ dep := Nat.le_max_left _ _
    have targetMass : mass t ≤ dep := Nat.le_max_right _ _
    have words : Below cut (TypeRelabel.names s++TypeRelabel.names t) := names_below_ceil _
    obtain ⟨presS,presT⟩ := (below_append _ _ _).mp words
    let d : Demand := (pruneShape cut dep r).ty .demand
    have keepSource : Accepts c s d ↔ Accepts c s (r.ty .demand) :=
      (prune_in_comparisons c cut dep).2 s sourceMass presS r
    have keepTarget : Accepts c t d ↔ Accepts c t (r.ty .demand) :=
      (prune_in_comparisons c cut dep).2 t targetMass presT r
    have fits := keepTarget.mpr ((exact_in_table _ _ _).mp yes)
    have small : GroundCheck.nodeCount d ≤ demandSizeBound s t :=
      Nat.le_trans ((node_count_rigid _).1 .demand) (Nat.mul_le_mul_left 2 (prune_size cut dep r))
    obtain ⟨perm,stable,compressed⟩ := TypeRelabel.compress cut (TypeRelabel.names d)
    let R := TypeRelabel.diagonal perm
    let fresh := TypeRelabel.relabelTy R d
    let table := R.inverse.pull c
    have casts : R.pull table = c := TypeRelabel.Relabel.pull_surjective R c
    have noChangeS : TypeRelabel.relabelTy R s = s :=
      TypeRelabel.ty_fixed s perm (fun k used => stable k (presS k used))
    have noChangeT : TypeRelabel.relabelTy R t = t :=
      TypeRelabel.ty_fixed t perm (fun k used => stable k (presT k used))
    have smallFresh : GroundCheck.nodeCount fresh ≤ demandSizeBound s t := by
      change GroundCheck.nodeCount (TypeRelabel.relabelTy R d) ≤ _
      rw [TypeRelabel.relabel_nodeCount]
      exact small
    have freshNames : ∀ q ∈ TypeRelabel.names fresh, q < demandNameBound s t := by
      intro q member
      change q ∈ TypeRelabel.names (TypeRelabel.relabelTy R d) at member
      rw [TypeRelabel.names_relabel] at member
      obtain ⟨old,used,rfl⟩ := List.mem_map.mp member
      have boundCount := TypeRelabel.names_le_nodes d
      have limit := compressed old used
      change perm.forward old < cut+demandSizeBound s t
      omega
    have upperFresh : Accepts table t fresh := by
      rw [← noChangeT]
      apply (TypeRelabel.accepts_iff R table t d).mpr
      rw [casts]
      exact fits
    have lowerFresh : Accepts table s fresh :=
      (exact_in_table _ _ _).mp ((implies_exact _ _).mp (tests fresh smallFresh freshNames) table
        ((exact_in_table _ _ _).mpr upperFresh))
    have backs : Accepts (R.pull table) s d :=
      (TypeRelabel.accepts_iff R table s d).mp (by rw [noChangeS]; exact lowerFresh)
    rw [casts] at backs
    exact (exact_in_table _ _ _).mpr (keepSource.mp backs)

namespace SparseSeparation

set_option linter.unusedSimpArgs false

private abbrev Positive (c : CastTable) (cut : Nat) (a b : EndpointShape) :=
  ∀ d : Demand, Below cut (TypeRelabel.names d) → Accepts c (a.ty .producer) d → Accepts c (b.ty .producer) d

private abbrev Negative (c : CastTable) (cut : Nat) (a b : EndpointShape) :=
  ∀ s : MonoTy, Below cut (TypeRelabel.names s) → Accepts c s (a.ty .demand) → Accepts c s (b.ty .demand)

private theorem pos_arrow (c : CastTable) (cut : Nat) (a b a' b' : EndpointShape)
    (input : Negative c cut a a') (output : Positive c cut b b') :
    Positive c cut (.arrow a b) (.arrow a' b') := by
  intro d
  cases d with
  | param x => exact nomatch x
  | any => intro _ _; exact FunctionOrder.acceptsAny _ _
  | inter l r =>
    intro bound
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp bound
    rw [Order.accepts_inter_iff,Order.accepts_inter_iff]
    exact fun h => ⟨pos_arrow c cut a b a' b' input output l bl h.1,
      pos_arrow c cut a b a' b' input output r br h.2⟩
  | arrow di do' =>
    change MonoTy at di
    intro bound h
    obtain ⟨bi,bo⟩ := (below_append _ _ _).mp bound
    obtain ⟨hi,ho⟩ := (accepts_cast_arrow_iff c (a.ty .demand) (b.ty .producer) di do').mp h
    exact (accepts_cast_arrow_iff c (a'.ty .demand) (b'.ty .producer) di do').mpr
      ⟨input _ (normalize_names_below cut di bi) hi,output _ bo ho⟩
  | int => intro _ h; exact False.elim (h 0 .int (.inl rfl))
  | bool => intro _ h; exact False.elim (h 0 .bool (.inl rfl))
  | unit => intro _ h; exact False.elim (h 0 .unit (.inl rfl))
  | nominal k => intro _ h; exact False.elim (h 0 (.nominal k) (.inl rfl))
  | record _ => intro _ h; exact False.elim (h 0 .records True.intro)
  | never => intro _ h; exact False.elim (h 0 .records True.intro)
termination_by d => mass d
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem neg_arrow (c : CastTable) (cut : Nat) (a b a' b' : EndpointShape)
    (input : Positive c cut a a') (output : Negative c cut b b') :
    Negative c cut (.arrow a b) (.arrow a' b') := by
  intro s
  cases s with
  | param x => exact nomatch x
  | never => intro _ _; exact Order.never_accepts_all_demands _ _
  | union l r =>
    intro bound
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp bound
    rw [Order.accepts_union_iff,Order.accepts_union_iff]
    exact fun h => ⟨neg_arrow c cut a b a' b' input output l bl h.1,
      neg_arrow c cut a b a' b' input output r br h.2⟩
  | arrow si so =>
    change Demand at si
    intro bound h
    obtain ⟨bi,bo⟩ := (below_append _ _ _).mp bound
    obtain ⟨hi,ho⟩ := (arrow_retention c si so a b).mp h
    exact (arrow_retention c si so a' b').mpr ⟨input _ bi hi,output _ bo ho⟩
  | _ =>
    intro _ h
    exact False.elim ((show False from h 0 (.call .never .trivial)
      ⟨True.intro,CastExtension.triv CastTable.empty 0 (b.ty .demand)⟩))
termination_by s => mass s
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private def fieldwisePos (c : CastTable) (cut : Nat) (a b : EndpointShape) : Prop :=
  ∀ l < cut, ∀ u : EndpointShape, a.lookup l = some u →
    ∃ v, b.lookup l = some v ∧ Positive c cut u v

private def fieldwiseNeg (c : CastTable) (cut : Nat) (a b : EndpointShape) : Prop :=
  ∀ l (v : EndpointShape), b.lookup l = some v →
    ∃ u, a.lookup l = some u ∧ Negative c cut u v

private theorem pos_record (c : CastTable) (cut : Nat) (a b : EndpointShape)
    (ha : a.recordHead = true) (hb : b.recordHead = true) (each : fieldwisePos c cut a b) :
    Positive c cut a b := by
  intro d
  cases d with
  | param x => exact nomatch x
  | any => intro _ _; exact FunctionOrder.acceptsAny _ _
  | inter l r =>
    intro bound
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp bound
    rw [Order.accepts_inter_iff,Order.accepts_inter_iff]
    exact fun h => ⟨pos_record c cut a b ha hb each l bl h.1,
      pos_record c cut a b ha hb each r br h.2⟩
  | record d =>
    intro bound
    rw [all_record_shape_eq _ _ ha,all_record_shape_eq _ _ hb,cast_record_iff,cast_record_iff]
    intro passes l v asked
    have ⟨small,inner⟩ := field_names_below d bound asked
    obtain ⟨_,loc,passes⟩ := passes l v asked
    rw [lookup_row_all] at loc
    cases atA : a.lookup l with
    | none => simp [atA] at loc
    | some u =>
      simp [atA] at loc
      subst_vars
      obtain ⟨w,atB,has⟩ := each l small u atA
      exact ⟨w.ty .producer,by rw [lookup_row_all,atB]; rfl,has v inner passes⟩
  | int => intro _ h; rw [all_record_shape_eq _ _ ha] at h; exact False.elim (h 0 .int (.inl rfl))
  | bool => intro _ h; rw [all_record_shape_eq _ _ ha] at h; exact False.elim (h 0 .bool (.inl rfl))
  | unit => intro _ h; rw [all_record_shape_eq _ _ ha] at h; exact False.elim (h 0 .unit (.inl rfl))
  | nominal k => intro _ h; rw [all_record_shape_eq _ _ ha] at h; exact False.elim (h 0 (.nominal k) (.inl rfl))
  | never => intro _ h; rw [all_record_shape_eq _ _ ha] at h; exact False.elim (h 0 .int True.intro)
  | arrow i o =>
    intro _ h
    rw [all_record_shape_eq _ _ ha] at h
    exact False.elim ((show False from h 0 (.call .never .trivial)
      ⟨True.intro,CastExtension.triv CastTable.empty 0 o⟩))
termination_by d => mass d
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem neg_record (c : CastTable) (cut : Nat) (a b : EndpointShape)
    (ha : a.recordHead = true) (hb : b.recordHead = true) (each : fieldwiseNeg c cut a b) :
    Negative c cut a b := by
  intro s
  cases s with
  | param x => exact nomatch x
  | never => intro _ _; exact Order.never_accepts_all_demands _ _
  | union l r =>
    intro bound
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp bound
    rw [Order.accepts_union_iff,Order.accepts_union_iff]
    exact fun h => ⟨neg_record c cut a b ha hb each l bl h.1,
      neg_record c cut a b ha hb each r br h.2⟩
  | record s =>
    intro bound
    rw [all_record_shape_eq _ _ ha,all_record_shape_eq _ _ hb,cast_record_iff,cast_record_iff]
    intro passes l v asked
    rw [lookup_row_all] at asked
    cases atB : b.lookup l with
    | none => simp [atB] at asked
    | some vb =>
      simp [atB] at asked
      subst v
      obtain ⟨va,atA,has⟩ := each l vb atB
      obtain ⟨payload,loc,seen⟩ := passes l (va.ty .demand) (by
        rw [lookup_row_all,atA]; rfl)
      exact ⟨payload,loc,has payload (field_names_below s bound loc).2 seen⟩
  | _ =>
    intro _ h
    rw [all_record_shape_eq _ _ ha] at h
    exact False.elim ((show False from h 0 .records (by simp [Probe.holdsAt,Probe.step,CastTable.empty])))
termination_by s => mass s
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

open TypeRelabel in
section

def relabelPair (p : Relabel) (x : Head × Head) : Head × Head := (p.head x.1,p.head x.2)

theorem same_moved_pair (p : Relabel) (x y : Head × Head) :
    relabelPair p x = relabelPair p y ↔ x=y := by
  constructor
  · intro moved
    have again := congrArg (relabelPair p.inverse) moved
    have recover (z : Head × Head) : relabelPair p.inverse (relabelPair p z) = z := by
      rcases z with ⟨u,v⟩
      exact Prod.ext (p.head_left u) (p.head_left v)
    simpa only [recover] using again
  · rintro rfl
    rfl

theorem pull_hole (p : Relabel) (hole : Option (Head × Head)) :
    p.pull (allExcept (hole.map (relabelPair p))) = allExcept hole := by
  cases hole with
  | none => rfl
  | some e =>
    funext a b
    apply propext
    exact not_congr (same_moved_pair p (a,b) e)

def headNames : Head → List Nat
  | .nominal n => [n]
  | _ => []

def holeNames : Option (Head × Head) → List Nat
  | none => []
  | some (a,b) => headNames a ++ headNames b

def boundedHeads (K : Nat) : List Head :=
  [.int,.bool,.unit] ++ (List.range K).map Head.nominal

def boundedHoles (K : Nat) : List (Option (Head × Head)) :=
  none :: (boundedHeads K).flatMap (fun a => (boundedHeads K).map (fun b => some (a,b)))

private theorem moved_head_in (cut K : Nat) (perm : Perm) (h : Head)
    (better : ∀ n ∈ headNames h, perm.forward n<cut+K) :
    (diagonal perm).head h ∈ boundedHeads (cut+K) := by
  cases h with
  | int | bool | unit => simp [boundedHeads,Relabel.head]
  | nominal f =>
    have pos := better f List.mem_cons_self
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_range.mpr pos,rfl⟩)

private theorem hole_names_length (e : Option (Head × Head)) : (holeNames e).length ≤ 2 := by
  cases e with
  | none => decide
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [holeNames,headNames]

theorem packed_hole_member (cut : Nat) (e : Option (Head × Head)) :
    e.map (relabelPair (diagonal (packNames cut (holeNames e)))) ∈ boundedHoles (cut+2) := by
  cases e with
  | none => exact List.mem_cons_self
  | some p =>
    rcases p with ⟨a,b⟩
    let perm := packNames cut (holeNames (some (a,b)))
    have small := hole_names_length (some (a,b))
    have covered := (pack_names_correct cut (holeNames (some (a,b)))).2
    have one : (diagonal perm).head a ∈ boundedHeads (cut+2) := by
      apply moved_head_in
      intro n found
      have bound := covered n (List.mem_append_left (headNames b) found)
      dsimp [perm]
      omega
    have two : (diagonal perm).head b ∈ boundedHeads (cut+2) := by
      apply moved_head_in
      intro n found
      have bound := covered n (List.mem_append_right (headNames a) found)
      dsimp [perm]
      omega
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨_,one,List.mem_map.mpr ⟨_,two,rfl⟩⟩

/-- Pack only the at-most-two names of the single prohibited cast, not
the names of an entire counter-demand. The new demand is unrestricted
in this theorem; a structural separator can handle it afterward. -/
theorem subtype_bounded_holes (s t : MonoTy) (cut : Nat)
    (fixed : ∀ k ∈ names s ++ names t, k<cut) :
    Subtype s t ↔ ∀ hole ∈ boundedHoles (cut+2), ∀ d : Demand,
      Accepts (allExcept hole) t d → Accepts (allExcept hole) s d := by
  constructor
  · intro sub hole _ d good
    exact sub _ _ good
  · intro test
    apply (subtype_via_plans s t).mpr
    intro d
    apply (implies_one_hole_iff _ _).mpr
    intro hole onTarget
    let q := packNames cut (holeNames hole)
    let r := diagonal q
    let moved := hole.map (relabelPair r)
    let movedCast := allExcept moved
    let wanted : Demand := relabelTy r d
    have under : moved ∈ boundedHoles (cut+2) := packed_hole_member cut hole
    have castEq : r.pull movedCast = allExcept hole := pull_hole r hole
    have left : relabelTy r s = s := ty_fixed s q (fun k here =>
      (pack_names_correct _ _).1 k (fixed k (List.mem_append_left _ here)))
    have right : relabelTy r t = t := ty_fixed t q (fun k here =>
      (pack_names_correct _ _).1 k (fixed k (List.mem_append_right _ here)))
    have passT : Accepts movedCast t wanted := by
      rw [← right]
      apply (accepts_iff r movedCast t d).mpr
      rw [castEq]
      exact (exact_in_table _ _ _).mp onTarget
    have result := test moved under wanted passT
    have raw : Accepts (r.pull movedCast) s d :=
      (accepts_iff r movedCast s d).mp (by rw [left]; exact result)
    rw [castEq] at raw
    exact (exact_in_table _ _ _).mpr raw


private def headShape : Head → EndpointShape
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal l => .nominal l

private theorem read_head (h : Head) (p : Polarity) :
    (headShape h).ty (α:=Empty) p = headTy p h := by cases h <;> rfl

private def AtomAt (c : CastTable) (h j : Head) := h=j ∨ c h j

private theorem atom_left (c : CastTable) (cut : Nat) (h j : Head)
    (equiv : ∀ known : Head, Below cut (headNames known) → (AtomAt c h known ↔ AtomAt c j known)) :
    ∀ d : Demand, Below cut (TypeRelabel.names d) →
      (Accepts c ((headShape h).ty .producer) d ↔ Accepts c ((headShape j).ty .producer) d) := by
  intro d names
  rw [read_head,read_head]
  cases d with
  | param x => exact nomatch x
  | any => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => FunctionOrder.acceptsAny _ _⟩
  | inter l r =>
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp names
    rw [Order.accepts_inter_iff,Order.accepts_inter_iff,← read_head h,← read_head j]
    exact and_congr (atom_left c cut h j equiv l bl) (atom_left c cut h j equiv r br)
  | int => exact (atomic_accepts c h .int).trans ((equiv .int names).trans (atomic_accepts c j .int).symm)
  | bool => exact (atomic_accepts c h .bool).trans ((equiv .bool names).trans (atomic_accepts c j .bool).symm)
  | unit => exact (atomic_accepts c h .unit).trans ((equiv .unit names).trans (atomic_accepts c j .unit).symm)
  | nominal k =>
    exact (atomic_accepts c h (.nominal k)).trans
      ((equiv (.nominal k) names).trans (atomic_accepts c j (.nominal k)).symm)
  | arrow di do' =>
    apply accepts_neither c (.call .never .trivial)
    · exact ⟨True.intro,CastExtension.triv CastTable.empty 0 do'⟩
    · exact ⟨True.intro,CastExtension.triv CastTable.empty 0 do'⟩
    · cases h <;> simp [headTy,Probe.holdsAt,Probe.step,CastTable.empty]
    · cases j <;> simp [headTy,Probe.holdsAt,Probe.step,CastTable.empty]
  | _ =>
    apply accepts_neither c .records
    · simp [Probe.holdsAt,Probe.step,CastTable.empty]
    · simp [Probe.holdsAt,Probe.step,CastTable.empty]
    · cases h <;> simp [headTy,Probe.holdsAt,Probe.step,CastTable.empty]
    · cases j <;> simp [headTy,Probe.holdsAt,Probe.step,CastTable.empty]
termination_by d => mass d
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem atom_right (c : CastTable) (cut : Nat) (h j : Head)
    (equiv : ∀ known : Head, Below cut (headNames known) → (AtomAt c known h ↔ AtomAt c known j)) :
    ∀ s : MonoTy, Below cut (TypeRelabel.names s) →
      (Accepts c s ((headShape h).ty .demand) ↔ Accepts c s ((headShape j).ty .demand)) := by
  intro s names
  rw [read_head,read_head]
  cases s with
  | param x => exact nomatch x
  | never => exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => Order.never_accepts_all_demands _ _⟩
  | union l r =>
    obtain ⟨bl,br⟩ := (below_append _ _ _).mp names
    rw [Order.accepts_union_iff,Order.accepts_union_iff,← read_head h,← read_head j]
    exact and_congr (atom_right c cut h j equiv l bl) (atom_right c cut h j equiv r br)
  | int => exact (atomic_accepts c .int h).trans ((equiv .int names).trans (atomic_accepts c .int j).symm)
  | bool => exact (atomic_accepts c .bool h).trans ((equiv .bool names).trans (atomic_accepts c .bool j).symm)
  | unit => exact (atomic_accepts c .unit h).trans ((equiv .unit names).trans (atomic_accepts c .unit j).symm)
  | nominal k =>
    exact (atomic_accepts c (.nominal k) h).trans
      ((equiv (.nominal k) names).trans (atomic_accepts c (.nominal k) j).symm)
  | _ =>
    constructor
    · intro got
      exfalso
      have seen := got 0 (headProbe h) ((wants_atom .demand h 0 _).mpr (.inr rfl))
      cases h <;> exact seen
    · intro got
      exfalso
      have seen := got 0 (headProbe j) ((wants_atom .demand j 0 _).mpr (.inr rfl))
      cases j <;> exact seen
termination_by s => mass s
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem above_hole (hole : Option (Head × Head)) (cap l : Nat)
    (safe : Below cap (holeNames hole)) (big : cap ≤ l) (h : Head) :
    allExcept hole (.nominal l) h ∧ allExcept hole h (.nominal l) := by
  cases hole with
  | none => exact ⟨True.intro,True.intro⟩
  | some e =>
    rcases e with ⟨a,b⟩
    constructor
    · intro same
      have sameHead : Head.nominal l=a := congrArg Prod.fst same
      subst a
      have small := safe l (List.mem_append_left _ (by simp [headNames]))
      omega
    · intro same
      have sameHead : Head.nominal l=b := congrArg Prod.snd same
      subst b
      have small := safe l (List.mem_append_right _ (by simp [headNames]))
      omega

private theorem below_head (cap : Nat) (h : Head) (seen : h ∈ boundedHeads cap) :
    Below cap (headNames h) := by
  cases h with
  | nominal n =>
    simp [boundedHeads] at seen
    simpa [Below,headNames] using seen
  | _ => simp [Below,headNames]

private theorem hole_below (cap : Nat) (hole : Option (Head × Head))
    (seen : hole ∈ boundedHoles cap) : Below cap (holeNames hole) := by
  cases hole with
  | none => simp [Below,holeNames]
  | some e =>
    rcases e with ⟨a,b⟩
    have among : some (a,b) ∈ (boundedHeads cap).flatMap (fun i => (boundedHeads cap).map (fun j => some (i,j))) :=
      (List.mem_cons.mp seen).resolve_left (by nofun)
    obtain ⟨i,hi,more⟩ := List.mem_flatMap.mp among
    obtain ⟨j,hj,equal⟩ := List.mem_map.mp more
    cases equal
    exact (below_append _ _ _).mpr ⟨below_head _ _ hi,below_head _ _ hj⟩

private theorem atomic_sample (hole : Option (Head × Head)) (cut : Nat)
    (safe : Below (cut+2) (holeNames hole)) (h : Head) :
    ∃ j ∈ boundedHeads (cut+3), (∀ d : Demand, Below cut (TypeRelabel.names d) →
      (Accepts (allExcept hole) ((headShape h).ty .producer) d ↔
        Accepts (allExcept hole) ((headShape j).ty .producer) d)) ∧
      (∀ s : MonoTy, Below cut (TypeRelabel.names s) →
        (Accepts (allExcept hole) s ((headShape h).ty .demand) ↔
          Accepts (allExcept hole) s ((headShape j).ty .demand))) := by
  by_cases found : h ∈ boundedHeads (cut+3)
  · exact ⟨h,found,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  cases h with
  | nominal n =>
    have large : cut+2 ≤ n := by
      have upper : ¬ n<cut+3 := by simpa [boundedHeads] using found
      omega
    refine ⟨.nominal (cut+2),by simp [boundedHeads],atom_left _ _ _ _ ?_,atom_right _ _ _ _ ?_⟩
    · intro known _
      exact ⟨fun _ => .inr (above_hole hole _ _ safe (Nat.le_refl _) known).1,
        fun _ => .inr (above_hole hole _ _ safe large known).1⟩
    · intro known _
      exact ⟨fun _ => .inr (above_hole hole _ _ safe (Nat.le_refl _) known).2,
        fun _ => .inr (above_hole hole _ _ safe large known).2⟩
  | _ => exact False.elim (found (by simp [boundedHeads]))

private def fillPos (cut : Nat) (key : Nat) (value : Option EndpointShape) : EndpointShape :=
  frameRow (fun l => if key=l then value else some .never) (List.range cut)

private def positiveRecord (cut : Nat) : EndpointShape := fillPos cut cut none

private def lone (label : Nat) (r : EndpointShape) : EndpointShape :=
  .recordField label r .emptyRecord

private theorem fill_record (cut l : Nat) (v : Option EndpointShape) :
    (fillPos cut l v).recordHead = true := frame_row _ _

private theorem fill_lookup (cut key : Nat) (v : Option EndpointShape) (l : Nat) (inside : l<cut) :
    (fillPos cut key v).lookup l = if key=l then v else some .never := by
  rw [fillPos,frame_lookup,ite_eq_left (List.mem_range.mpr inside)]

private theorem lone_lookup (key l : Nat) (r : EndpointShape) :
    (lone key r).lookup l = if key=l then some r else none := by
  simp [lone,EndpointShape.lookup]

private theorem pos_fill (c : CastTable) (cut : Nat) (r : EndpointShape) (rec : r.recordHead = true)
    (l : Nat) (one : Option EndpointShape)
    (keep : ∀ old, r.lookup l = some old →
      ∃ v, one = some v ∧ Positive c cut old v) :
    Positive c cut r (fillPos cut l one) := by
  apply pos_record _ _ _ _ rec (fill_record _ _ _)
  intro key inside payload seen
  rw [fill_lookup cut l one key inside]
  by_cases same : l=key
  · subst key
    simp only [ite_eq_left rfl]
    exact keep payload seen
  · rw [ite_eq_right same]
    exact ⟨.never,rfl,fun d _ _ => Order.never_accepts_all_demands c d⟩

private theorem neg_lone (c : CastTable) (cut : Nat) (r : EndpointShape) (rec : r.recordHead = true)
    (label : Nat) (old fresh : EndpointShape) (seen : r.lookup label = some old)
    (keep : Negative c cut old fresh) : Negative c cut r (lone label fresh) := by
  apply neg_record _ _ _ _ rec rfl
  intro key payload occurs
  rw [lone_lookup] at occurs
  by_cases e : label=key
  · subst key
    have eq : fresh = payload := by simpa using occurs
    subst payload
    exact ⟨old,seen,keep⟩
  · rw [ite_eq_right e] at occurs
    cases occurs

private theorem negative_outside (c : CastTable) (cut : Nat) (r : EndpointShape)
    (rec : r.recordHead = true) (label : Nat) (old : EndpointShape)
    (outside : cut ≤ label) (seen : r.lookup label = some old) :
    Negative c cut r (lone cut .any) := by
  intro s bound passed
  cases s with
  | param x => exact nomatch x
  | never => exact Order.never_accepts_all_demands _ _
  | union l u =>
    obtain ⟨bl,bu⟩ := (below_append _ _ _).mp bound
    obtain ⟨hl,hu⟩ := (Order.accepts_union_iff _ _ _ _).mp passed
    exact (Order.accepts_union_iff _ _ _ _).mpr
      ⟨negative_outside c cut r rec label old outside seen l bl hl,
       negative_outside c cut r rec label old outside seen u bu hu⟩
  | record fields =>
    rw [all_record_shape_eq _ _ rec,cast_record_iff] at passed
    obtain ⟨payload,visible,_⟩ := passed label (old.ty .demand) (by rw [lookup_row_all,seen]; rfl)
    have contra := (field_names_below fields bound visible).1
    omega
  | _ =>
    rw [all_record_shape_eq _ _ rec] at passed
    exact False.elim ((show False from passed 0 .records True.intro))
termination_by s => mass s
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem record_bad_left (c : CastTable) (r : EndpointShape)
    (rec : r.recordHead = true) (d : RecordTy Empty .demand)
    (miss : ¬ Accepts c (r.ty .producer) (.record d)) :
    ∃ l v, CastExtension.fieldAt d l = some v ∧
      (r.lookup l = none ∨ ∃ old, r.lookup l = some old ∧ ¬ Accepts c (old.ty .producer) v) := by
  classical
  apply Classical.byContradiction
  intro h
  apply miss
  rw [all_record_shape_eq _ _ rec,cast_record_iff]
  intro l v visible
  cases looked : r.lookup l with
  | none => exact False.elim (h ⟨l,v,visible,.inl looked⟩)
  | some old =>
    refine ⟨old.ty .producer,by rw [lookup_row_all,looked]; rfl,?_⟩
    apply Classical.byContradiction
    intro gap
    exact h ⟨l,v,visible,.inr ⟨old,looked,gap⟩⟩

private theorem record_bad_right (c : CastTable) (r : EndpointShape)
    (rec : r.recordHead = true) (s : RecordTy Empty .producer)
    (miss : ¬ Accepts c (.record s) (r.ty .demand)) :
    ∃ l v, r.lookup l = some v ∧
      (CastExtension.fieldAt s l = none ∨ ∃ old, CastExtension.fieldAt s l = some old ∧
          ¬ Accepts c old (v.ty .demand)) := by
  classical
  apply Classical.byContradiction
  intro h
  apply miss
  rw [all_record_shape_eq _ _ rec,cast_record_iff]
  intro l v visible
  rw [lookup_row_all] at visible
  cases there : r.lookup l with
  | none => simp [there] at visible
  | some u =>
    simp [there] at visible
    subst v
    cases looked : CastExtension.fieldAt s l with
    | none => exact False.elim (h ⟨l,u,there,.inl looked⟩)
    | some old =>
      refine ⟨old,rfl,?_⟩
      apply Classical.byContradiction
      intro gap
      exact h ⟨l,u,there,.inr ⟨old,looked,gap⟩⟩

private theorem fails_filled (c : CastTable) (cut l : Nat) (inside : l<cut)
    (r : RecordTy Empty .demand) (v : Demand) (atR : CastExtension.fieldAt r l = some v)
    (one : Option EndpointShape) (bad : ∀ z, one = some z → ¬ Accepts c (z.ty .producer) v) :
    ¬ Accepts c ((fillPos cut l one).ty .producer) (.record r) := by
  intro h
  rw [all_record_shape_eq _ _ (fill_record _ _ _),cast_record_iff] at h
  obtain ⟨val,located,accepted⟩ := h l v atR
  rw [lookup_row_all,fill_lookup _ _ _ _ inside,ite_eq_left rfl] at located
  cases vis : one with
  | none => simp [vis] at located
  | some w =>
    simp [vis] at located
    subst val
    exact bad w vis accepted

private theorem fails_lone (c : CastTable) (key : Nat) (value : EndpointShape)
    (s : RecordTy Empty .producer)
    (bad : ∀ v, CastExtension.fieldAt s key = some v → ¬ Accepts c v (value.ty .demand)) :
    ¬ Accepts c (.record s) ((lone key value).ty .demand) := by
  intro h
  rw [all_record_shape_eq _ _ (show (lone key value).recordHead = true from rfl),cast_record_iff] at h
  obtain ⟨v,read,fit⟩ := h key (value.ty .demand) (by rw [lookup_row_all,lone_lookup,ite_eq_left rfl]; rfl)
  exact bad v read fit

private def isArrow {p : Polarity} : Ty Empty p → Bool
  | .arrow _ _ => true
  | _ => false

private def isRecord {p : Polarity} : Ty Empty p → Bool
  | .record _ => true
  | _ => false

private def isAdditive {p : Polarity} : Ty Empty p → Bool
  | .inter _ _ | .union _ _ => true
  | _ => false

private theorem pos_arrow_marker (c : CastTable) (cut : Nat) (a b : EndpointShape) :
    Positive c cut (.arrow a b) (.arrow .any .never) :=
  pos_arrow c cut a b .any .never (fun s _ _ => FunctionOrder.acceptsAny _ s)
    (fun d _ _ => Order.never_accepts_all_demands _ d)

private theorem neg_arrow_marker (c : CastTable) (cut : Nat) (a b : EndpointShape) :
    Negative c cut (.arrow a b) (.arrow .never .any) :=
  neg_arrow c cut a b .never .any (fun d _ _ => Order.never_accepts_all_demands _ d)
    (fun s _ _ => FunctionOrder.acceptsAny _ s)

private theorem pos_record_marker (c : CastTable) (cut : Nat) (r : EndpointShape)
    (head : r.recordHead = true) : Positive c cut r (positiveRecord cut) := by
  apply pos_record c cut _ _ head (fill_record _ _ _)
  intro l inside v _
  have different : cut ≠ l := by omega
  change ∃ w, (fillPos cut cut none).lookup l = some w ∧ Positive c cut v w
  rw [fill_lookup _ _ _ _ inside,ite_eq_right different]
  exact ⟨.never,rfl,fun d _ _ => Order.never_accepts_all_demands _ d⟩

private theorem neg_record_marker (c : CastTable) (cut : Nat) (r : EndpointShape)
    (head : r.recordHead = true) : Negative c cut r .emptyRecord :=
  neg_record c cut _ _ head rfl (fun _ _ impossible => nomatch impossible)

private theorem pos_arrow_marker_fails (c : CastTable) (d : Demand) (a b : EndpointShape)
    (noA : isArrow d = false) (noAdd : isAdditive d = false)
    (miss : ¬ Accepts c ((EndpointShape.arrow a b).ty .producer) d) :
    ¬ Accepts c ((EndpointShape.arrow .any .never).ty .producer) d := by
  cases d
  case param empty => exact nomatch empty
  case any => exact False.elim (miss (FunctionOrder.acceptsAny _ _))
  case arrow => cases noA
  case inter => cases noAdd
  case int => exact reject_probe c .int (.inl rfl) (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case bool => exact reject_probe c .bool (.inl rfl) (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case unit => exact reject_probe c .unit (.inl rfl) (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case nominal n => exact reject_probe c (.nominal n) (.inl rfl) (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case record => exact reject_probe c .records True.intro (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])
  case never => exact reject_probe c .records True.intro (by simp [EndpointShape.ty,Probe.holdsAt,Probe.step])

private theorem neg_arrow_marker_fails (c : CastTable) (s : MonoTy) (a b : EndpointShape)
    (noA : isArrow s = false) (noAdd : isAdditive s = false)
    (miss : ¬ Accepts c s ((EndpointShape.arrow a b).ty .demand)) :
    ¬ Accepts c s ((EndpointShape.arrow .never .any).ty .demand) := by
  cases s
  case param empty => exact nomatch empty
  case never => exact False.elim (miss (Order.never_accepts_all_demands _ _))
  case arrow => cases noA
  case union => cases noAdd
  all_goals exact reject_probe c (.call .never .trivial) ⟨True.intro,True.intro⟩ (by simp [Probe.holdsAt,Probe.step])

private theorem pos_record_marker_fails (c : CastTable) (cut : Nat) (d : Demand) (r : EndpointShape)
    (noR : isRecord d = false) (noAdd : isAdditive d = false)
    (miss : ¬ Accepts c (r.ty .producer) d) :
    ¬ Accepts c ((positiveRecord cut).ty .producer) d := by
  change ¬ Accepts c ((fillPos cut cut none).ty .producer) d
  rw [all_record_shape_eq (fillPos cut cut none) .producer (fill_record cut cut none)]
  cases d
  case param empty => exact nomatch empty
  case any => exact False.elim (miss (FunctionOrder.acceptsAny _ _))
  case record => cases noR
  case inter => cases noAdd
  case int => exact reject_probe c .int (.inl rfl) (by simp [Probe.holdsAt,Probe.step])
  case bool => exact reject_probe c .bool (.inl rfl) (by simp [Probe.holdsAt,Probe.step])
  case unit => exact reject_probe c .unit (.inl rfl) (by simp [Probe.holdsAt,Probe.step])
  case nominal n => exact reject_probe c (.nominal n) (.inl rfl) (by simp [Probe.holdsAt,Probe.step])
  case never => exact reject_probe c .int True.intro (by simp [Probe.holdsAt,Probe.step])
  case arrow i o =>
    exact reject_probe c (.call .never .trivial)
      ⟨True.intro,CastExtension.triv CastTable.empty 0 o⟩ (by simp [Probe.holdsAt,Probe.step])

private theorem neg_record_marker_fails (c : CastTable) (s : MonoTy) (r : EndpointShape)
    (noR : isRecord s = false) (noAdd : isAdditive s = false)
    (miss : ¬ Accepts c s (r.ty .demand)) :
    ¬ Accepts c s ((.emptyRecord : EndpointShape).ty .demand) := by
  cases s
  case param empty => exact nomatch empty
  case never => exact False.elim (miss (Order.never_accepts_all_demands _ _))
  case record => cases noR
  case union => cases noAdd
  all_goals exact reject_probe c .records True.intro (by simp [Probe.holdsAt,Probe.step])

private def writtenFields {p : Polarity} : RecordTy Empty p → List (Nat × Ty Empty p)
  | .nil => []
  | .cons key payload rest => (key,payload)::writtenFields rest

private theorem lookup_written {p : Polarity} (r : RecordTy Empty p) (l : Nat)
    (v : Ty Empty p) (read : CastExtension.fieldAt r l = some v) :
    (l,v) ∈ writtenFields r := by
  revert l v read
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p row => ∀ l (v : Ty Empty p),
      CastExtension.fieldAt row l = some v → (l,v) ∈ writtenFields row) (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ read; cases read
  case cons =>
    intro p k x tail _ ih l v read
    by_cases e : k=l
    · subst k
      have same : x=v := by simpa [CastExtension.fieldAt] using read
      subst x
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      exact ih l v (by simpa [CastExtension.fieldAt,e] using read)

private def basePos (cut : Nat) : List EndpointShape :=
  .any :: .never :: .arrow .any .never :: positiveRecord cut :: (boundedHeads (cut+3)).map headShape

private def baseNeg (cut : Nat) : List EndpointShape :=
  .any :: .never :: .arrow .never .any :: .emptyRecord :: (boundedHeads (cut+3)).map headShape

mutual
  private def testsPos (cut : Nat) : Nat → Demand → List EndpointShape
    | 0,_ => []
    | k+1,d =>
      basePos cut ++ match d with
        | .inter l r => testsPos cut k l ++ testsPos cut k r
        | .arrow i o =>
          (testsNeg cut k ((ClosedCallDomain.normalize i).ty .producer)).map (fun a => .arrow a .never) ++
          (testsPos cut k o).map (fun b => .arrow .any b)
        | .record fields => (writtenFields fields).flatMap (fun (l,d) =>
          fillPos cut l none :: (testsPos cut k d).map (fun u => fillPos cut l (some u)))
        | _ => []

  private def testsNeg (cut : Nat) : Nat → MonoTy → List EndpointShape
    | 0,_ => []
    | k+1,s =>
      baseNeg cut ++ match s with
        | .union l r => testsNeg cut k l ++ testsNeg cut k r
        | .arrow i o =>
          (testsPos cut k i).map (fun a => .arrow a .any) ++
          (testsNeg cut k o).map (fun b => .arrow .never b)
        | .record fields => (List.range (cut+1)).map (fun l => lone l .any) ++
          (writtenFields fields).flatMap (fun x => (testsNeg cut k x.2).map (lone x.1))
        | _ => []
end

private theorem pos_base (cut k : Nat) (d : Demand) (r : EndpointShape)
    (inBase : r ∈ basePos cut) : r ∈ testsPos cut (k+1) d :=
  List.mem_append_left _ inBase

private theorem neg_base (cut k : Nat) (s : MonoTy) (r : EndpointShape)
    (inBase : r ∈ baseNeg cut) : r ∈ testsNeg cut (k+1) s :=
  List.mem_append_left _ inBase

private theorem pos_atom_case (hole : Option (Head × Head)) (cut k : Nat) (d : Demand)
    (safe : Below (cut+2) (holeNames hole)) (bound : Below cut (TypeRelabel.names d)) (h : Head)
    (miss : ¬ Accepts (allExcept hole) ((headShape h).ty .producer) d) :
    ∃ test ∈ testsPos cut (k+1) d, Positive (allExcept hole) cut (headShape h) test ∧
      ¬ Accepts (allExcept hole) (test.ty .producer) d := by
  obtain ⟨a,selected,equivalent,_⟩ := atomic_sample hole cut safe h
  have base : headShape a ∈ basePos cut := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,selected,rfl⟩))))
  exact ⟨headShape a,pos_base cut k d _ base,fun d b => (equivalent d b).mp,
    fun h => miss ((equivalent d bound).mpr h)⟩

private theorem neg_atom_case (hole : Option (Head × Head)) (cut k : Nat) (s : MonoTy)
    (safe : Below (cut+2) (holeNames hole)) (bound : Below cut (TypeRelabel.names s)) (h : Head)
    (miss : ¬ Accepts (allExcept hole) s ((headShape h).ty .demand)) :
    ∃ test ∈ testsNeg cut (k+1) s, Negative (allExcept hole) cut (headShape h) test ∧
      ¬ Accepts (allExcept hole) s (test.ty .demand) := by
  obtain ⟨a,selected,_,equivalent⟩ := atomic_sample hole cut safe h
  have base : headShape a ∈ baseNeg cut := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,selected,rfl⟩))))
  exact ⟨headShape a,neg_base cut k s _ base,fun s b => (equivalent s b).mp,
    fun h => miss ((equivalent s bound).mpr h)⟩

private abbrev CompletePos (hole : Option (Head × Head)) (cut k : Nat) :=
  ∀ d : Demand, mass d < k → Below cut (TypeRelabel.names d) → ∀ r : EndpointShape,
    ¬ Accepts (allExcept hole) (r.ty .producer) d →
    ∃ test ∈ testsPos cut k d, Positive (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) (test.ty .producer) d

private abbrev CompleteNeg (hole : Option (Head × Head)) (cut k : Nat) :=
  ∀ p : MonoTy, mass p < k → Below cut (TypeRelabel.names p) → ∀ r : EndpointShape,
    ¬ Accepts (allExcept hole) p (r.ty .demand) →
    ∃ test ∈ testsNeg cut k p, Negative (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) p (test.ty .demand)

private theorem record_when_marked {p : Polarity} (t : Ty Empty p) (mark : isRecord t = true) :
    ∃ fs, t = .record fs := by cases t <;> first | exact ⟨_,rfl⟩ | contradiction

private theorem arrow_when_marked {p : Polarity} (t : Ty Empty p) (mark : isArrow t = true) :
    ∃ i o, t = .arrow i o := by cases t <;> first | exact ⟨_,_,rfl⟩ | contradiction

private theorem left_arrow_path (hole : Option (Head × Head)) (cut k : Nat)
    (parent : CompletePos hole cut k) (flipped : CompleteNeg hole cut k)
    (d : Demand) (width : mass d < k+1) (bound : Below cut (TypeRelabel.names d))
    (flat : isAdditive d = false) (a b : EndpointShape)
    (miss : ¬ Accepts (allExcept hole) ((EndpointShape.arrow a b).ty .producer) d) :
    ∃ test ∈ testsPos cut (k+1) d, Positive (allExcept hole) cut (.arrow a b) test ∧
      ¬ Accepts (allExcept hole) (test.ty .producer) d := by
  by_cases shape : isArrow d = true
  · obtain ⟨i,o,rfl⟩ := arrow_when_marked d shape
    change MonoTy at i
    change 1 + mass i + mass o < k+1 at width
    let c := allExcept hole
    let n := (ClosedCallDomain.normalize i).ty .producer
    have equival (x y : EndpointShape) : Accepts c ((EndpointShape.arrow x y).ty .producer) (.arrow i o) ↔
        Accepts c n (x.ty .demand) ∧ Accepts c (y.ty .producer) o :=
      accepts_cast_arrow_iff c _ _ i o
    obtain ⟨boundI,boundO⟩ := (below_append _ _ _).mp bound
    by_cases form : Accepts c n (a.ty .demand)
    · have fail : ¬ Accepts c (b.ty .producer) o := fun h => miss ((equival a b).mpr ⟨form,h⟩)
      obtain ⟨out,mem,stable,bad⟩ := parent o (by (try simp [mass] at width); omega) boundO b fail
      refine ⟨.arrow .any out,?_ ,pos_arrow _ _ _ _ _ _
        (fun t _ _ => FunctionOrder.acceptsAny _ t) stable,
        fun h => bad ((equival .any out).mp h).2⟩
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨out,mem,rfl⟩))
    · have hnorm : mass n ≤ mass i := normalize_comparison_mass i
      obtain ⟨arg,mem,stable,bad⟩ := flipped n (by (try simp [mass] at width); omega)
        (normalize_names_below cut i boundI) a form
      refine ⟨.arrow arg .never,?_,pos_arrow _ _ _ _ _ _ stable
        (fun t _ _ => Order.never_accepts_all_demands _ t),
        fun h => bad ((equival arg .never).mp h).1⟩
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨arg,mem,rfl⟩))
  · exact ⟨.arrow .any .never,pos_base _ _ _ _ (by simp [basePos]),
      pos_arrow_marker _ _ _ _,pos_arrow_marker_fails _ _ _ _ (Bool.eq_false_iff.mpr shape) flat miss⟩

private theorem right_arrow_path (hole : Option (Head × Head)) (cut k : Nat)
    (parent : CompleteNeg hole cut k) (flipped : CompletePos hole cut k)
    (s : MonoTy) (width : mass s < k+1) (bound : Below cut (TypeRelabel.names s))
    (flat : isAdditive s = false) (a b : EndpointShape)
    (miss : ¬ Accepts (allExcept hole) s ((EndpointShape.arrow a b).ty .demand)) :
    ∃ test ∈ testsNeg cut (k+1) s, Negative (allExcept hole) cut (.arrow a b) test ∧
      ¬ Accepts (allExcept hole) s (test.ty .demand) := by
  by_cases shape : isArrow s = true
  · obtain ⟨i,o,rfl⟩ := arrow_when_marked s shape
    change Demand at i
    change 1 + mass i + mass o < k+1 at width
    let c := allExcept hole
    obtain ⟨boundI,boundO⟩ := (below_append _ _ _).mp bound
    by_cases form : Accepts c (a.ty .producer) i
    · have fail : ¬ Accepts c o (b.ty .demand) := fun h =>
        miss ((arrow_retention c i o a b).mpr ⟨form,h⟩)
      obtain ⟨out,mem,stable,bad⟩ := parent o (by (try simp [mass] at width); omega) boundO b fail
      refine ⟨.arrow .never out,?_,neg_arrow _ _ _ _ _ _
        (fun t _ _ => Order.never_accepts_all_demands _ t) stable,
        fun h => bad ((arrow_retention c i o .never out).mp h).2⟩
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨out,mem,rfl⟩))
    · obtain ⟨arg,mem,stable,bad⟩ := flipped i (by (try simp [mass] at width); omega) boundI a form
      refine ⟨.arrow arg .any,?_,neg_arrow _ _ _ _ _ _ stable
        (fun t _ _ => FunctionOrder.acceptsAny _ t),
        fun h => bad ((arrow_retention c i o arg .any).mp h).1⟩
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨arg,mem,rfl⟩))
  · exact ⟨.arrow .never .any,neg_base _ _ _ _ (by simp [baseNeg]),
      neg_arrow_marker _ _ _ _,neg_arrow_marker_fails _ _ _ _ (Bool.eq_false_iff.mpr shape) flat miss⟩

private theorem left_record_path (hole : Option (Head × Head)) (cut k : Nat)
    (parent : CompletePos hole cut k) (d : Demand)
    (width : mass d < k+1) (bound : Below cut (TypeRelabel.names d))
    (flat : isAdditive d = false) (r : EndpointShape) (rec : r.recordHead = true)
    (miss : ¬ Accepts (allExcept hole) (r.ty .producer) d) :
    ∃ test ∈ testsPos cut (k+1) d, Positive (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) (test.ty .producer) d := by
  by_cases shape : isRecord d = true
  · obtain ⟨fs,rfl⟩ := record_when_marked d shape
    let c := allExcept hole
    obtain ⟨l,v,read,missing⟩ := record_bad_left c r rec fs miss
    have ⟨lBound,vBound⟩ := field_names_below fs bound read
    have among : (l,v) ∈ writtenFields fs := lookup_written fs l v read
    rcases missing with absent | ⟨old,seen,fail⟩
    · refine ⟨fillPos cut l none,?_,pos_fill c cut r rec l none ?_,
        fails_filled c cut l lBound fs v read none (fun _ impossible => nomatch impossible)⟩
      · apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨(l,v),among,List.mem_cons_self⟩
      · intro other total
        rw [absent] at total
        cases total
    · have less := field_mass fs l v read
      obtain ⟨u,mem,stable,bad⟩ := parent v (by (try simp [mass] at width); omega) vBound old fail
      refine ⟨fillPos cut l (some u),?_,pos_fill c cut r rec l (some u) ?_,
        fails_filled c cut l lBound fs v read (some u) ?_⟩
      · apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨(l,v),among,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,mem,rfl⟩)⟩
      · intro other total
        rw [seen,Option.some.injEq] at total
        subst other
        exact ⟨u,rfl,stable⟩
      · intro got eq
        cases eq
        exact bad
  · exact ⟨positiveRecord cut,pos_base _ _ _ _ (by simp [basePos]),
      pos_record_marker _ _ _ rec,pos_record_marker_fails _ _ _ _ (Bool.eq_false_iff.mpr shape) flat miss⟩

private theorem right_record_path (hole : Option (Head × Head)) (cut k : Nat)
    (parent : CompleteNeg hole cut k) (s : MonoTy)
    (width : mass s < k+1) (bound : Below cut (TypeRelabel.names s))
    (flat : isAdditive s = false) (r : EndpointShape) (rec : r.recordHead = true)
    (miss : ¬ Accepts (allExcept hole) s (r.ty .demand)) :
    ∃ test ∈ testsNeg cut (k+1) s, Negative (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) s (test.ty .demand) := by
  by_cases shape : isRecord s = true
  · obtain ⟨fs,rfl⟩ := record_when_marked s shape
    let c := allExcept hole
    obtain ⟨l,v,read,missing⟩ := record_bad_right c r rec fs miss
    by_cases inside : l<cut
    · rcases missing with absent | ⟨old,seen,fail⟩
      · refine ⟨lone l .any,?_,neg_lone c cut r rec l v .any read ?_,
          fails_lone c l .any fs ?_⟩
        · exact List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩))
        · exact fun t _ _ => FunctionOrder.acceptsAny _ t
        · intro payload total
          rw [absent] at total
          cases total
      · have less := field_mass fs l old seen
        have oldBound := (field_names_below fs bound seen).2
        obtain ⟨u,mem,stable,bad⟩ := parent old (by (try simp [mass] at width); omega) oldBound v fail
        refine ⟨lone l u,?_,neg_lone c cut r rec l v u read stable,fails_lone c l u fs ?_⟩
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(l,old),lookup_written fs l old seen,List.mem_map.mpr ⟨u,mem,rfl⟩⟩))
        · intro payload total
          rw [seen,Option.some.injEq] at total
          subst payload
          exact bad
    · refine ⟨lone cut .any,?_,negative_outside c cut r rec l v (by omega) read,
        fails_lone c cut .any fs ?_⟩
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨cut,List.mem_range.mpr (by omega),rfl⟩))
      · intro payload total
        exact False.elim (Nat.lt_irrefl _ (field_names_below fs bound total).1)
  · exact ⟨.emptyRecord,neg_base _ _ _ _ (by simp [baseNeg]),
      neg_record_marker _ _ _ rec,neg_record_marker_fails _ _ _ (Bool.eq_false_iff.mpr shape) flat miss⟩

private theorem all_positive_roots (hole : Option (Head × Head)) (cut k : Nat)
    (left : CompletePos hole cut k) (right : CompleteNeg hole cut k)
    (safe : Below (cut+2) (holeNames hole))
    (d : Demand) (width : mass d < k+1) (bound : Below cut (TypeRelabel.names d))
    (flat : isAdditive d = false) (r : EndpointShape)
    (miss : ¬ Accepts (allExcept hole) (r.ty .producer) d) :
    ∃ test ∈ testsPos cut (k+1) d, Positive (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) (test.ty .producer) d := by
  cases r with
  | any => exact ⟨.any,pos_base _ _ _ _ (by simp [basePos]),fun _ _ h => h,miss⟩
  | never => exact False.elim (miss (Order.never_accepts_all_demands _ _))
  | int => exact pos_atom_case hole cut k d safe bound .int miss
  | bool => exact pos_atom_case hole cut k d safe bound .bool miss
  | unit => exact pos_atom_case hole cut k d safe bound .unit miss
  | nominal n => exact pos_atom_case hole cut k d safe bound (.nominal n) miss
  | arrow a b => exact left_arrow_path hole cut k left right d width bound flat a b miss
  | emptyRecord => exact left_record_path hole cut k left d width bound flat .emptyRecord rfl miss
  | recordField l v t => exact left_record_path hole cut k left d width bound flat (.recordField l v t) rfl miss

private theorem all_negative_roots (hole : Option (Head × Head)) (cut k : Nat)
    (left : CompletePos hole cut k) (right : CompleteNeg hole cut k)
    (safe : Below (cut+2) (holeNames hole))
    (s : MonoTy) (width : mass s < k+1) (bound : Below cut (TypeRelabel.names s))
    (flat : isAdditive s = false) (r : EndpointShape)
    (miss : ¬ Accepts (allExcept hole) s (r.ty .demand)) :
    ∃ test ∈ testsNeg cut (k+1) s, Negative (allExcept hole) cut r test ∧
      ¬ Accepts (allExcept hole) s (test.ty .demand) := by
  cases r with
  | never => exact ⟨.never,neg_base _ _ _ _ (by simp [baseNeg]),fun _ _ h => h,miss⟩
  | any => exact False.elim (miss (FunctionOrder.acceptsAny _ _))
  | int => exact neg_atom_case hole cut k s safe bound .int miss
  | bool => exact neg_atom_case hole cut k s safe bound .bool miss
  | unit => exact neg_atom_case hole cut k s safe bound .unit miss
  | nominal n => exact neg_atom_case hole cut k s safe bound (.nominal n) miss
  | arrow a b => exact right_arrow_path hole cut k right left s width bound flat a b miss
  | emptyRecord => exact right_record_path hole cut k right s width bound flat .emptyRecord rfl miss
  | recordField l v t => exact right_record_path hole cut k right s width bound flat (.recordField l v t) rfl miss

private theorem complete_tests (hole : Option (Head × Head)) (cut k : Nat)
    (safe : Below (cut+2) (holeNames hole)) :
    CompletePos hole cut k ∧ CompleteNeg hole cut k := by
  induction k with
  | zero => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k previous =>
    obtain ⟨left,right⟩ := previous
    constructor
    · intro d width bound r miss
      cases d with
      | inter a b =>
        obtain ⟨ha,hb⟩ := (below_append _ _ _).mp bound
        let c := allExcept hole
        by_cases yes : Accepts c (r.ty .producer) a
        · have no : ¬ Accepts c (r.ty .producer) b := fun h =>
            miss ((Order.accepts_inter_iff c _ a b).mpr ⟨yes,h⟩)
          obtain ⟨z,mem,keep,fail⟩ := left b (by (try simp [mass] at width); omega) hb r no
          exact ⟨z,List.mem_append_right _ (List.mem_append_right _ mem),keep,
            fun h => fail ((Order.accepts_inter_iff c _ a b).mp h).2⟩
        · obtain ⟨z,mem,keep,fail⟩ := left a (by (try simp [mass] at width); omega) ha r yes
          exact ⟨z,List.mem_append_right _ (List.mem_append_left _ mem),keep,
            fun h => fail ((Order.accepts_inter_iff c _ a b).mp h).1⟩
      | _ => exact all_positive_roots hole cut k left right safe _ width bound rfl r miss
    · intro s width bound r miss
      cases s with
      | union a b =>
        obtain ⟨ha,hb⟩ := (below_append _ _ _).mp bound
        let c := allExcept hole
        by_cases yes : Accepts c a (r.ty .demand)
        · have no : ¬ Accepts c b (r.ty .demand) := fun h =>
            miss ((Order.accepts_union_iff c a b _).mpr ⟨yes,h⟩)
          obtain ⟨z,mem,keep,fail⟩ := right b (by (try simp [mass] at width); omega) hb r no
          exact ⟨z,List.mem_append_right _ (List.mem_append_right _ mem),keep,
            fun h => fail ((Order.accepts_union_iff c a b _).mp h).2⟩
        · obtain ⟨z,mem,keep,fail⟩ := right a (by (try simp [mass] at width); omega) ha r yes
          exact ⟨z,List.mem_append_right _ (List.mem_append_left _ mem),keep,
            fun h => fail ((Order.accepts_union_iff c a b _).mp h).1⟩
      | _ => exact all_negative_roots hole cut k left right safe _ width bound rfl r miss

private def compareWith (cut : Nat) (s t : MonoTy) : Bool :=
  (testsNeg cut (mass s+1) s).all (fun r =>
    implies (compile t (r.ty .demand)) (compile s (r.ty .demand)))

private theorem compare_with_exact (cut : Nat) (s t : MonoTy)
    (namesS : Below cut (TypeRelabel.names s)) (namesT : Below cut (TypeRelabel.names t)) :
    compareWith cut s t = true ↔ Subtype s t := by
  constructor
  · intro result
    apply (subtype_bounded_holes s t cut ((below_append _ _ _).mpr ⟨namesS,namesT⟩)).mpr
    intro hole chosen d target
    apply (basis_exact (allExcept hole) s d).mpr
    intro r partOf
    have pass := (basis_exact (allExcept hole) t d).mp target r partOf
    apply Classical.byContradiction
    intro separates
    obtain ⟨v,listed,keep,miss⟩ := (complete_tests hole cut (mass s+1) (hole_below _ _ chosen)).2
      s (Nat.lt_succ_self _) namesS r separates
    have verified := (List.all_eq_true.mp result) v listed
    have implication := (implies_exact _ _).mp verified (allExcept hole)
    exact miss ((exact_in_table _ _ _).mp
      (implication ((exact_in_table _ _ _).mpr (keep t namesT pass))))
  · intro sub
    apply List.all_eq_true.mpr
    intro r _
    exact (subtype_via_plans s t).mp sub (r.ty .demand)

private def writtenNames (s t : MonoTy) : List Nat :=
  (TypeRelabel.names s++TypeRelabel.names t).eraseDups

private def packed (s t : MonoTy) : Relabel :=
  diagonal (packNames 0 (writtenNames s t))

/-- Enumerate only root tests and one failing path through the written
source. Regular subtrees in all other positions are filled by neutral
bounds. The algorithm never enumerates a Cartesian product of test
subtrees or a cast table. The shared prefix depends on the number of
distinct names, not their original numeric magnitude. -/
def check (s t : MonoTy) : Bool :=
  compareWith (writtenNames s t).length (relabelTy (packed s t) s) (relabelTy (packed s t) t)

theorem check_exact (s t : MonoTy) :
    check s t = true ↔ Subtype s t := by
  let ns := writtenNames s t
  let P := packNames 0 ns
  have safe (x : MonoTy) (side : ∀ n ∈ TypeRelabel.names x, n ∈ ns) :
      Below ns.length (TypeRelabel.names (relabelTy (diagonal P) x)) := by
    intro n seen
    rw [names_relabel] at seen
    obtain ⟨before,ok,rfl⟩ := List.mem_map.mp seen
    simpa [P] using (pack_names_correct 0 ns).2 before (side before ok)
  have hs := safe s (fun n seen => List.mem_eraseDups.mpr (List.mem_append_left _ seen))
  have ht := safe t (fun n seen => List.mem_eraseDups.mpr (List.mem_append_right _ seen))
  exact (compare_with_exact _ _ _ hs ht).trans (subtype_iff (packed s t) s t)

/-- Count the finite path tests used by the general checker.
This is not a bound on the types of open inference variables. -/
def testCount (s t : MonoTy) : Nat :=
  (testsNeg (writtenNames s t).length (mass (relabelTy (packed s t) s)+1)
    (relabelTy (packed s t) s)).length

private theorem fields_count {p : Polarity} (w : Nat)
    (consume : Nat × Ty Empty p → List EndpointShape)
    (budget : ∀ l t, (consume (l,t)).length ≤ w + w * mass t) (r : RecordTy Empty p) :
    w + ((writtenFields r).flatMap consume).length ≤ w * rowMass r := by
  cases r with
  | nil => simp [writtenFields,rowMass]
  | cons l v rest =>
    have hd := budget l v
    have tl := fields_count w consume budget rest
    simp only [writtenFields,List.flatMap_cons,List.length_append,rowMass,Nat.mul_add,Nat.mul_one]
    omega
termination_by sizeOf r
decreasing_by all_goals simp_wf; subst_vars; simp +arith

private def perNode (cut : Nat) : Nat := 2*cut+12

private theorem base_pos_count (cut : Nat) : (basePos cut).length = cut+10 := by
  simp [basePos,boundedHeads]

private theorem base_neg_count (cut : Nat) : (baseNeg cut).length = cut+10 := by
  simp [baseNeg,boundedHeads]

private theorem count_tests (cut k : Nat) :
    (∀ d : Demand, (testsPos cut k d).length ≤ perNode cut * mass d) ∧
    (∀ s : MonoTy, (testsNeg cut k s).length ≤ perNode cut * mass s) := by
  induction k with
  | zero => simp [testsPos,testsNeg]
  | succ k prev =>
    obtain ⟨left,right⟩ := prev
    have pBase := base_pos_count cut
    have nBase := base_neg_count cut
    have bound : cut+10 ≤ perNode cut := by simp [perNode]; omega
    constructor
    · intro d
      cases d with
      | inter l r =>
        have a := left l
        have b := left r
        simp only [testsPos,List.length_append,mass,Nat.mul_add,Nat.mul_one]
        omega
      | arrow l r =>
        change MonoTy at l
        let n := (ClosedCallDomain.normalize l).ty .producer
        have a := right n
        have b := left r
        have smaller := Nat.mul_le_mul_left (perNode cut) (normalize_comparison_mass l)
        change perNode cut * mass n ≤ perNode cut * mass l at smaller
        change _ ≤ perNode cut * (1 + mass l + mass r)
        simp only [testsPos,List.length_append,List.length_map,Nat.mul_add,Nat.mul_one]
        change (basePos cut).length + ((testsNeg cut k n).length+(testsPos cut k r).length) ≤ _
        omega
      | record fs =>
        have sum := fields_count (perNode cut)
          (fun x => fillPos cut x.1 none :: (testsPos cut k x.2).map (fun u => fillPos cut x.1 (some u)))
          (by
            intro l d
            have h := left d
            have unit : 1 ≤ perNode cut := by simp [perNode]
            simp only [List.length_cons,List.length_map]
            omega) fs
        simp only [testsPos,List.length_append,mass]
        omega
      | _ => simpa [testsPos,mass,pBase] using bound
    · intro s
      cases s with
      | union l r =>
        have a := right l
        have b := right r
        simp only [testsNeg,List.length_append,mass,Nat.mul_add,Nat.mul_one]
        omega
      | arrow l r =>
        change Demand at l
        have a := left l
        have b := right r
        change _ ≤ perNode cut * (1 + mass l + mass r)
        simp only [testsNeg,List.length_append,List.length_map,Nat.mul_add,Nat.mul_one]
        omega
      | record fs =>
        have sum := fields_count (perNode cut)
          (fun x => (testsNeg cut k x.2).map (lone x.1))
          (by intro l p; simp only [List.length_map]; exact Nat.le_trans (right p) (Nat.le_add_left _ _)) fs
        have setup : (baseNeg cut).length + (cut+1) ≤ perNode cut := by
          simp [perNode,nBase]; omega
        simp only [testsNeg,List.length_append,List.length_map,List.length_range,mass]
        omega
      | _ => simpa [testsNeg,mass,nBase] using bound

private theorem mass_le_node_count {p : Polarity} (x : Ty Empty p) :
    mass x ≤ GroundCheck.nodeCount x := by
  apply Ty.rec
    (motive_1 := fun _ t => mass t ≤ GroundCheck.nodeCount t)
    (motive_2 := fun _ r => rowMass r ≤ GroundCheck.fieldCount r) (t := x)
  all_goals intros
  all_goals simp only [mass,rowMass,GroundCheck.nodeCount,GroundCheck.fieldCount] <;> omega

/-- The number of emitted tests scales with one path through the written
source, not with all shapes of a given depth. This only bounds the number
of tests, not a wall-clock implementation cost. -/
theorem test_count_bound (s t : MonoTy) :
    testCount s t ≤ (2*(writtenNames s t).length+12) * GroundCheck.nodeCount s := by
  let q := relabelTy (packed s t) s
  have length := (count_tests (writtenNames s t).length (mass q+1)).2 q
  have massBound := mass_le_node_count q
  change mass q ≤ GroundCheck.nodeCount (relabelTy (packed s t) s) at massBound
  rw [relabel_nodeCount] at massBound
  exact Nat.le_trans length (Nat.mul_le_mul_left _ massBound)

#print axioms test_count_bound

/-- Retain the existing certified shortcut wherever it gives an answer.
The fallback for a closed comparison is now total and structural. -/
def checkFast (s t : MonoTy) : Bool :=
  match RecordDecision.check s t with
  | some answer => answer
  | none => check s t

theorem check_fast_exact (s t : MonoTy) :
    checkFast s t = true ↔ Subtype s t := by
  unfold checkFast
  cases compared : RecordDecision.check s t with
  | none => exact check_exact s t
  | some yes =>
    have within : RecordDecision.supported t = true := by
      change RecordDecision.rawSupported (ArrowUnion.prepare t) = true
      by_cases inside : RecordDecision.rawSupported (ArrowUnion.prepare t) = true
      · exact inside
      · simp [RecordDecision.check,inside] at compared
    simp only [← RecordDecision.check_exact s t within,compared,Option.some.injEq]

#print axioms checkFast
#print axioms check_fast_exact
def FitsAt (c : CastTable) (k : Nat) (p : MonoTy) (d : Demand) : Prop :=
  ∀ q : Probe, q.holdsAt CastTable.empty k d → q.holdsAt c k p

private theorem fits_at_union (c : CastTable) (k : Nat) (a b : MonoTy) (d : Demand) :
    FitsAt c k (.union a b) d ↔ FitsAt c k a d ∧ FitsAt c k b d := by
  constructor
  · intro yes
    constructor <;> intro q held
    · by_cases basic : q = .trivial
      · subst q; exact CastExtension.triv _ _ _
      have got := yes q held
      cases k <;> cases q <;> first | contradiction | exact got.1
    · by_cases basic : q = .trivial
      · subst q; exact CastExtension.triv _ _ _
      have got := yes q held
      cases k <;> cases q <;> first | contradiction | exact got.2
  · rintro ⟨l,r⟩ q seen
    by_cases basic : q = .trivial
    · subst q
      exact CastExtension.triv _ _ _
    have lhs := l q seen
    have rhs := r q seen
    cases k <;> cases q <;> first | contradiction | exact ⟨lhs,rhs⟩

private theorem fits_at_inter (c : CastTable) (k : Nat) (s : MonoTy) (d e : Demand) :
    FitsAt c k s (.inter d e) ↔ FitsAt c k s d ∧ FitsAt c k s e := by
  simp only [FitsAt,Order.demand_inter_probes,or_imp,forall_and]

private theorem fits_at_record (c : CastTable) (k : Nat) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand) :
    FitsAt c k (.record s) (.record d) ↔
      ∀ l v, CastExtension.fieldAt d l = some v →
        ∃ u, CastExtension.fieldAt s l = some u ∧ FitsAt c k u v := by
  constructor
  · intro h l v read
    obtain ⟨got,located,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp
      (h (.field l .trivial) ((CastExtension.holds_field _ _ _ _ _).mpr
        ⟨v,read,CastExtension.triv _ _ _⟩))
    refine ⟨got,located,?_⟩
    intro q needed
    obtain ⟨again,loc,seen⟩ := (CastExtension.holds_field _ _ _ _ _).mp
      (h (.field l q) ((CastExtension.holds_field _ _ _ _ _).mpr ⟨v,read,needed⟩))
    rw [located] at loc
    cases loc
    exact seen
  · intro every q seen
    cases q <;> try (cases k <;> exact seen)
    case field l test =>
      obtain ⟨v,rd,known⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
      obtain ⟨u,where_,fits⟩ := every l v rd
      exact (CastExtension.holds_field _ _ _ _ _).mpr ⟨u,where_,fits test known⟩

private theorem fits_at_call (c : CastTable) (k : Nat) (formal : Demand) (result arg : MonoTy)
    (out : Demand) :
    FitsAt c (k+1) (.arrow formal result) (.arrow arg out) ↔
      FitsAt c k ((ClosedCallDomain.normalize arg).ty .producer) formal ∧
      FitsAt c (k+1) result out := by
  constructor
  · intro all
    constructor
    · intro q seen
      have triv := CastExtension.triv CastTable.empty (k+1) out
      exact (all (.call ((ClosedCallDomain.normalize arg).ty .producer) .trivial)
        ⟨fun x accepted => (ClosedCallDomain.normalize_observations arg k x).mp accepted,triv⟩).1 q seen
    · intro q seen
      exact (all (.call .never q) ⟨fun x _ => FunctionOrder.neverProbe _ _ x,seen⟩).2
  · rintro ⟨fits,got⟩ q seen
    cases q <;> try exact seen
    case call actual more =>
      exact ⟨fun obs accepted => ClosedCallDomain.transport_at arg actual k seen.1 c obs (fits obs accepted),
        got more seen.2⟩

private theorem fits_at_head_mismatch (c : CastTable) (k : Nat) {s : MonoTy} {d : Demand} (q : Probe)
    (required : q.holdsAt CastTable.empty k d) (missing : ¬q.holdsAt c k s) : ¬ FitsAt c k s d :=
  fun ok => missing (ok q required)

private theorem fits_at_atom (c : CastTable) (k : Nat) (a b : Head) :
    FitsAt c k (headTy .producer a) (headTy .demand b) ↔ Accepts c (headTy .producer a) (headTy .demand b) := by
  rw [atomic_accepts]
  constructor
  · intro had
    exact (sees_atom _ _ _ _ _).mp
      (had (headProbe b) ((wants_atom .demand b k _).mpr (.inr rfl)))
  · intro pair q needed
    exact (atomic_accepts c a b).mpr pair k q needed

private theorem fits_at_zero_call (c : CastTable) (formal : Demand) (out expected : MonoTy)
    (d : Demand) :
    FitsAt c 0 (.arrow formal out) (.arrow expected d) ↔ FitsAt c 0 out d := by
  constructor
  · intro all q req
    exact (all (.call .never q) ⟨True.intro,req⟩).2
  · intro h q req
    cases q <;> try exact req
    case call a b => exact ⟨True.intro,h b req.2⟩


section

private def compileDepthAt : Nat → Nat → MonoTy → Demand → Plan
  | 0,_,_,_ => none
  | fuel+1,k,s,d =>
    match s,d with
    | .never,_ => noCast
    | .union a b,_ => both (compileDepthAt fuel k a d) (compileDepthAt fuel k b d)
    | _,.any => noCast
    | _,.inter a b => both (compileDepthAt fuel k s a) (compileDepthAt fuel k s b)
    | .arrow ip op,.arrow id od =>
      match k with
      | 0 => compileDepthAt fuel 0 op od
      | k+1 => both (compileDepthAt fuel k ((ClosedCallDomain.normalize id).ty .producer) ip)
          (compileDepthAt fuel (k+1) op od)
    | .record fs,.record gs =>
      collect (fieldPlan (compileDepthAt fuel k) fs gs) (GroundCheck.labels gs)
    | _,_ =>
      match atomic s,atomic d with
      | some a,some b => edge a b
      | _,_ => none

private theorem planned_depth_records (c : CastTable) (fuel k : Nat) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand)
    (ih : ∀ a b, mass a+mass b < fuel → (Holds c (compileDepthAt fuel k a b) ↔ FitsAt c k a b))
    (room : rowMass s+rowMass d < fuel+1) :
    Holds c (collect (fieldPlan (compileDepthAt fuel k) s d) (GroundCheck.labels d)) ↔
      (∀ l v, CastExtension.fieldAt d l = some v →
        ∃ u, CastExtension.fieldAt s l = some u ∧ FitsAt c k u v) := by
  rw [holds_collect]
  constructor
  · intro all l v seen
    have h := all l (GroundCheck.foundLabel d l v seen)
    cases got : CastExtension.fieldAt s l with
    | none => simp [fieldPlan,seen,got,Holds] at h
    | some a =>
      have x := field_mass s l a got
      have y := field_mass d l v seen
      exact ⟨a,rfl,(ih a v (by omega)).mp (by simpa only [fieldPlan,seen,got] using h)⟩
  · intro all l _
    cases seen : CastExtension.fieldAt d l with
    | none => simpa only [fieldPlan,seen] using holds_noCast c
    | some need =>
      obtain ⟨a,got,h⟩ := all l need seen
      have x := field_mass s l a got
      have y := field_mass d l need seen
      simpa only [fieldPlan,seen,got] using (ih a need (by omega)).mpr h

private theorem depth_plan_correct (c : CastTable) (fuel k : Nat) (s : MonoTy) (d : Demand)
    (room : mass s+mass d < fuel) :
    Holds c (compileDepthAt fuel k s d) ↔ FitsAt c k s d := by
  induction fuel generalizing s d k with
  | zero => omega
  | succ fuel ih =>
    cases s
    case never =>
      exact ⟨fun _ q _ => FunctionOrder.neverProbe _ _ q,fun _ => holds_noCast _⟩
    case param empty => exact nomatch empty
    case union a b =>
      simp only [mass] at room
      rw [compileDepthAt,holds_both,ih k a d (by omega),ih k b d (by omega),fits_at_union]
    all_goals cases d
    all_goals try (rename_i impossible; exact Empty.elim impossible)
    all_goals try solve
      | exact ⟨fun _ q h => FunctionOrder.acceptsAny c _ k q h,fun _ => holds_noCast _⟩
    all_goals try solve
      | have split (s : MonoTy) (a b : Demand)
          (eq : compileDepthAt (fuel+1) k s (.inter a b) =
            both (compileDepthAt fuel k s a) (compileDepthAt fuel k s b))
          (room : mass s + mass (.inter a b) < fuel+1) :
          Holds c (compileDepthAt (fuel+1) k s (.inter a b)) ↔ FitsAt c k s (.inter a b) := by
           simp only [mass] at room
           rw [eq,holds_both,ih k s a (by omega),ih k s b (by omega),fits_at_inter]
        apply split
        · rfl
        · assumption
    case arrow.arrow a b x y =>
      change Demand at a
      change MonoTy at x
      have shrink := normalize_comparison_mass x
      change (1 + @mass .demand a + @mass .producer b) +
        (1 + @mass .producer x + @mass .demand y) < fuel+1 at room
      cases k with
      | zero =>
        exact (ih 0 b y (by omega)).trans (fits_at_zero_call c a b x y).symm
      | succ k =>
        have left := ih k ((ClosedCallDomain.normalize x).ty .producer) a (by omega)
        have right := ih (k+1) b y (by omega)
        exact (holds_both c _ _).trans ((and_congr left right).trans (fits_at_call c k a b x y).symm)
    case record.record fs gs =>
      simp only [compileDepthAt,fits_at_record]
      exact planned_depth_records c fuel k fs gs (fun a b small => ih k a b small) room
    all_goals first
      | exact (holds_edge _ _ _).trans ((atomic_accepts _ _ _).symm.trans (fits_at_atom c k _ _).symm)
      | change False ↔ FitsAt c k _ _
        refine ⟨False.elim,?_⟩
        first
        | solve
          | apply fits_at_head_mismatch c k .records <;> cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply fits_at_head_mismatch c k .int <;> cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply fits_at_head_mismatch c k .bool <;> cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply fits_at_head_mismatch c k .unit <;> cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
        | solve
          | apply fits_at_head_mismatch c k (.call .never .trivial)
            · cases k
              · exact ⟨True.intro,CastExtension.triv CastTable.empty 0 _⟩
              · exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,CastExtension.triv CastTable.empty (_+1) _⟩
            · cases k <;> simp [Probe.holdsAt,Probe.step]
        | solve
          | rename_i i
            apply fits_at_head_mismatch c k (.nominal i) <;> cases k <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]

/-- Compile a closed comparison read at precisely the given depth.
A call at depth zero checks only its result, not its formal argument. -/
def compileAtDepth (k : Nat) (s : MonoTy) (d : Demand) : Plan :=
  compileDepthAt (mass s+mass d+1) k s d

theorem compile_at_depth_exact (c : CastTable) (k : Nat) (s : MonoTy) (d : Demand) :
    Holds c (compileAtDepth k s d) ↔ FitsAt c k s d :=
  depth_plan_correct c _ k s d (Nat.lt_succ_self _)

#print axioms compileAtDepth
#print axioms compile_at_depth_exact
end

section

/-- One written observation gives a finite positive formula in atomic cast
edges. A conjunction plan is a leaf; producer unions require both
observations and demand intersections can supply either observation. -/
inductive ProbeFormula where
  | leaf (edges : Plan)
  | both (a b : ProbeFormula)
  | either (a b : ProbeFormula)

def ProbeFormula.holds (c : CastTable) : ProbeFormula → Prop
  | .leaf plan => Holds c plan
  | .both a b => a.holds c ∧ b.holds c
  | .either a b => a.holds c ∨ b.holds c

private def atomicProbeHead : Probe → Option Head
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal i => some (.nominal i)
  | _ => none

def actualFormal {p : Polarity} (formal : Ty Empty p) : Demand :=
  match p with
  | .demand => formal
  | .producer => (normalizeDomain formal).ty .demand

private def compileObservedAt : {p : Polarity} → Nat → Nat → Ty Empty p → Probe → ProbeFormula
  | _,0,_,_,_ => .leaf none
  | _,fuel+1,k,t,q =>
    match q,t with
    | .trivial,_ | _,.never => .leaf noCast
    | _,.union a b => .both (compileObservedAt fuel k a q) (compileObservedAt fuel k b q)
    | _,.inter a b => .either (compileObservedAt fuel k a q) (compileObservedAt fuel k b q)
    | .records,.record _ => .leaf noCast
    | .field l sub,.record row =>
      match CastExtension.fieldAt row l with
      | none => .leaf none
      | some v => compileObservedAt fuel k v sub
    | .call actual result,.arrow formal out =>
      match k with
      | 0 => compileObservedAt fuel 0 out result
      | k+1 => .both (.leaf (compileAtDepth k actual (actualFormal formal)))
          (compileObservedAt fuel (k+1) out result)
    | _,_ =>
      match atomic t,atomicProbeHead q with
      | some h,some a => .leaf (edge h a)
      | _,_ => .leaf none

private theorem atomic_probe_formula (c : CastTable) (k fuel : Nat) (p : Polarity)
    (source : Head) (q : Probe) :
    (compileObservedAt (fuel+1) k (headTy p source) q).holds c ↔ q.holdsAt c k (headTy p source) := by
  cases q with
  | trivial => exact ⟨fun _ => CastExtension.triv _ _ _,fun _ => holds_noCast _⟩
  | int =>
    have h := (holds_edge c source .int).trans (sees_atom c p source .int k).symm
    cases source <;> exact h
  | bool =>
    have h := (holds_edge c source .bool).trans (sees_atom c p source .bool k).symm
    cases source <;> exact h
  | unit =>
    have h := (holds_edge c source .unit).trans (sees_atom c p source .unit k).symm
    cases source <;> exact h
  | nominal i =>
    have h := (holds_edge c source (.nominal i)).trans (sees_atom c p source (.nominal i) k).symm
    cases source <;> exact h
  | _ => cases source <;> cases k <;> rfl

theorem arbitrary_formal_normalizes (c : CastTable) (k : Nat) (actual : MonoTy)
    {p : Polarity} (formal : Ty Empty p) :
    FitsAt c k actual (actualFormal formal) ↔
      (∀ q : Probe, q.holdsAt CastTable.empty k formal → q.holdsAt c k actual) := by
  cases p with
  | demand => rfl
  | producer =>
    apply forall_congr'
    intro q
    have preservation : q.holdsAt CastTable.empty k formal ↔
        q.holdsAt CastTable.empty k ((normalizeDomain formal).ty .producer) :=
      normalizes_all_domain_types formal k q
    exact imp_congr_left (preservation.trans
      (endpoint_probes (normalizeDomain formal) .producer .demand _ _ _)).symm

private theorem compile_observed_correct (c : CastTable) (fuel k : Nat)
    {p : Polarity} (t : Ty Empty p) (q : Probe) (small : mass t<fuel) :
    (compileObservedAt fuel k t q).holds c ↔ q.holdsAt c k t := by
  induction fuel generalizing p t k q with
  | zero => omega
  | succ fuel ih =>
    by_cases triv : q = .trivial
    · subst q
      cases t <;> exact ⟨fun _ => CastExtension.triv _ _ _,fun _ => holds_noCast _⟩
    cases t with
    | param empty => exact nomatch empty
    | int => exact atomic_probe_formula c k fuel _ .int q
    | bool => exact atomic_probe_formula c k fuel _ .bool q
    | unit => exact atomic_probe_formula c k fuel _ .unit q
    | nominal f => exact atomic_probe_formula c k fuel _ (.nominal f) q
    | never => cases q <;> exact ⟨fun _ => FunctionOrder.neverProbe _ _ _,fun _ => holds_noCast _⟩
    | any => cases q <;> first | contradiction | (cases k <;> rfl)
    | union a b =>
      change 1 + mass a + mass b < fuel+1 at small
      have hx := ih k a q (by omega)
      have hy := ih k b q (by omega)
      cases q <;> first | contradiction | (cases k <;> exact and_congr hx hy)
    | inter a b =>
      change 1 + mass a + mass b < fuel+1 at small
      have hx := ih k a q (by omega)
      have hy := ih k b q (by omega)
      cases q <;> try contradiction
      all_goals exact (or_congr hx hy).trans (Order.demand_inter_probes _ _ _ _ _).symm
    | record row =>
      change rowMass row < fuel+1 at small
      cases q with
      | records => cases k <;> exact ⟨fun _ => True.intro,fun _ => holds_noCast _⟩
      | field label sub =>
        rw [CastExtension.holds_field]
        cases got : CastExtension.fieldAt row label with
        | none => simp [compileObservedAt,got,ProbeFormula.holds,Holds]
        | some v =>
          have later := field_mass row label v got
          simpa [compileObservedAt,got] using ih k v sub (by omega)
      | _ => first | contradiction | (cases k <;> rfl)
    | arrow formal out =>
      change 1 + mass formal + mass out < fuel+1 at small
      cases q with
      | call t q =>
        cases k with
        | zero =>
          exact (ih 0 out q (by omega)).trans ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
        | succ k =>
          exact and_congr ((compile_at_depth_exact c k t _).trans
            (arbitrary_formal_normalizes c k t formal)) (ih (k+1) out q (by omega))
      | _ => first | contradiction | (cases k <;> rfl)

def probeFormula {p : Polarity} (t : Ty Empty p) (k : Nat) (q : Probe) : ProbeFormula :=
  compileObservedAt (mass t+1) k t q

theorem probe_formula_exact (c : CastTable) {p : Polarity} (t : Ty Empty p) (k : Nat) (q : Probe) :
    (probeFormula t k q).holds c ↔ q.holdsAt c k t :=
  compile_observed_correct c _ k t q (Nat.lt_succ_self _)

private def ProbeFormula.branches : ProbeFormula → List (List (Head × Head))
  | .leaf none => []
  | .leaf (some pairs) => [pairs]
  | .both a b => a.branches.flatMap (fun left => b.branches.map (fun right => left++right))
  | .either a b => a.branches ++ b.branches

private theorem formula_branches (c : CastTable) (form : ProbeFormula) :
    form.holds c ↔ ∃ edges ∈ form.branches, Holds c (some edges) := by
  induction form with
  | leaf p => cases p <;> simp [ProbeFormula.branches,ProbeFormula.holds,Holds]
  | both a b ha hb =>
    change (a.holds c ∧ b.holds c) ↔ _
    rw [ha,hb]
    constructor
    · rintro ⟨⟨x,ax,reqX⟩,⟨y,by_,reqY⟩⟩
      exact ⟨x++y,List.mem_flatMap.mpr ⟨x,ax,List.mem_map.mpr ⟨y,by_,rfl⟩⟩,
        (List.forall_mem_append).mpr ⟨reqX,reqY⟩⟩
    · rintro ⟨all,found,req⟩
      obtain ⟨x,ax,fromY⟩ := List.mem_flatMap.mp found
      obtain ⟨y,by_,rfl⟩ := List.mem_map.mp fromY
      have sep := List.forall_mem_append.mp req
      exact ⟨⟨x,ax,sep.1⟩,⟨y,by_,sep.2⟩⟩
  | either a b ha hb =>
    change (a.holds c ∨ b.holds c) ↔ _
    rw [ha,hb]
    constructor
    · rintro (⟨x,ax,yes⟩ | ⟨y,by_,yes⟩)
      · exact ⟨x,List.mem_append_left _ ax,yes⟩
      · exact ⟨y,List.mem_append_right _ by_,yes⟩
    · rintro ⟨x,seen,yes⟩
      rcases List.mem_append.mp seen with l | r
      · exact .inl ⟨x,l,yes⟩
      · exact .inr ⟨x,r,yes⟩

private def ProbeFormula.implies (first second : ProbeFormula) : Bool :=
  first.branches.all (fun source => second.branches.any (fun out =>
    ClosedCastPlan.implies (some source) (some out)))

theorem ProbeFormula.implies_exact (first second : ProbeFormula) :
    first.implies second = true ↔ ∀ c, first.holds c → second.holds c := by
  constructor
  · intro says c opened
    obtain ⟨plan,present,pass⟩ := (formula_branches c first).mp opened
    obtain ⟨target,belongs,proved⟩ := List.any_eq_true.mp ((List.all_eq_true.mp says) plan present)
    exact (formula_branches c second).mpr ⟨target,belongs,(ClosedCastPlan.implies_exact _ _).mp proved c pass⟩
  · intro every
    apply List.all_eq_true.mpr
    intro plan present
    let min : CastTable := fun a b => (a,b) ∈ plan
    have fits : Holds min (some plan) := fun ⟨_,_⟩ mem => mem
    obtain ⟨target,belongs,responds⟩ := (formula_branches min second).mp
      (every min ((formula_branches min first).mpr ⟨plan,present,fits⟩))
    apply List.any_eq_true.mpr
    refine ⟨target,belongs,(ClosedCastPlan.implies_exact _ _).mpr ?_⟩
    intro c when
    exact fun ⟨a,b⟩ used => when (a,b) (responds (a,b) used)

/-- Exact paired-coherence check for a fixed probe and depth over every
cast table, including conjunctions or disjunctions of edge requirements.
The probe itself is not being quantified or enumerated by this function. -/
def checkProbePair (d : Demand) (p : MonoTy) (k : Nat) (q : Probe) : Bool :=
  (probeFormula p k q).implies (probeFormula d k q)

theorem check_probe_pair_exact (d : Demand) (p : MonoTy) (k : Nat) (q : Probe) :
    checkProbePair d p k q = true ↔ ∀ c : CastTable, q.holdsAt c k p → q.holdsAt c k d := by
  rw [checkProbePair,ProbeFormula.implies_exact]
  exact forall_congr' fun c => imp_congr (probe_formula_exact c p k q) (probe_formula_exact c d k q)

#print axioms probeFormula
#print axioms probe_formula_exact
#print axioms checkProbePair
#print axioms check_probe_pair_exact
end

section

private theorem product_branch_length {α : Type} (a b : List (List α)) :
    (a.flatMap (fun l => b.map (fun r => l ++ r))).length = a.length*b.length := by
  induction a with
  | nil => simp
  | cons h t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul,ih]
    omega

private def probeWeight {p : Polarity} (t : Ty Empty p) : Nat :=
  match p with
  | .producer => 1
  | .demand => mass t

private theorem probe_weight_pos {p : Polarity} (t : Ty Empty p) : 1 ≤ probeWeight t := by
  cases p
  · exact Nat.le_refl 1
  · exact mass_positive t

private theorem leaf_at_most_one (plan : Plan) : (ProbeFormula.leaf plan).branches.length ≤ 1 := by
  cases plan <;> simp [ProbeFormula.branches]

private theorem one_probe_alternatives (fuel k : Nat) {p : Polarity} (t : Ty Empty p) (q : Probe)
    (small : mass t < fuel) :
    (compileObservedAt fuel k t q).branches.length ≤ probeWeight t := by
  induction fuel generalizing k p t q with
  | zero => omega
  | succ fuel ih =>
    by_cases only : q = .trivial
    · subst q
      cases t <;> exact Nat.le_trans (leaf_at_most_one _) (probe_weight_pos _)
    cases t with
    | param no => exact nomatch no
    | union l r =>
      change 1 + mass l + mass r < fuel+1 at small
      have hl : (compileObservedAt fuel k l q).branches.length ≤ 1 := ih k l q (by omega)
      have hr : (compileObservedAt fuel k r q).branches.length ≤ 1 := ih k r q (by omega)
      have product := Nat.mul_le_mul hl hr
      cases q <;> try contradiction
      all_goals simpa only [compileObservedAt,ProbeFormula.branches,product_branch_length,probeWeight,Nat.one_mul] using product
    | inter l r =>
      change 1 + mass l + mass r < fuel+1 at small
      have hl : (compileObservedAt fuel k l q).branches.length ≤ mass l := ih k l q (by omega)
      have hr : (compileObservedAt fuel k r q).branches.length ≤ mass r := ih k r q (by omega)
      have total : (compileObservedAt fuel k l q).branches.length +
          (compileObservedAt fuel k r q).branches.length ≤ 1+mass l+mass r := by omega
      cases q <;> try contradiction
      all_goals simpa only [compileObservedAt,ProbeFormula.branches,List.length_append,probeWeight,mass] using total
    | record row =>
      cases q with
      | field l sub =>
        cases read : CastExtension.fieldAt row l with
        | none =>
          have zero : (ProbeFormula.leaf none).branches.length ≤ probeWeight (.record row) := by
            simp [ProbeFormula.branches]
          simpa [compileObservedAt,read] using zero
        | some v =>
          have lower := field_mass row l v read
          change rowMass row < fuel+1 at small
          have bound := ih k v sub (by omega)
          have total : probeWeight v ≤ probeWeight (.record row) := by
            cases p <;> simp [probeWeight,mass] <;> omega
          simpa [compileObservedAt,read] using Nat.le_trans bound total
      | _ => first | contradiction | exact Nat.le_trans (leaf_at_most_one _) (probe_weight_pos _)
    | arrow a b =>
      change 1 + mass a + mass b < fuel+1 at small
      have less : probeWeight b ≤ probeWeight (.arrow a b) := by
        cases p <;> simp [probeWeight,mass] <;> omega
      cases q with
      | call arg tail =>
        cases k with
        | zero => exact Nat.le_trans (ih 0 b tail (by omega)) less
        | succ k =>
          let w := compileAtDepth k arg (actualFormal a)
          have factors := Nat.mul_le_mul (leaf_at_most_one w) (ih (k+1) b tail (by omega))
          change (ProbeFormula.both (.leaf w) (compileObservedAt fuel (k+1) b tail)).branches.length ≤ _
          simp only [ProbeFormula.branches,product_branch_length]
          exact Nat.le_trans (by simpa using factors) less
      | _ => first | contradiction | exact Nat.le_trans (leaf_at_most_one _) (probe_weight_pos _)
    | _ =>
      cases q <;> first | contradiction | exact Nat.le_trans (leaf_at_most_one _) (probe_weight_pos _)

theorem demand_probe_alternatives (d : Demand) (k : Nat) (q : Probe) :
    (probeFormula d k q).branches.length ≤ GroundCheck.nodeCount d :=
  Nat.le_trans (one_probe_alternatives _ k d q (Nat.lt_succ_self _)) (mass_le_node_count d)

def omitCasts (holes : List (Head × Head)) : CastTable :=
  fun a b => (a,b) ∉ holes

private theorem nonholds_plan_has_absent (c : CastTable) (edges : List (Head × Head))
    (no : ¬ Holds c (some edges)) : ∃ e ∈ edges, ¬ c e.1 e.2 := by
  apply Classical.byContradiction
  intro everything
  exact no (fun p hit => Classical.byContradiction (fun absent => everything ⟨p,hit,absent⟩))

private theorem select_omissions (c : CastTable) (alternatives : List (List (Head × Head)))
    (no : ∀ l ∈ alternatives, ¬ Holds c (some l)) :
    ∃ holes : List (Head × Head), holes.length ≤ alternatives.length ∧
      (∀ e ∈ holes, ¬ c e.1 e.2) ∧
      ∀ l ∈ alternatives, ¬ Holds (omitCasts holes) (some l) := by
  induction alternatives with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons l r ih =>
    obtain ⟨e,present,absent⟩ := nonholds_plan_has_absent c l (no l List.mem_cons_self)
    obtain ⟨rest,size,never,splits⟩ := ih (fun a m => no a (List.mem_cons_of_mem _ m))
    refine ⟨e::rest,by simpa using size,?_,?_⟩
    · intro x seen
      rcases List.mem_cons.mp seen with rfl | later
      · exact absent
      · exact never x later
    · intro x branch solved
      rcases List.mem_cons.mp branch with rfl | later
      · exact solved e present List.mem_cons_self
      · apply splits x later
        intro y chosen con
        exact solved y chosen (List.mem_cons_of_mem _ con)

private theorem formula_monotone (c e : CastTable) (form : ProbeFormula)
    (more : ∀ a b, c a b → e a b) :
    form.holds c → form.holds e := by
  intro admitted
  obtain ⟨plan,member,holds⟩ := (formula_branches c form).mp admitted
  exact (formula_branches e form).mpr ⟨plan,member,fun ⟨a,b⟩ used => more a b (holds (a,b) used)⟩

/-- Every obstruction to coherence between a fixed producer and demand,
at any depth and with arbitrary written actual arguments, can be
exhibited by omitting at most one edge per demand observation branch.
Unlike subtyping, one omitted edge alone may not suffice. -/
theorem rejection_has_few_omissions (d : Demand) (p : MonoTy) (k : Nat) (q : Probe)
    (c : CastTable) (pass : q.holdsAt c k p) (failure : ¬ q.holdsAt c k d) :
    ∃ holes : List (Head × Head), holes.length ≤ GroundCheck.nodeCount d ∧
      q.holdsAt (omitCasts holes) k p ∧ ¬ q.holdsAt (omitCasts holes) k d := by
  have notAny : ∀ l ∈ (probeFormula d k q).branches, ¬ Holds c (some l) := by
    intro l listed fits
    exact failure ((probe_formula_exact c d k q).mp
      ((formula_branches c _).mpr ⟨l,listed,fits⟩))
  obtain ⟨holes,number,forbidden,block⟩ := select_omissions c _ notAny
  refine ⟨holes,Nat.le_trans number (demand_probe_alternatives d k q),?_,?_⟩
  · apply (probe_formula_exact _ p k q).mp
    apply formula_monotone c _ _ _ ((probe_formula_exact c p k q).mpr pass)
    intro a b allowed forbiddenNow
    exact forbidden (a,b) forbiddenNow allowed
  · intro impossible
    obtain ⟨l,chosen,seen⟩ := (formula_branches _ _).mp ((probe_formula_exact _ d k q).mpr impossible)
    exact block l chosen seen

theorem coherence_bounded_omissions (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ (holes : List (Head × Head)), holes.length ≤ GroundCheck.nodeCount d →
      ∀ k (q : Probe), q.holdsAt (omitCasts holes) k p → q.holdsAt (omitCasts holes) k d := by
  constructor
  · intro every holes _ k q h
    exact every _ k q h
  · intro tests c k q h
    apply Classical.byContradiction
    intro bad
    obtain ⟨holes,size,yes,no⟩ := rejection_has_few_omissions d p k q c h bad
    exact no (tests holes size k q yes)

#print axioms demand_probe_alternatives
#print axioms coherence_bounded_omissions
end

section
open TypeRelabel

private def castPairPalette (width : Nat) : List (Head × Head) :=
  (boundedHeads width).flatMap (fun a => (boundedHeads width).map (fun b => (a,b)))

private def omissionNames (edges : List (Head × Head)) : List Nat :=
  edges.flatMap (fun e => holeNames (some e))

private theorem omission_names_length (edges : List (Head × Head)) :
    (omissionNames edges).length ≤ 2*edges.length := by
  induction edges with
  | nil => simp [omissionNames]
  | cons e rest ih =>
    have h := hole_names_length (some e)
    simp only [omissionNames,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    change (omissionNames rest).length ≤ 2*rest.length at ih
    change (holeNames (some e)).length + (omissionNames rest).length ≤ 2*rest.length+2
    omega

private theorem pulls_omissions (R : Relabel) (holes : List (Head × Head)) :
    R.pull (omitCasts (holes.map (relabelPair R))) = omitCasts holes := by
  funext a b
  apply propext
  apply not_congr
  constructor
  · intro h
    obtain ⟨e,inOriginal,equal⟩ := List.mem_map.mp h
    have original : e=(a,b) := (same_moved_pair R e (a,b)).mp equal
    subst e
    exact inOriginal
  · intro h
    exact List.mem_map.mpr ⟨(a,b),h,rfl⟩

private theorem mapped_omissions_fit (cut N : Nat) (holes : List (Head × Head))
    (small : holes.length ≤ N) :
    let r := diagonal (packNames cut (omissionNames holes))
    ∀ e ∈ holes.map (relabelPair r), e ∈ castPairPalette (cut+2*N) := by
  intro r e included
  obtain ⟨pair,used,rfl⟩ := List.mem_map.mp included
  rcases pair with ⟨a,b⟩
  let perm := packNames cut (omissionNames holes)
  have size := omission_names_length holes
  have pack := (pack_names_correct cut (omissionNames holes)).2
  have validA : r.head a ∈ boundedHeads (cut+2*N) := by
    apply moved_head_in cut (2*N) perm a
    intro n mem
    have recorded : n ∈ omissionNames holes := List.mem_flatMap.mpr
      ⟨(a,b),used,List.mem_append_left _ mem⟩
    have bound := pack n recorded
    dsimp [perm]
    omega
  have validB : r.head b ∈ boundedHeads (cut+2*N) := by
    apply moved_head_in cut (2*N) perm b
    intro n mem
    have recorded : n ∈ omissionNames holes := List.mem_flatMap.mpr
      ⟨(a,b),used,List.mem_append_right _ mem⟩
    have bound := pack n recorded
    dsimp [perm]
    omega
  exact List.mem_flatMap.mpr ⟨_,validA,List.mem_map.mpr ⟨_,validB,rfl⟩⟩

private theorem coherence_fixed_palette (cut : Nat) (d : Demand) (p : MonoTy)
    (smallD : Below cut (TypeRelabel.names d)) (smallP : Below cut (TypeRelabel.names p)) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ (holes : List (Head × Head)), holes.length ≤ GroundCheck.nodeCount d →
      (∀ e ∈ holes, e ∈ castPairPalette (cut+2*GroundCheck.nodeCount d)) →
      ∀ k (q : Probe), q.holdsAt (omitCasts holes) k p → q.holdsAt (omitCasts holes) k d := by
  constructor
  · intro all holes _ _ k q passed
    exact all (omitCasts holes) k q passed
  · intro test
    apply (coherence_bounded_omissions d p).mpr
    intro holes size k q raw
    let pi := packNames cut (omissionNames holes)
    let R := diagonal pi
    let moved := holes.map (relabelPair R)
    have every := mapped_omissions_fit cut (GroundCheck.nodeCount d) holes size
    have equal : R.pull (omitCasts moved) = omitCasts holes := pulls_omissions R holes
    have stableD : relabelTy R d = d := ty_fixed d pi (fun i mem =>
      (pack_names_correct cut (omissionNames holes)).1 i (smallD i mem))
    have stableP : relabelTy R p = p := ty_fixed p pi (fun i mem =>
      (pack_names_correct cut (omissionNames holes)).1 i (smallP i mem))
    have passes : (relabelProbe R q).holdsAt (omitCasts moved) k p := by
      rw [← stableP]
      apply (holds_iff R _ k p q).mpr
      rw [equal]
      exact raw
    have holds := test moved (by simpa [moved] using size) every k _ passes
    rw [← stableD] at holds
    have original := (holds_iff R _ k d q).mp holds
    rw [equal] at original
    exact original

private def pairNames (d : Demand) (p : MonoTy) : List Nat :=
  (TypeRelabel.names d ++ TypeRelabel.names p).eraseDups

def coherencePacking (d : Demand) (p : MonoTy) : Relabel :=
  diagonal (packNames 0 (pairNames d p))

/-- The finite alphabet of possible omitted directed edges for a fixed
paired comparison after bumping its written names into a dense prefix. -/
def coherencePalette (d : Demand) (p : MonoTy) : List (Head × Head) :=
  castPairPalette ((pairNames d p).length+2*GroundCheck.nodeCount d)

/-- All casts in paired coherence can be replaced by a finite alphabet
of finite omission lists of uniformly bounded length. Only the probe
and its depth remain quantified; this is not a type inference solver. -/
theorem coherence_finite_cast_palette (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ (holes : List (Head × Head)), holes.length ≤ GroundCheck.nodeCount d →
      (∀ e ∈ holes, e ∈ coherencePalette d p) →
      ∀ k (q : Probe),
        q.holdsAt (omitCasts holes) k (relabelTy (coherencePacking d p) p) →
        q.holdsAt (omitCasts holes) k (relabelTy (coherencePacking d p) d) := by
  let ns := pairNames d p
  let pi := packNames 0 ns
  let R := diagonal pi
  have safe {mode : Polarity} (t : Ty Empty mode) (used : ∀ l ∈ TypeRelabel.names t, l∈ns) :
      Below ns.length (TypeRelabel.names (relabelTy R t)) := by
    intro n seen
    change n ∈ TypeRelabel.names (relabelTy (diagonal pi) t) at seen
    rw [names_relabel] at seen
    obtain ⟨former,showed,rfl⟩ := List.mem_map.mp seen
    simpa [pi] using (pack_names_correct 0 ns).2 former (used former showed)
  have ds := safe d (fun l seen => List.mem_eraseDups.mpr (List.mem_append_left _ seen))
  have ps := safe p (fun l seen => List.mem_eraseDups.mpr (List.mem_append_right _ seen))
  have nodes : GroundCheck.nodeCount (relabelTy R d) = GroundCheck.nodeCount d := relabel_nodeCount R d
  exact (TypeRelabel.coherence_iff R d p).symm.trans (by
    simpa only [nodes,coherencePalette,coherencePacking] using
      (coherence_fixed_palette ns.length (relabelTy R d) (relabelTy R p) ds ps))

#print axioms coherence_finite_cast_palette
end

section

/-- Path length of a probe, excluding actual argument types carried
at calls. Field and result observations are the only path continuations. -/
def observationSpine : Probe → Nat
  | .field _ tail | .call _ tail => 1+observationSpine tail
  | _ => 0

def trimObservation : Nat → Probe → Probe
  | 0,_ => .trivial
  | k+1,.field l q => .field l (trimObservation k q)
  | k+1,.call a q => .call a (trimObservation k q)
  | _+1,q => q

theorem trimmed_spine_le (n : Nat) (q : Probe) : observationSpine (trimObservation n q) ≤ n := by
  induction n generalizing q with
  | zero => simp [trimObservation,observationSpine]
  | succ n ih =>
    cases q with
    | field l q =>
      have smaller := ih q
      simp [trimObservation,observationSpine]
      omega
    | call a q =>
      have smaller := ih q
      simp [trimObservation,observationSpine]
      omega
    | _ => simp [trimObservation,observationSpine]

private theorem trim_observation_preserves (c : CastTable) (fuel n k : Nat) {p : Polarity}
    (t : Ty Empty p) (q : Probe) (small : mass t<fuel) (width : mass t≤n) :
    (trimObservation n q).holdsAt c k t ↔ q.holdsAt c k t := by
  induction fuel generalizing n k p t q with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      have contradiction := mass_positive t
      omega
    | succ n =>
      cases t with
      | param x => exact nomatch x
      | union l r =>
        change 1+mass l+mass r<fuel+1 at small
        change 1+mass l+mass r≤n+1 at width
        have hl := ih (n+1) k l q (by omega) (by omega)
        have hr := ih (n+1) k r q (by omega) (by omega)
        cases q <;> cases k <;> first
        | rfl
        | exact and_congr hl hr
      | inter l r =>
        change 1+mass l+mass r<fuel+1 at small
        change 1+mass l+mass r≤n+1 at width
        rw [Order.demand_inter_probes,Order.demand_inter_probes]
        exact or_congr (ih (n+1) k l q (by omega) (by omega))
          (ih (n+1) k r q (by omega) (by omega))
      | record fs =>
        change rowMass fs<fuel+1 at small
        change rowMass fs≤n+1 at width
        cases q with
        | field label sub =>
          change (Probe.field label (trimObservation n sub)).holdsAt c k (.record fs) ↔ _
          rw [CastExtension.holds_field,CastExtension.holds_field]
          constructor
          · rintro ⟨v,found,pass⟩
            have smaller := field_mass fs label v found
            exact ⟨v,found,(ih n k v sub (by omega) (by omega)).mp pass⟩
          · rintro ⟨v,found,pass⟩
            have smaller := field_mass fs label v found
            exact ⟨v,found,(ih n k v sub (by omega) (by omega)).mpr pass⟩
        | _ => cases k <;> rfl
      | arrow a b =>
        change 1+mass a+mass b<fuel+1 at small
        change 1+mass a+mass b≤n+1 at width
        cases q with
        | call input result =>
          have recursion := ih n k b result (by omega) (by omega)
          cases k <;> exact and_congr Iff.rfl recursion
        | _ => cases k <;> rfl
      | _ => cases q <;> cases k <;> rfl

theorem observation_path_bound (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ c k (q : Probe), observationSpine q ≤ max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p) →
      q.holdsAt c k p → q.holdsAt c k d := by
  constructor
  · intro all c k q _ yes
    exact all c k q yes
  · intro bounded c k q yes
    let n := max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p)
    have pFits : mass p ≤ n := Nat.le_trans (mass_le_node_count p) (Nat.le_max_right _ _)
    have dFits : mass d ≤ n := Nat.le_trans (mass_le_node_count d) (Nat.le_max_left _ _)
    have onP := trim_observation_preserves c (mass p+1) n k p q (by omega) pFits
    have onD := trim_observation_preserves c (mass d+1) n k d q (by omega) dFits
    exact onD.mp (bounded c k (trimObservation n q) (trimmed_spine_le n q) (onP.mpr yes))

#print axioms observationSpine
#print axioms trimObservation
#print axioms observation_path_bound
end
/-- A bound depending on *either fixed side* is sufficient, even when
the other side is an arbitrarily large probe argument. -/
theorem fits_at_either_horizon (c : CastTable) (k : Nat) :
    ∀ (s : MonoTy) (d : Demand), (mass s < k ∨ mass d < k) →
      (FitsAt c k s d ↔ Accepts c s d) := by
  induction k with
  | zero =>
    intro s d impossible
    omega
  | succ k previous =>
    have whole : ∀ fuel (s : MonoTy) (d : Demand), mass s+mass d < fuel →
        (mass s < k+1 ∨ mass d < k+1) → (FitsAt c (k+1) s d ↔ Accepts c s d) := by
      intro fuel
      induction fuel with
      | zero => intro s d no; omega
      | succ fuel ih =>
        intro s d room deep
        cases s
        case param impossible => exact nomatch impossible
        case never =>
          exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun yes q seen => yes (k+1) q seen⟩
        case union l r =>
          simp only [mass] at room deep
          rw [fits_at_union,Order.accepts_union_iff,ih l d (by omega) (by omega),ih r d (by omega) (by omega)]
        all_goals cases d
        all_goals try (rename_i impossible; exact Empty.elim impossible)
        all_goals try solve
          | exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun yes q seen => yes (k+1) q seen⟩
        all_goals try solve
          | have split (s : MonoTy) (a b : Demand)
              (one : mass s + mass (.inter a b) < fuel+1) (depth : mass s<k+1 ∨ mass (.inter a b)<k+1) :
                FitsAt c (k+1) s (.inter a b) ↔ Accepts c s (.inter a b) := by
                simp only [mass] at one depth
                rw [fits_at_inter,Order.accepts_inter_iff,ih s a (by omega) (by omega),ih s b (by omega) (by omega)]
            exact split _ _ _ room deep
        case arrow.arrow a b ar ret =>
          change Demand at a
          change MonoTy at ar
          have normSize := normalize_comparison_mass ar
          change (1 + @mass .demand a + @mass .producer b) +
            (1 + @mass .producer ar + @mass .demand ret) < fuel+1 at room
          change (1 + @mass .demand a + @mass .producer b < k+1 ∨
            1 + @mass .producer ar + @mass .demand ret < k+1) at deep
          have x := previous ((ClosedCallDomain.normalize ar).ty .producer) a (by omega)
          have y := ih b ret (by omega) (by omega)
          exact (fits_at_call _ _ _ _ _ _).trans ((and_congr x y).trans (accepts_cast_arrow_iff _ _ _ _ _).symm)
        case record.record a b =>
          rw [fits_at_record,cast_record_iff]
          constructor
          · intro got label need listed
            obtain ⟨value,read,holds⟩ := got label need listed
            have v := field_mass a label value read
            have w := field_mass b label need listed
            change rowMass a + rowMass b < fuel+1 at room
            change rowMass a < k+1 ∨ rowMass b < k+1 at deep
            exact ⟨value,read,(ih value need (by omega) (by omega)).mp holds⟩
          · intro got label need listed
            obtain ⟨value,read,holds⟩ := got label need listed
            have v := field_mass a label value read
            have w := field_mass b label need listed
            change rowMass a + rowMass b < fuel+1 at room
            change rowMass a < k+1 ∨ rowMass b < k+1 at deep
            exact ⟨value,read,(ih value need (by omega) (by omega)).mpr holds⟩
        all_goals first
          | exact fits_at_atom c (k+1) .int .int
          | exact fits_at_atom c (k+1) .int .bool
          | exact fits_at_atom c (k+1) .int .unit
          | rename_i i; exact fits_at_atom c (k+1) .int (.nominal i)
          | rename_i i; exact fits_at_atom c (k+1) (.nominal i) .int
          | exact fits_at_atom c (k+1) .bool .int
          | exact fits_at_atom c (k+1) .bool .bool
          | exact fits_at_atom c (k+1) .bool .unit
          | rename_i i; exact fits_at_atom c (k+1) .bool (.nominal i)
          | rename_i i; exact fits_at_atom c (k+1) (.nominal i) .bool
          | exact fits_at_atom c (k+1) .unit .int
          | exact fits_at_atom c (k+1) .unit .bool
          | exact fits_at_atom c (k+1) .unit .unit
          | rename_i i; exact fits_at_atom c (k+1) .unit (.nominal i)
          | rename_i i; exact fits_at_atom c (k+1) (.nominal i) .unit
          | rename_i a b; exact fits_at_atom c (k+1) (.nominal a) (.nominal b)
          | refine ⟨fun h => False.elim ?_,fun all q y => all (k+1) q y⟩
            first
            | solve
              | refine (fits_at_head_mismatch c (k+1) .records ?_ ?_) h <;>
                  simp [Probe.holdsAt,Probe.step,CastTable.empty]
            | solve
              | refine (fits_at_head_mismatch c (k+1) .int ?_ ?_) h <;>
                  simp [Probe.holdsAt,Probe.step,CastTable.empty]
            | solve
              | refine (fits_at_head_mismatch c (k+1) .bool ?_ ?_) h <;>
                  simp [Probe.holdsAt,Probe.step,CastTable.empty]
            | solve
              | refine (fits_at_head_mismatch c (k+1) .unit ?_ ?_) h <;>
                  simp [Probe.holdsAt,Probe.step,CastTable.empty]
            | solve
              | refine (fits_at_head_mismatch c (k+1) (.call .never .trivial) ?_ ?_) h
                · exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,CastExtension.triv CastTable.empty (k+1) _⟩
                · simp [Probe.holdsAt,Probe.step]
            | solve
              | rename_i f
                refine (fits_at_head_mismatch c (k+1) (.nominal f) ?_ ?_) h <;>
                  simp [Probe.holdsAt,Probe.step,CastTable.empty]
    intro s d hd
    exact whole (mass s+mass d+1) s d (Nat.lt_succ_self _) hd

#print axioms fits_at_either_horizon
private def StableTy {p : Polarity} (t : Ty Empty p) : Prop :=
  ∀ c k l, mass t < k → mass t < l →
    ∀ q : Probe, q.holdsAt c k t ↔ q.holdsAt c l t

private def StableRow {p : Polarity} (row : RecordTy Empty p) : Prop :=
  ∀ c k l, rowMass row < k → rowMass row < l →
    ∀ f (q : Probe), (Probe.field f q).holdsAt c k (.record row) ↔
      (Probe.field f q).holdsAt c l (.record row)

private theorem compare_known_at (c : CastTable) {p : Polarity} (d : Ty Empty p) (arg : MonoTy)
    (k l : Nat) (hk : mass d < k) (hl : mass d < l) :
    (∀ q : Probe, q.holdsAt CastTable.empty k d → q.holdsAt c k arg) ↔
    (∀ q : Probe, q.holdsAt CastTable.empty l d → q.holdsAt c l arg) := by
  cases p with
  | demand =>
    exact (fits_at_either_horizon c k arg d (.inr hk)).trans
      (fits_at_either_horizon c l arg d (.inr hl)).symm
  | producer =>
    let r := ClosedCallDomain.normalize d
    have bound : mass (r.ty .demand) ≤ mass d :=
      Nat.le_trans ((endpoint_mass (normalizeDomain d)).1 .demand) (normalized_mass d)
    have eq (depth : Nat) : ∀ q : Probe, q.holdsAt CastTable.empty depth d ↔
          q.holdsAt CastTable.empty depth (r.ty .demand) :=
      fun q => (ClosedCallDomain.normalize_observations _ _ _).trans
        (endpoint_probes (normalizeDomain d) .producer .demand _ _ _)
    have fromEquality (depth : Nat) :
        (∀ q : Probe, q.holdsAt CastTable.empty depth d → q.holdsAt c depth arg) ↔
        FitsAt c depth arg (r.ty .demand) :=
      forall_congr' fun q => imp_congr_left (eq depth q)
    exact (fromEquality k).trans
      ((fits_at_either_horizon c k arg _ (.inr (by omega))).trans
        ((fits_at_either_horizon c l arg _ (.inr (by omega))).symm.trans (fromEquality l).symm))

/-- The fixed type bounds the relevant depth even when a probe carries
arbitrary arguments. This does not bound probe shape or cast names. -/
theorem probe_depth_stable_on_fixed_type {p : Polarity} (t : Ty Empty p) : StableTy t := by
  apply Ty.rec (motive_1 := fun _ t => StableTy t) (motive_2 := fun _ r => StableRow r) (t := t)
  case param => intro _ name; exact nomatch name
  case arrow =>
    intro mode formal value _ forVal
    intro c k l hl hr q
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        have nk : 1+mass formal+mass value < k+1 := hl
        have nl : 1+mass formal+mass value < l+1 := hr
        cases q <;> try rfl
        case call argument result =>
          exact and_congr (compare_known_at c formal argument k l (by omega) (by omega))
            (forVal c (k+1) (l+1) (by omega) (by omega) result)
  case union =>
    intro a b left right c k l smallK smallL q
    simp only [mass] at smallK smallL
    have hL := left c k l (by omega) (by omega) q
    have hR := right c k l (by omega) (by omega) q
    cases k <;> cases l <;> cases q <;> first | rfl | exact and_congr hL hR
  case inter =>
    intro a b left right c k l smallK smallL q
    simp only [mass] at smallK smallL
    have hl := left c k l (by omega) (by omega) q
    have hr := right c k l (by omega) (by omega) q
    rw [Order.demand_inter_probes,Order.demand_inter_probes]
    exact or_congr hl hr
  case record =>
    intro mode fields entire c k l sk sl q
    cases q <;> try (cases k <;> cases l <;> rfl)
    case field l' test => exact entire c k l sk sl l' test
  case nil =>
    intro p c k l _ _ label q
    cases k <;> cases l <;> rfl
  case cons =>
    intro m key value tail ih tailIH c k l sk sl sought q
    change 1 + mass value + rowMass tail < k at sk
    change 1 + mass value + rowMass tail < l at sl
    by_cases same : key=sought
    · subst sought
      simp only [CastExtension.holds_field,CastExtension.fieldAt,ite_true,Option.some.injEq,
        exists_eq_left']
      exact ih c k l (by omega) (by omega) q
    · have smaller := tailIH c k l (by omega) (by omega) sought q
      rw [CastExtension.holds_field,CastExtension.holds_field] at smaller ⊢
      simpa only [CastExtension.fieldAt,same,ite_false] using smaller
  all_goals intro p
  all_goals try (intro n c k l _ _ q; cases k <;> cases l <;> cases q <;> rfl)
  all_goals intro c k l _ _ q; cases k <;> cases l <;> cases q <;> rfl

#print axioms probe_depth_stable_on_fixed_type

def coherenceHorizon (d : Demand) (p : MonoTy) : Nat := max (mass d) (mass p)+1

/-- All arbitrary probes and tables are retained; only the observation
depth is bounded. This is the relation used for pairing an assignment,
not the frozen all-demand producer subtyping relation. -/
theorem coherence_at_finite_depth (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
      ∀ c k, k ≤ coherenceHorizon d p →
        ∀ q : Probe, q.holdsAt c k p → q.holdsAt c k d := by
  constructor
  · intro every c k _ q h
    exact every c k q h
  · intro bounded c k q fromValue
    let n := coherenceHorizon d p
    by_cases within : k ≤ n
    · exact bounded c k within q fromValue
    · have dSmall : mass d < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have pSmall : mass p < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
      have pSame := probe_depth_stable_on_fixed_type p c n k pSmall (by omega) q
      have dSame := probe_depth_stable_on_fixed_type d c n k dSmall (by omega) q
      exact dSame.mp (bounded c n (Nat.le_refl _) q (pSame.mpr fromValue))

#print axioms coherence_at_finite_depth
section

/-- Uniform simultaneous bounds on cast choices, unfolding depth, and
the observation's field/call-result spine. The actual types carried by
call probes are still arbitrary. No closed-coherence decider follows
until those arguments have been reduced as well. -/
theorem coherence_three_bounds (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ (holes : List (Head × Head)), holes.length ≤ GroundCheck.nodeCount d →
      (∀ e ∈ holes, e ∈ coherencePalette d p) →
      ∀ k, k ≤ max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p)+1 →
      ∀ q : Probe, observationSpine q ≤ max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p) →
        q.holdsAt (omitCasts holes) k (TypeRelabel.relabelTy (coherencePacking d p) p) →
        q.holdsAt (omitCasts holes) k (TypeRelabel.relabelTy (coherencePacking d p) d) := by
  constructor
  · intro all holes cap names k _ q _ checked
    exact (coherence_finite_cast_palette d p).mp all holes cap names k q checked
  · intro tests
    apply (coherence_finite_cast_palette d p).mpr
    intro holes cap names k q checked
    let R := coherencePacking d p
    let P := TypeRelabel.relabelTy R p
    let D := TypeRelabel.relabelTy R d
    let c := omitCasts holes
    let n := max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p)
    have mP : mass P ≤ n := by
      have size := mass_le_node_count P
      change mass P ≤ GroundCheck.nodeCount (TypeRelabel.relabelTy R p) at size
      rw [TypeRelabel.relabel_nodeCount] at size
      exact Nat.le_trans size (Nat.le_max_right _ _)
    have mD : mass D ≤ n := by
      have size := mass_le_node_count D
      change mass D ≤ GroundCheck.nodeCount (TypeRelabel.relabelTy R d) at size
      rw [TypeRelabel.relabel_nodeCount] at size
      exact Nat.le_trans size (Nat.le_max_left _ _)
    let thin := trimObservation n q
    have Spine := trimmed_spine_le n q
    have reduceP (depth : Nat) : thin.holdsAt c depth P ↔ q.holdsAt c depth P :=
      trim_observation_preserves c (mass P+1) n depth P q (Nat.lt_succ_self _) mP
    have reduceD (depth : Nat) : thin.holdsAt c depth D ↔ q.holdsAt c depth D :=
      trim_observation_preserves c (mass D+1) n depth D q (Nat.lt_succ_self _) mD
    by_cases h : k≤n+1
    · exact (reduceD k).mp (tests holes cap names k h thin Spine ((reduceP k).mpr checked))
    · have moveP := probe_depth_stable_on_fixed_type P c k (n+1) (by omega) (by omega) q
      have moveD := probe_depth_stable_on_fixed_type D c (n+1) k (by omega) (by omega) q
      have passes := (reduceP (n+1)).mpr (moveP.mp checked)
      have accepted := tests holes cap names (n+1) (Nat.le_refl _) thin Spine passes
      exact moveD.mp ((reduceD (n+1)).mp accepted)

#print axioms coherence_three_bounds
end

section

private abbrev piecesObserve (k : Nat) (q : Probe) (s : List EndpointShape) :=
  ∃ p ∈ s, q.holdsAt CastTable.empty k (p.ty .demand)

private theorem demand_any_probe_trivial (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (.any : Demand)) :
    q = .trivial := by
  cases k <;> cases q <;> first | rfl | contradiction

private def callFormal (k : Nat) (actual written : MonoTy) : Prop :=
  match k with
  | 0 => True
  | k+1 => ∀ q : Probe, q.holdsAt CastTable.empty k written → q.holdsAt CastTable.empty k actual

private theorem call_probe_at (k : Nat) (arg actual : MonoTy) (out : Demand) (q : Probe) :
    (Probe.call actual q).holdsAt CastTable.empty k (.arrow arg out : Demand) ↔
      callFormal k actual arg ∧ q.holdsAt CastTable.empty k out := by
  cases k <;> rfl

private theorem call_formal_unchanged (k : Nat) (actual arg : MonoTy) :
    callFormal k actual arg ↔ callFormal k actual ((normalizeDomain arg).ty .producer) := by
  cases k with
  | zero => rfl
  | succ k =>
    apply forall_congr'
    intro q
    exact imp_congr_left (ClosedCallDomain.normalize_observations arg k q)

private theorem arrow_pieces_probe (k : Nat) (arg : MonoTy) (out : Demand) (items : List EndpointShape)
    (exactOut : ∀ q, q.holdsAt CastTable.empty k out ↔ piecesObserve k q items) (q : Probe) :
    q.holdsAt CastTable.empty k (.arrow arg out : Demand) ↔
      piecesObserve k q (arrowPieces (normalizeDomain arg) items) := by
  cases q with
  | trivial => exact ⟨fun _ => ⟨_,List.mem_cons_self,CastExtension.triv _ _ _⟩,
      fun _ => CastExtension.triv _ _ _⟩
  | call a q =>
    let argN := normalizeDomain arg
    rw [call_probe_at]
    constructor
    · rintro ⟨formal,result⟩
      obtain ⟨r,hit,okay⟩ := (exactOut q).mp result
      exact ⟨.arrow argN r,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hit,rfl⟩),
        (call_probe_at k (argN.ty .producer) a (r.ty .demand) q).mpr
          ⟨(call_formal_unchanged k a arg).mp formal,okay⟩⟩
    · rintro ⟨p,found,seen⟩
      have range : ∃ r, (r=.any ∨ r∈items) ∧ p = .arrow argN r := by
        rcases List.mem_cons.mp found with rfl | tail
        · exact ⟨.any,.inl rfl,rfl⟩
        · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp tail
          exact ⟨r,.inr hit,rfl⟩
      obtain ⟨r,loc,rfl⟩ := range
      obtain ⟨fit,ret⟩ := (call_probe_at k (argN.ty .producer) a (r.ty .demand) q).mp seen
      refine ⟨(call_formal_unchanged k a arg).mpr fit,?_⟩
      rcases loc with rfl | inItems
      · obtain rfl := demand_any_probe_trivial k q ret
        exact CastExtension.triv _ _ _
      · exact (exactOut q).mpr ⟨r,inItems,ret⟩
  | _ =>
    constructor
    · intro impossible
      cases k <;> cases impossible
    · rintro ⟨p,found,seen⟩
      rcases List.mem_cons.mp found with rfl | tail
      · cases k <;> cases seen
      · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp tail
        cases k <;> cases seen

private theorem one_field_probe (k l f : Nat) (p : EndpointShape) (q : Probe) :
    (Probe.field l q).holdsAt CastTable.empty k ((oneField f p).ty .demand) ↔
      f=l ∧ q.holdsAt CastTable.empty k (p.ty .demand) := by
  change (Probe.field l q).holdsAt CastTable.empty k (.record (.cons f (p.ty .demand) .nil)) ↔ _
  rw [CastExtension.holds_field]
  by_cases same : f=l <;> simp [CastExtension.fieldAt,same]

private theorem record_pieces_probe (k : Nat) (d : RecordTy Empty .demand) (recur : Demand → List EndpointShape)
    (parts : ∀ l v, CastExtension.fieldAt d l = some v →
      ∀ q, q.holdsAt CastTable.empty k v ↔ piecesObserve k q (recur v)) (q : Probe) :
    q.holdsAt CastTable.empty k (.record d) ↔ piecesObserve k q (recordPieces recur d) := by
  cases q with
  | trivial => exact ⟨fun _ => ⟨_,List.mem_cons_self,CastExtension.triv _ _ _⟩,
      fun _ => CastExtension.triv _ _ _⟩
  | records => cases k <;> exact ⟨fun _ => ⟨_,List.mem_cons_self,True.intro⟩,fun _ => True.intro⟩
  | field l q =>
    constructor
    · intro h
      obtain ⟨v,found,observed⟩ := (CastExtension.holds_field _ _ _ _ _).mp h
      obtain ⟨r,member,got⟩ := (parts l v found q).mp observed
      refine ⟨oneField l r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨l,GroundCheck.foundLabel _ _ _ found,?_⟩),(one_field_probe k l l r q).mpr ⟨rfl,got⟩⟩
      rw [atLabel,found]
      exact List.mem_map.mpr ⟨r,member,rfl⟩
    · rintro ⟨p,inList,seen⟩
      rcases List.mem_cons.mp inList with rfl | tail
      · obtain ⟨_,loc,_⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
        cases loc
      · obtain ⟨label,_,fromRow⟩ := List.mem_flatMap.mp tail
        cases fromD : CastExtension.fieldAt d label with
        | none => simp [atLabel,fromD] at fromRow
        | some v =>
          rw [atLabel,fromD] at fromRow
          obtain ⟨r,piece,rfl⟩ := List.mem_map.mp fromRow
          obtain ⟨rfl,emits⟩ := (one_field_probe k l label r q).mp seen
          exact (CastExtension.holds_field _ _ _ _ _).mpr
            ⟨v,fromD,(parts label v fromD q).mpr ⟨r,piece,emits⟩⟩
  | _ =>
    constructor
    · intro impossible
      cases k <;> cases impossible
    · rintro ⟨p,inList,seen⟩
      rcases List.mem_cons.mp inList with rfl | tail
      · cases k <;> cases seen
      · obtain ⟨label,_,fromRow⟩ := List.mem_flatMap.mp tail
        cases fromD : CastExtension.fieldAt d label with
        | none => simp [atLabel,fromD] at fromRow
        | some v =>
          rw [atLabel,fromD] at fromRow
          obtain ⟨r,piece,rfl⟩ := List.mem_map.mp fromRow
          cases k <;> cases seen

private theorem basis_at_probe_aux (k fuel : Nat) (d : Demand)
    (limit : GroundCheck.nodeCount d < fuel) (q : Probe) :
    q.holdsAt CastTable.empty k d ↔ piecesObserve k q (piecesAt fuel d) := by
  induction fuel generalizing d q with
  | zero => omega
  | succ fuel ih =>
    cases d with
    | param i => exact nomatch i
    | inter a b =>
      simp only [GroundCheck.nodeCount] at limit
      rw [Order.demand_inter_probes,ih a (by omega),ih b (by omega)]
      simp only [piecesAt,piecesObserve,List.mem_append]
      constructor
      · rintro (⟨r,seen,test⟩ | ⟨r,seen,test⟩)
        · exact ⟨r,.inl seen,test⟩
        · exact ⟨r,.inr seen,test⟩
      · rintro ⟨r,(seen|seen),test⟩
        · exact .inl ⟨r,seen,test⟩
        · exact .inr ⟨r,seen,test⟩
    | arrow a b =>
      change MonoTy at a
      simp only [GroundCheck.nodeCount] at limit
      exact arrow_pieces_probe k a b (piecesAt fuel b) (fun q => ih b (by omega) q) q
    | record row =>
      apply record_pieces_probe
      intro l v located
      have smaller := GroundCheck.fieldNodeCount row l v located
      simp only [GroundCheck.nodeCount] at limit
      exact ih v (by omega)
    | _ => simp [piecesObserve,piecesAt,EndpointShape.ty]

/-- The old demand basis is already pointwise exact at every finite
observation depth, not just after quantifying over all depths. -/
theorem basis_at_probe (k : Nat) (d : Demand) (q : Probe) :
    q.holdsAt CastTable.empty k d ↔
      ∃ r ∈ basis d, q.holdsAt CastTable.empty k (r.ty .demand) :=
  basis_at_probe_aux k _ d (Nat.lt_succ_self _) q

theorem basis_at_fit (c : CastTable) (k : Nat) (s : MonoTy) (d : Demand) :
    FitsAt c k s d ↔ ∀ r ∈ basis d, FitsAt c k s (r.ty .demand) := by
  constructor
  · intro all r found q observed
    exact all q ((basis_at_probe k d q).mpr ⟨r,found,observed⟩)
  · intro all q observed
    obtain ⟨r,found,observes⟩ := (basis_at_probe k d q).mp observed
    exact all r found q observes

#print axioms basis_at_probe
#print axioms basis_at_fit
end

section

private def changeField (s : RecordTy Empty .producer) (focus : Option (Nat × EndpointShape)) :
    EndpointShape :=
  frameRow (fun l => (CastExtension.fieldAt s l).map (fun _ =>
    match focus with
    | none => .never
    | some (k,v) => if k=l then v else .never)) (GroundCheck.labels s)

private theorem changed_head (s : RecordTy Empty .producer) (h : Option (Nat × EndpointShape)) :
    (changeField s h).recordHead = true := frame_row _ _

private theorem changed_lookup (s : RecordTy Empty .producer) (h : Option (Nat × EndpointShape)) (l : Nat) :
    (changeField s h).lookup l =
      (CastExtension.fieldAt s l).map (fun _ =>
        match h with
        | none => .never
        | some (k,v) => if k=l then v else .never) := by
  cases fromS : CastExtension.fieldAt s l with
  | none => simp [changeField,frame_lookup,fromS]
  | some payload =>
    have listed := GroundCheck.foundLabel s l payload fromS
    simp [changeField,frame_lookup,fromS,listed]

private abbrev ExtendsAt (c : CastTable) (k : Nat) (p q : MonoTy) :=
  ∀ d, FitsAt c k p d → FitsAt c k q d

private def FormalAt (c : CastTable) (k : Nat) (d e : Demand) : Prop :=
  match k with
  | 0 => True
  | j+1 => ∀ source, FitsAt c j source d → FitsAt c j source e

private theorem arrow_extends_at (c : CastTable) (k : Nat) (a b : Demand)
    (x y : MonoTy) (domain : FormalAt c k a b) (range : ExtendsAt c k x y) :
    ExtendsAt c k (.arrow a x) (.arrow b y) := by
  intro d
  cases d with
  | param id => exact nomatch id
  | any => intro _ q passed; exact FunctionOrder.acceptsAny _ _ k q passed
  | inter l r =>
    rw [fits_at_inter,fits_at_inter]
    exact fun yes => ⟨arrow_extends_at c k a b x y domain range l yes.1,
      arrow_extends_at c k a b x y domain range r yes.2⟩
  | arrow incoming out =>
    change MonoTy at incoming
    cases k with
    | zero =>
      exact fun yes => (fits_at_zero_call c b y incoming out).mpr
        (range out ((fits_at_zero_call c a x incoming out).mp yes))
    | succ k =>
      intro yes
      obtain ⟨form,ret⟩ := (fits_at_call c k a x incoming out).mp yes
      exact (fits_at_call c k b y incoming out).mpr ⟨domain _ form,range out ret⟩
  | int => intro h; have no := h .int (by cases k <;> exact .inl rfl); cases k <;> cases no
  | bool => intro h; have no := h .bool (by cases k <;> exact .inl rfl); cases k <;> cases no
  | unit => intro h; have no := h .unit (by cases k <;> exact .inl rfl); cases k <;> cases no
  | nominal n => intro h; have no := h (.nominal n) (by cases k <;> exact .inl rfl); cases k <;> cases no
  | record _ => intro h; have no := h .records (by cases k <;> exact True.intro); cases k <;> cases no
  | never => intro h; have no := h .records (FunctionOrder.neverProbe _ _ _); cases k <;> cases no
termination_by d => mass d
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem record_extends_at (c : CastTable) (k : Nat) (s t : RecordTy Empty .producer)
    (fields : ∀ l p, CastExtension.fieldAt s l = some p →
      ∃ q, CastExtension.fieldAt t l = some q ∧ ExtendsAt c k p q) :
    ExtendsAt c k (.record s) (.record t) := by
  intro d
  cases d with
  | param p => exact nomatch p
  | any => intro _ q passed; exact FunctionOrder.acceptsAny _ _ k q passed
  | inter a b =>
    rw [fits_at_inter,fits_at_inter]
    exact fun h => ⟨record_extends_at c k s t fields a h.1,record_extends_at c k s t fields b h.2⟩
  | record r =>
    rw [fits_at_record,fits_at_record]
    intro all l need loc
    obtain ⟨u,atS,pass⟩ := all l need loc
    obtain ⟨v,atT,transfer⟩ := fields l u atS
    exact ⟨v,atT,transfer need pass⟩
  | int => intro h; have no := h .int (by cases k <;> exact .inl rfl); cases k <;> cases no
  | bool => intro h; have no := h .bool (by cases k <;> exact .inl rfl); cases k <;> cases no
  | unit => intro h; have no := h .unit (by cases k <;> exact .inl rfl); cases k <;> cases no
  | nominal n => intro h; have no := h (.nominal n) (by cases k <;> exact .inl rfl); cases k <;> cases no
  | never => intro h; have no := h .int (FunctionOrder.neverProbe _ _ _); cases k <;> cases no
  | arrow i o =>
    intro h
    have marker : (Probe.call .never .trivial).holdsAt CastTable.empty k (.arrow i o : Demand) := by
      cases k with
      | zero => exact ⟨True.intro,CastExtension.triv CastTable.empty 0 o⟩
      | succ j => exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,CastExtension.triv CastTable.empty (j+1) o⟩
    have no := h (.call .never .trivial) marker
    cases k <;> cases no
termination_by d => mass d
decreasing_by all_goals simp_wf; subst_vars; simp [mass]; omega

private theorem changed_record_extends_at (c : CastTable) (k : Nat) (s : RecordTy Empty .producer)
    (h : Option (Nat × EndpointShape))
    (transfer : ∀ l q, h = some (l,q) → ∀ u, CastExtension.fieldAt s l = some u →
      ExtendsAt c k u (q.ty .producer)) :
    ExtendsAt c k (.record s) ((changeField s h).ty .producer) := by
  intro d
  rw [all_record_shape_eq _ _ (changed_head s h)]
  apply record_extends_at
  intro l p read
  have atNew := lookup_row_all .producer (changeField s h) l
  rw [changed_lookup s h l,read] at atNew
  cases spot : h with
  | none => exact ⟨.never,by simpa [spot,EndpointShape.ty] using atNew,
      fun _ _ q _ => FunctionOrder.neverProbe _ _ q⟩
  | some pair =>
    rcases pair with ⟨key,v⟩
    by_cases equal : key=l
    · subst l
      exact ⟨v.ty .producer,by simpa [spot,EndpointShape.ty] using atNew,transfer key v spot p read⟩
    · exact ⟨.never,by simpa [spot,equal,EndpointShape.ty] using atNew,
        fun _ _ q _ => FunctionOrder.neverProbe _ _ q⟩

private theorem find_bad_field_at (c : CastTable) (k : Nat) (s : RecordTy Empty .producer)
    (d : RecordTy Empty .demand) (no : ¬ FitsAt c k (.record s) (.record d)) :
    ∃ l v, CastExtension.fieldAt d l = some v ∧
      (CastExtension.fieldAt s l = none ∨ ∃ old, CastExtension.fieldAt s l = some old ∧ ¬ FitsAt c k old v) := by
  apply Classical.byContradiction
  intro counter
  apply no
  apply (fits_at_record _ _ _ _).mpr
  intro l v read
  cases loc : CastExtension.fieldAt s l with
  | none => exact False.elim (counter ⟨l,v,read,.inl loc⟩)
  | some old =>
    refine ⟨old,rfl,?_⟩
    apply Classical.byContradiction
    intro bad
    exact counter ⟨l,v,read,.inr ⟨old,loc,bad⟩⟩

end

section

private theorem fits_any (c : CastTable) (k : Nat) (p : MonoTy) : FitsAt c k p .any :=
  fun q h => FunctionOrder.acceptsAny c p k q h

private theorem rigidize_failure_at (c : CastTable) (fuel k : Nat) :
    ∀ (p : MonoTy) (d : Demand), mass p+mass d<fuel → ¬ FitsAt c k p d →
      ∃ r : EndpointShape, ExtendsAt c k p (r.ty .producer) ∧ ¬ FitsAt c k (r.ty .producer) d := by
  induction fuel generalizing k with
  | zero => intro p d small; omega
  | succ fuel ih =>
    intro p d small no
    by_cases additive : isAdditive d = true
    · cases d with
      | inter a b =>
        change mass p+(1+mass a+mass b)<fuel+1 at small
        by_cases first : FitsAt c k p a
        · have second : ¬ FitsAt c k p b := fun h => no ((fits_at_inter c k p a b).mpr ⟨first,h⟩)
          obtain ⟨r,keep,bad⟩ := ih k p b (by omega) second
          exact ⟨r,keep,fun paired => bad ((fits_at_inter c k _ a b).mp paired).2⟩
        · obtain ⟨r,keep,bad⟩ := ih k p a (by omega) first
          exact ⟨r,keep,fun paired => bad ((fits_at_inter c k _ a b).mp paired).1⟩
      | _ => cases additive
    · cases p with
      | param impossible => exact nomatch impossible
      | never => exact False.elim (no (fun q _ => FunctionOrder.neverProbe _ _ q))
      | any => exact ⟨.any,fun _ h => h,no⟩
      | int => exact ⟨.int,fun _ h => h,no⟩
      | bool => exact ⟨.bool,fun _ h => h,no⟩
      | unit => exact ⟨.unit,fun _ h => h,no⟩
      | nominal i => exact ⟨.nominal i,fun _ h => h,no⟩
      | union a b =>
        change 1+mass a+mass b+mass d<fuel+1 at small
        by_cases first : FitsAt c k a d
        · have second : ¬ FitsAt c k b d := fun h => no ((fits_at_union c k a b d).mpr ⟨first,h⟩)
          obtain ⟨r,keep,bad⟩ := ih k b d (by omega) second
          exact ⟨r,fun ask h => keep ask ((fits_at_union c k a b ask).mp h).2,bad⟩
        · obtain ⟨r,keep,bad⟩ := ih k a d (by omega) first
          exact ⟨r,fun ask h => keep ask ((fits_at_union c k a b ask).mp h).1,bad⟩
      | arrow input out =>
        change Demand at input
        by_cases arrow : isArrow d = true
        · obtain ⟨arg,ret,rfl⟩ := arrow_when_marked d arrow
          change MonoTy at arg
          change (1+mass input+mass out)+(1+mass arg+mass ret)<fuel+1 at small
          cases k with
          | zero =>
            have fail : ¬ FitsAt c 0 out ret := fun h => no ((fits_at_zero_call c input out arg ret).mpr h)
            obtain ⟨r,keep,bad⟩ := ih 0 out ret (by omega) fail
            exact ⟨.arrow .any r,arrow_extends_at c 0 input .any out _ True.intro keep,
              fun h => bad ((fits_at_zero_call c .any _ arg ret).mp h)⟩
          | succ k =>
            let formal := (ClosedCallDomain.normalize arg).ty .producer
            by_cases fits : FitsAt c k formal input
            · have fail : ¬ FitsAt c (k+1) out ret := fun h =>
                no ((fits_at_call c k input out arg ret).mpr ⟨fits,h⟩)
              obtain ⟨r,keep,bad⟩ := ih (k+1) out ret (by omega) fail
              exact ⟨.arrow .any r,arrow_extends_at c (k+1) input .any out _
                (fun written _ => fits_any c k written) keep,
                fun h => bad ((fits_at_call c k .any _ arg ret).mp h).2⟩
            · have one : ∃ r ∈ basis input, ¬ FitsAt c k formal (r.ty .demand) := by
                apply Classical.byContradiction
                intro all
                apply fits
                apply (basis_at_fit c k formal input).mpr
                intro r present
                exact Classical.byContradiction (fun fail => all ⟨r,present,fail⟩)
              obtain ⟨r,present,bad⟩ := one
              exact ⟨.arrow r .never,arrow_extends_at c (k+1) input _ out .never
                (fun arg known => (basis_at_fit c k arg input).mp known r present)
                (fun _ _ q _ => FunctionOrder.neverProbe _ _ q),
                fun h => bad ((fits_at_call c k (r.ty .demand) .never arg ret).mp h).1⟩
        · have take : FormalAt c k input .any := by
            cases k
            · exact True.intro
            · exact fun written _ => fits_any _ _ written
          refine ⟨.arrow .any .never,arrow_extends_at c k input .any out .never take
            (fun _ _ q _ => FunctionOrder.neverProbe _ _ q),?_⟩
          intro h
          cases d
          case param impossible => exact nomatch impossible
          case any => exact no (fits_any _ _ _)
          case inter => exact additive rfl
          case arrow => exact arrow rfl
          case int => have impossible := h .int (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case bool => have impossible := h .bool (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case unit => have impossible := h .unit (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case nominal n =>
            have impossible := h (.nominal n) (by cases k <;> exact .inl rfl)
            cases k <;> cases impossible
          case never => have impossible := h .records (FunctionOrder.neverProbe _ _ _); cases k <;> cases impossible
          case record =>
            have impossible := h .records (by cases k <;> exact True.intro)
            cases k <;> cases impossible
      | record row =>
        by_cases fields : isRecord d = true
        · obtain ⟨required,rfl⟩ := record_when_marked d fields
          obtain ⟨l,v,visible,absent⟩ := find_bad_field_at c k row required no
          rcases absent with missing | ⟨field,here,reject⟩
          · let r := changeField row none
            refine ⟨r,changed_record_extends_at c k row none (fun _ _ impossible => nomatch impossible),?_⟩
            intro ready
            rw [all_record_shape_eq _ _ (changed_head row none),fits_at_record] at ready
            obtain ⟨got,loc,_⟩ := ready l v visible
            rw [lookup_row_all,changed_lookup,missing] at loc
            cases loc
          · have sf := field_mass row l field here
            have sv := field_mass required l v visible
            change rowMass row + rowMass required < fuel+1 at small
            obtain ⟨r,keep,bad⟩ := ih k field v (by omega) reject
            refine ⟨changeField row (some (l,r)),changed_record_extends_at c k row (some (l,r)) ?_,?_⟩
            · intro key q same val seen
              cases same
              rw [here,Option.some.injEq] at seen
              subst val
              exact keep
            · intro h
              rw [all_record_shape_eq _ _ (changed_head row (some (l,r))),fits_at_record] at h
              obtain ⟨got,read,pass⟩ := h l v visible
              rw [lookup_row_all,changed_lookup,here] at read
              have equal : r.ty .producer = got := by simpa using read
              subst got
              exact bad pass
        · let r := changeField row none
          refine ⟨r,changed_record_extends_at c k row none (fun _ _ impossible => nomatch impossible),?_⟩
          intro h
          rw [all_record_shape_eq _ _ (changed_head row none)] at h
          cases d
          case param impossible => exact nomatch impossible
          case any => exact no (fits_any _ _ _)
          case inter => exact additive rfl
          case record => exact fields rfl
          case int => have impossible := h .int (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case bool => have impossible := h .bool (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case unit => have impossible := h .unit (by cases k <;> exact .inl rfl); cases k <;> cases impossible
          case nominal n =>
            have impossible := h (.nominal n) (by cases k <;> exact .inl rfl)
            cases k <;> cases impossible
          case never => have impossible := h .int (FunctionOrder.neverProbe _ _ _); cases k <;> cases impossible
          case arrow a b =>
            have wanted : (Probe.call .never .trivial).holdsAt CastTable.empty k (.arrow a b : Demand) := by
              cases k with
              | zero => exact ⟨True.intro,CastExtension.triv CastTable.empty 0 b⟩
              | succ j => exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,CastExtension.triv CastTable.empty (j+1) b⟩
            have impossible := h (.call .never .trivial) wanted
            cases k <;> cases impossible

theorem fixed_depth_argument_failures (c : CastTable) (k : Nat) (good bad : List Demand) :
    (∃ s : MonoTy, (∀ d ∈ good, FitsAt c k s d) ∧ (∀ b ∈ bad, ¬ FitsAt c k s b)) ↔
    ∀ b ∈ bad, ∃ r : ClosedCallDomain, (∀ d ∈ good, FitsAt c k (r.ty .producer) d) ∧
      ¬ FitsAt c k (r.ty .producer) b := by
  constructor
  · rintro ⟨s,yes,no⟩ b written
    obtain ⟨r,keep,fail⟩ := rigidize_failure_at c (mass s+mass b+1) k s b (by omega) (no b written)
    exact ⟨r,fun d h => keep d (yes d h),fail⟩
  · induction bad with
    | nil => intro _; exact ⟨.never,fun _ _ q _ => FunctionOrder.neverProbe _ _ q,by simp⟩
    | cons head tail ih =>
      intro perFailure
      obtain ⟨q,qGood,qBad⟩ := perFailure head List.mem_cons_self
      obtain ⟨r,rGood,rBad⟩ := ih (fun b w => perFailure b (List.mem_cons_of_mem _ w))
      refine ⟨.union (q.ty .producer) r,fun d w => (fits_at_union c k _ _ d).mpr
        ⟨qGood d w,rGood d w⟩,?_⟩
      intro b mem pass
      have parts := (fits_at_union c k _ _ b).mp pass
      rcases List.mem_cons.mp mem with rfl | later
      · exact qBad parts.1
      · exact rBad b later parts.2

#print axioms fixed_depth_argument_failures
end


section

private theorem fits_never_at (c : CastTable) (depth : Nat) (d : Demand) : FitsAt c depth .never d :=
  fun q _ => FunctionOrder.neverProbe _ _ q

private theorem fits_any_at (c : CastTable) (depth : Nat) (p : MonoTy) : FitsAt c depth p .any :=
  fun q h => FunctionOrder.acceptsAny c p depth q h

private theorem probe_call_trivial_at (depth : Nat) (a : MonoTy) (b : Demand) :
    (Probe.call .never .trivial).holdsAt CastTable.empty depth (.arrow a b : Demand) := by
  cases depth with
  | zero => exact ⟨True.intro,CastExtension.triv CastTable.empty 0 b⟩
  | succ d => exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,CastExtension.triv CastTable.empty (d+1) b⟩

private theorem fits_at_neither (c : CastTable) (k : Nat) {p q : MonoTy} {d e : Demand} (t : Probe)
    (wantD : t.holdsAt CastTable.empty k d) (wantE : t.holdsAt CastTable.empty k e)
    (missP : ¬ t.holdsAt c k p) (missQ : ¬ t.holdsAt c k q) :
    FitsAt c k p d ↔ FitsAt c k q e :=
  ⟨fun h => False.elim (missP (h t wantD)),fun h => False.elim (missQ (h t wantE))⟩

private theorem rigid_arrow_at (c : CastTable) (d : Nat) (a : Demand) (b : MonoTy)
    (arg out : EndpointShape) :
    FitsAt c (d+1) (.arrow a b) ((EndpointShape.arrow arg out).ty .demand) ↔
      FitsAt c d (arg.ty .producer) a ∧ FitsAt c (d+1) b (out.ty .demand) := by
  change FitsAt c (d+1) (.arrow a b) (.arrow (arg.ty .producer) (out.ty .demand)) ↔ _
  rw [fits_at_call]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro q
  exact imp_congr_right (fun _ => rigid_normalize_cast arg c d q)

private theorem reframe_left_at (c : CastTable) (depth cut : Nat) (map : EndpointShape → EndpointShape)
    (r : EndpointShape) (seen : r.recordHead = true)
    (d : RecordTy Empty .demand)
    (known : Below cut (TypeRelabel.rowNames d))
    (recurse : ∀ l v, CastExtension.fieldAt d l = some v → ∀ u : EndpointShape,
      (FitsAt c depth ((map u).ty .producer) v ↔ FitsAt c depth (u.ty .producer) v)) :
    FitsAt c depth ((reframe cut map r).ty .producer) (.record d) ↔ FitsAt c depth (r.ty .producer) (.record d) := by
  rw [all_record_shape_eq _ _ (reframe_is_record cut map r),all_record_shape_eq _ _ seen,
    fits_at_record,fits_at_record]
  constructor <;> intro table l v read
  · have inside := (field_names_below d known read).1
    obtain ⟨x,loc,pass⟩ := table l v read
    rw [field_small_reframe cut map r .producer inside] at loc
    cases got : r.lookup l with
    | none => simp [got] at loc
    | some u =>
      simp [got] at loc
      subst x
      exact ⟨u.ty .producer,by rw [lookup_row_all,got]; rfl,(recurse l v read u).mp pass⟩
  · have inside := (field_names_below d known read).1
    obtain ⟨x,loc,pass⟩ := table l v read
    rw [lookup_row_all] at loc
    cases got : r.lookup l with
    | none => simp [got] at loc
    | some u =>
      simp [got] at loc
      subst x
      exact ⟨(map u).ty .producer,by rw [field_small_reframe cut map r .producer inside,got]; rfl,
        (recurse l v read u).mpr pass⟩

private theorem reframe_right_at (c : CastTable) (depth cut : Nat) (map : EndpointShape → EndpointShape)
    (r : EndpointShape) (seen : r.recordHead = true)
    (s : RecordTy Empty .producer)
    (known : Below cut (TypeRelabel.rowNames s))
    (recurse : ∀ l v, CastExtension.fieldAt s l = some v → ∀ u : EndpointShape,
      (FitsAt c depth v ((map u).ty .demand) ↔ FitsAt c depth v (u.ty .demand))) :
    FitsAt c depth (.record s) ((reframe cut map r).ty .demand) ↔ FitsAt c depth (.record s) (r.ty .demand) := by
  rw [all_record_shape_eq _ _ (reframe_is_record cut map r),all_record_shape_eq _ _ seen,
    fits_at_record,fits_at_record]
  cases h : outside cut r with
  | true =>
    obtain ⟨key,u,large,old⟩ := (outside_exact cut r).mp h
    have new : CastExtension.fieldAt ((reframe cut map r).row .demand) cut = some .any := by
      rw [lookup_row_all,reframe_marker,h]
      rfl
    have prior : CastExtension.fieldAt (r.row .demand) key = some (u.ty .demand) := by
      rw [lookup_row_all,old]
      rfl
    constructor
    · intro accepted
      obtain ⟨got,visible,_⟩ := accepted cut _ new
      have contra := (field_names_below s known visible).1
      exact False.elim (Nat.lt_irrefl _ contra)
    · intro accepted
      obtain ⟨got,visible,_⟩ := accepted key _ prior
      have contra := (field_names_below s known visible).1
      omega
  | false =>
    constructor <;> intro accepted label wanted lookup
    · rw [lookup_row_all] at lookup
      cases old : r.lookup label with
      | none => simp [old] at lookup
      | some u =>
        simp [old] at lookup
        subst wanted
        have inside := no_outside_found cut r h old
        obtain ⟨got,read,pass⟩ := accepted label ((map u).ty .demand) (by
          rw [field_small_reframe cut map r .demand inside,old]; rfl)
        exact ⟨got,read,(recurse label got read u).mp pass⟩
    · rw [lookup_row_all] at lookup
      cases new : (reframe cut map r).lookup label with
      | none => simp [new] at lookup
      | some z =>
        simp [new] at lookup
        subst wanted
        have inside := reframe_no_outside cut map r h new
        rw [reframe_small cut map r inside] at new
        cases prior : r.lookup label with
        | none => simp [prior] at new
        | some u =>
          simp [prior] at new
          subst z
          obtain ⟨got,read,pass⟩ := accepted label (u.ty .demand) (by rw [lookup_row_all,prior]; rfl)
          exact ⟨got,read,(recurse label got read u).mpr pass⟩

private theorem prune_in_comparisons_at (c : CastTable) (cut n : Nat) :
    (∀ (depth : Nat) (d : Demand), mass d ≤ n → Below cut (TypeRelabel.names d) → ∀ r : EndpointShape,
      (FitsAt c depth ((pruneShape cut n r).ty .producer) d ↔ FitsAt c depth (r.ty .producer) d)) ∧
    (∀ (depth : Nat) (s : MonoTy), mass s ≤ n → Below cut (TypeRelabel.names s) → ∀ r : EndpointShape,
      (FitsAt c depth s ((pruneShape cut n r).ty .demand) ↔ FitsAt c depth s (r.ty .demand))) := by
  induction n with
  | zero =>
    exact ⟨fun _ d small => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (mass_positive d) small)),
      fun _ s small => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (mass_positive s) small))⟩
  | succ n previous =>
    obtain ⟨prevL,prevR⟩ := previous
    constructor
    · have loop : ∀ fuel depth (d : Demand), mass d < fuel → mass d ≤ n+1 → Below cut (TypeRelabel.names d) → ∀ r,
        (FitsAt c depth ((pruneShape cut (n+1) r).ty .producer) d ↔ FitsAt c depth (r.ty .producer) d) := by
        intro fuel
        induction fuel with
        | zero => intro depth d impossible; omega
        | succ fuel ih =>
          intro depth d width small known r
          cases d with
          | param name => exact nomatch name
          | any => exact ⟨fun _ => fits_any_at _ _ _,fun _ => fits_any_at _ _ _⟩
          | nominal f =>
            cases r <;> try rfl
            all_goals apply fits_at_neither c depth (.nominal f) <;>
              cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
          | inter a b =>
            simp only [mass] at small width
            obtain ⟨na,nb⟩ := (below_append _ _ _).mp known
            rw [fits_at_inter,fits_at_inter,
              ih depth a (by omega) (by omega) na,ih depth b (by omega) (by omega) nb]
          | _ =>
            cases r <;> try rfl
            all_goals try solve
              | rename_i ri ro ai ao
                change FitsAt c depth (.arrow ((pruneShape cut n ai).ty .demand) ((pruneShape cut n ao).ty .producer)) (.arrow ri ro) ↔
                  FitsAt c depth (.arrow (ai.ty .demand) (ao.ty .producer)) (.arrow ri ro)
                change MonoTy at ri
                change 1 + @mass .producer ri + @mass .demand ro ≤ n+1 at small
                have normalSize := normalize_comparison_mass ri
                obtain ⟨inputNames,outputNames⟩ := (below_append _ _ _).mp known
                cases depth with
                | zero =>
                  rw [fits_at_zero_call,fits_at_zero_call]
                  exact prevL 0 ro (by omega) outputNames ao
                | succ dep =>
                  rw [fits_at_call,fits_at_call]
                  exact and_congr (prevR dep _ (by omega) (normalize_names_below cut ri inputNames) ai)
                    (prevL (dep+1) ro (by omega) outputNames ao)
            all_goals try solve
              | apply reframe_left_at c depth cut _ _ rfl _ known
                intro key dst has u
                have byField := field_mass _ key dst has
                have byName := (field_names_below _ known has).2
                simp only [mass] at small
                exact prevL depth dst (by omega) byName u
            all_goals
              first
              | solve
                | apply fits_at_neither c depth .records <;> cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply fits_at_neither c depth .int <;> cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply fits_at_neither c depth .bool <;> cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply fits_at_neither c depth .unit <;> cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply fits_at_neither c depth (.call .never .trivial)
                  all_goals first | exact probe_call_trivial_at _ _ _ |
                    cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
      exact fun depth d small => loop (mass d+1) depth d (Nat.lt_succ_self _) small
    · have loop : ∀ fuel depth (s : MonoTy), mass s < fuel → mass s ≤ n+1 → Below cut (TypeRelabel.names s) → ∀ r,
        (FitsAt c depth s ((pruneShape cut (n+1) r).ty .demand) ↔ FitsAt c depth s (r.ty .demand)) := by
        intro fuel
        induction fuel with
        | zero => intro depth s impossible; omega
        | succ fuel ih =>
          intro depth s width small known r
          cases s with
          | param name => exact nomatch name
          | never => exact ⟨fun _ => fits_never_at _ _ _,fun _ => fits_never_at _ _ _⟩
          | union a b =>
            simp only [mass] at small width
            obtain ⟨na,nb⟩ := (below_append _ _ _).mp known
            rw [fits_at_union,fits_at_union,
              ih depth a (by omega) (by omega) na,ih depth b (by omega) (by omega) nb]
          | _ =>
            cases r <;> try rfl
            all_goals try solve
              | rename_i form out left right
                change Demand at form
                change 1 + @mass .demand form + @mass .producer out ≤ n+1 at small
                obtain ⟨inputNames,outputNames⟩ := (below_append _ _ _).mp known
                cases depth with
                | zero =>
                  exact (fits_at_zero_call c form out _ _).trans
                    ((prevR 0 out (by omega) outputNames right).trans (fits_at_zero_call c form out _ _).symm)
                | succ dep =>
                  exact (rigid_arrow_at c dep form out (pruneShape cut n left) (pruneShape cut n right)).trans
                    ((and_congr (prevL dep form (by omega) inputNames left)
                      (prevR (dep+1) out (by omega) outputNames right)).trans
                      (rigid_arrow_at c dep form out left right).symm)
            all_goals try solve
              | apply reframe_right_at c depth cut _ _ rfl _ known
                intro key src has u
                have byField := field_mass _ key src has
                have byName := (field_names_below _ known has).2
                simp only [mass] at small
                exact prevR depth src (by omega) byName u
            all_goals
              first
              | solve
                | apply fits_at_neither c depth .records <;> cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
              | solve
                | apply fits_at_neither c depth (.call .never .trivial)
                  all_goals first | exact probe_call_trivial_at _ _ _ |
                    cases depth <;> simp [pruneShape,EndpointShape.ty,EndpointShape.row,Probe.holdsAt,Probe.step]
      exact fun depth s small => loop (mass s+1) depth s (Nat.lt_succ_self _) small


theorem prune_fixed_depth_argument (c : CastTable) (cut n k : Nat) (r : ClosedCallDomain)
    (d : Demand) (room : mass d≤n) (safe : Below cut (TypeRelabel.names d)) :
    FitsAt c k ((pruneShape cut n r).ty .producer) d ↔ FitsAt c k (r.ty .producer) d :=
  (prune_in_comparisons_at c cut n).1 k d room safe r

#print axioms prune_fixed_depth_argument
end

section

private def rigidBudget (cut n : Nat) : Nat :=
  2*treeBound cut n

private def argumentBudget (cut n count : Nat) : Nat :=
  (count+1)*(rigidBudget cut n+1)

private theorem cut_witness_size (cut n : Nat) (r : ClosedCallDomain) :
    GroundCheck.nodeCount ((pruneShape cut n r).ty (α:=Empty) .producer) ≤ rigidBudget cut n :=
  Nat.le_trans ((node_count_rigid _).1 .producer) (Nat.mul_le_mul_left 2 (prune_size cut n r))

private theorem stack_small_arguments (c : CastTable) (k cut n : Nat) (good bad : List Demand) :
    (∀ b ∈ bad, ∃ s : MonoTy, GroundCheck.nodeCount s ≤ rigidBudget cut n ∧
      (∀ d ∈ good, FitsAt c k s d) ∧ ¬ FitsAt c k s b) →
    ∃ s : MonoTy, GroundCheck.nodeCount s ≤ argumentBudget cut n bad.length ∧
      (∀ d ∈ good, FitsAt c k s d) ∧ (∀ b ∈ bad, ¬ FitsAt c k s b) := by
  induction bad with
  | nil =>
    intro _
    exact ⟨.never,by simp [argumentBudget,GroundCheck.nodeCount],
      fun _ _ q _ => FunctionOrder.neverProbe _ _ q,by simp⟩
  | cons h t ih =>
    intro every
    obtain ⟨p,pSize,pFit,pBreak⟩ := every h List.mem_cons_self
    obtain ⟨s,sSize,sFit,sBreak⟩ := ih (fun d used => every d (List.mem_cons_of_mem _ used))
    refine ⟨.union p s,?_,fun d seen => (fits_at_union c k p s d).mpr ⟨pFit d seen,sFit d seen⟩,?_⟩
    · change 1+GroundCheck.nodeCount p+GroundCheck.nodeCount s ≤ argumentBudget cut n (h::t).length
      unfold argumentBudget at sSize ⊢
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at sSize ⊢
      omega
    · intro d found asked
      obtain ⟨g,b⟩ := (fits_at_union c k p s d).mp asked
      rcases List.mem_cons.mp found with rfl | hit
      · exact pBreak g
      · exact sBreak d hit b

/-- A uniform size bound on an actual argument satisfying a finite
collection of closed formal observations and failing the others, at
one fixed depth and cast table. This does not bound inferred models. -/
theorem bounded_fixed_depth_argument (c : CastTable) (k cut n : Nat) (good bad : List Demand)
    (written : ∀ d ∈ good++bad, mass d≤n ∧ Below cut (TypeRelabel.names d)) :
    (∃ s : MonoTy, (∀ d ∈ good, FitsAt c k s d) ∧ (∀ b ∈ bad, ¬ FitsAt c k s b)) ↔
    ∃ s : MonoTy, GroundCheck.nodeCount s ≤ argumentBudget cut n bad.length ∧
      (∀ d ∈ good, FitsAt c k s d) ∧ (∀ b ∈ bad, ¬ FitsAt c k s b) := by
  constructor
  · intro has
    have separate := (fixed_depth_argument_failures c k good bad).mp has
    apply stack_small_arguments c k cut n good bad
    intro b used
    obtain ⟨r,goodR,failR⟩ := separate b used
    have ⟨sB,nB⟩ := written b (List.mem_append_right _ used)
    refine ⟨(pruneShape cut n r).ty .producer,cut_witness_size cut n r,?_,
      fun passes => failR ((prune_fixed_depth_argument c cut n k r b sB nB).mp passes)⟩
    intro d present
    have ⟨sD,nD⟩ := written d (List.mem_append_left _ present)
    exact (prune_fixed_depth_argument c cut n k r d sD nD).mpr (goodR d present)
  · rintro ⟨s,_,g,b⟩
    exact ⟨s,g,b⟩

/-- A disjunction of formal gates covers a conjunction of fixed gates
exactly when a single member covers it. A failed obligation for every
member can be combined into one valid counter-argument by producer union.
The cast table and observation depth must be the same for every gate. -/
theorem covering_one_formal (c : CastTable) (k : Nat) (given options : List Demand) :
    (∀ arg : MonoTy, (∀ d ∈ given, FitsAt c k arg d) →
      ∃ d ∈ options, FitsAt c k arg d) ↔
    ∃ d ∈ options, ∀ arg : MonoTy, (∀ g ∈ given, FitsAt c k arg g) → FitsAt c k arg d := by
  classical
  constructor
  · intro all
    by_cases none : ∃ d ∈ options, ∀ arg : MonoTy, (∀ g ∈ given, FitsAt c k arg g) → FitsAt c k arg d
    · exact none
    exfalso
    have misses (d : Demand) (inList : d ∈ options) :
        ∃ a : MonoTy, (∀ g ∈ given, FitsAt c k a g) ∧ ¬ FitsAt c k a d := by
      by_cases no : ∃ a : MonoTy, (∀ g ∈ given, FitsAt c k a g) ∧ ¬ FitsAt c k a d
      · exact no
      exfalso
      apply none
      refine ⟨d,inList,fun a meets => ?_⟩
      by_cases bad : FitsAt c k a d
      · exact bad
      exact False.elim (no ⟨a,meets,bad⟩)
    have one (d : Demand) (hd : d ∈ options) :
        ∃ r : ClosedCallDomain, (∀ g ∈ given, FitsAt c k (r.ty .producer) g) ∧
          ¬ FitsAt c k (r.ty .producer) d := by
      obtain ⟨a,h,y⟩ := misses d hd
      exact ((fixed_depth_argument_failures c k given [d]).mp
        ⟨a,h,fun b hb => by have eq := List.mem_singleton.mp hb; subst b; exact y⟩)
        d List.mem_cons_self
    obtain ⟨arg,keep,fail⟩ := (fixed_depth_argument_failures c k given options).mpr one
    obtain ⟨d,present,okay⟩ := all arg keep
    exact fail d present okay
  · rintro ⟨d,member,covers⟩ arg passed
    exact ⟨d,member,covers arg passed⟩

#print axioms covering_one_formal

#print axioms bounded_fixed_depth_argument
end

section
/- When the shape of an observation is fixed, actual argument types
only matter at the closed formal gates along that observation. This
collects a safe superset of those gates from the written types,
without ever looking at an actual argument. -/
mutual
  private def writtenGateTypes : {p : Polarity} → Ty Empty p → List Demand
    | _,.arrow formal result => actualFormal formal :: writtenGateTypes result
    | _,.union a b => writtenGateTypes a ++ writtenGateTypes b
    | _,.inter a b => writtenGateTypes a ++ writtenGateTypes b
    | _,.record r => writtenRowGates r
    | _,_ => []
  termination_by structural _ x => x

  private def writtenRowGates : {p : Polarity} → RecordTy Empty p → List Demand
    | _,.nil => []
    | _,.cons _ t rest => writtenGateTypes t ++ writtenRowGates rest
  termination_by structural _ x => x
end

def replaceActuals (choose : MonoTy → MonoTy) : Probe → Probe
  | .call actual rest => .call (choose actual) (replaceActuals choose rest)
  | .field l rest => .field l (replaceActuals choose rest)
  | q => q

private theorem replaceActuals_spine (rep : MonoTy → MonoTy) (q : Probe) :
    observationSpine (replaceActuals rep q) = observationSpine q := by
  induction q <;> simp [replaceActuals,observationSpine, *]

private def checkGates (c : CastTable) (depth : Nat) (replaceArg : MonoTy → MonoTy) (gate : List Demand) : Prop :=
  ∀ f ∈ gate, ∀ arg : MonoTy, FitsAt c (depth-1) (replaceArg arg) f ↔ FitsAt c (depth-1) arg f

private theorem gate_checks_split (c : CastTable) (depth : Nat) (replaceArg : MonoTy → MonoTy) (l r : List Demand) :
    checkGates c depth replaceArg (l++r) ↔ checkGates c depth replaceArg l ∧ checkGates c depth replaceArg r := by
  exact List.forall_mem_append

private def ActualsEqTy (c : CastTable) (k : Nat) (replaceArg : MonoTy → MonoTy) {p : Polarity}
    (t : Ty Empty p) : Prop :=
  checkGates c k replaceArg (writtenGateTypes t) → ∀ q,
    (replaceActuals replaceArg q).holdsAt c k t ↔ q.holdsAt c k t

private def ActualsEqRow (c : CastTable) (k : Nat) (replaceArg : MonoTy → MonoTy) {p : Polarity}
    (r : RecordTy Empty p) : Prop :=
  checkGates c k replaceArg (writtenRowGates r) → ∀ l q,
    (Probe.field l (replaceActuals replaceArg q)).holdsAt c k (.record r) ↔
      (Probe.field l q).holdsAt c k (.record r)

private theorem replace_actuals_correct (c : CastTable) (depth : Nat) (replaceArg : MonoTy → MonoTy)
    {p : Polarity} (t : Ty Empty p) : ActualsEqTy c depth replaceArg t := by
  apply Ty.rec (motive_1 := fun _ t => ActualsEqTy c depth replaceArg t)
    (motive_2 := fun _ r => ActualsEqRow c depth replaceArg r) (t := t)
  case param => intro _ empty; exact nomatch empty
  case union =>
    intro a b ha hb gate q
    obtain ⟨left,right⟩ := (gate_checks_split _ _ _ _ _).mp gate
    have sa := ha left q
    have sb := hb right q
    cases q <;> cases depth <;> first | rfl | exact and_congr sa sb
  case inter =>
    intro a b ha hb gate q
    obtain ⟨left,right⟩ := (gate_checks_split _ _ _ _ _).mp gate
    rw [Order.demand_inter_probes,Order.demand_inter_probes]
    exact or_congr (ha left q) (hb right q)
  case arrow =>
    intro p formal output _ forOut gate q
    have rest : checkGates c depth replaceArg (writtenGateTypes output) :=
      fun d hit a => gate d (List.mem_cons_of_mem _ hit) a
    cases q with
    | call arg result =>
      have ih := forOut rest result
      cases depth with
      | zero => exact and_congr Iff.rfl ih
      | succ k =>
        have raw := gate (actualFormal formal) List.mem_cons_self arg
        change FitsAt c k (replaceArg arg) (actualFormal formal) ↔ FitsAt c k arg (actualFormal formal) at raw
        exact and_congr ((arbitrary_formal_normalizes c k (replaceArg arg) formal).symm.trans
          (raw.trans (arbitrary_formal_normalizes c k arg formal))) ih
    | _ => cases depth <;> rfl
  case record =>
    intro _ fs h gate q
    cases q with
    | field l r => exact h gate l r
    | _ => cases depth <;> rfl
  case nil => intro _ _ l q; cases depth <;> rfl
  case cons =>
    intro _ label x xs hx hxs gate test q
    obtain ⟨forallX,forallXS⟩ := (gate_checks_split _ _ _ _ _).mp gate
    by_cases equal : label=test
    · subst test
      simp only [CastExtension.holds_field,CastExtension.fieldAt,ite_true,Option.some.injEq,exists_eq_left']
      exact hx forallX q
    · have rest := hxs forallXS test q
      rw [CastExtension.holds_field,CastExtension.holds_field] at rest ⊢
      simpa only [CastExtension.fieldAt,equal,ite_false] using rest
  all_goals intro x
  all_goals try (intro i _ q; cases q <;> cases depth <;> rfl)
  all_goals intro _ q; cases q <;> cases depth <;> rfl

theorem actuals_only_need_closing_gates {mode : Polarity} (c : CastTable) (k : Nat) (t : Ty Empty mode)
    (rep : MonoTy → MonoTy) (same : ∀ d ∈ writtenGateTypes t, ∀ arg : MonoTy,
      FitsAt c (k-1) (rep arg) d ↔ FitsAt c (k-1) arg d) (q : Probe) :
    (replaceActuals rep q).holdsAt c k t ↔ q.holdsAt c k t :=
  replace_actuals_correct c k rep t same q

/-- All argument gates are contained in the written types. This flag
permits a bounded probe check to share one dummy actual on every call,
even when a `Never` leaf makes all calls observable. -/
def argumentFree {p : Polarity} (t : Ty Empty p) : Bool :=
  (writtenGateTypes t).isEmpty

theorem ignored_actuals {p : Polarity} (c : CastTable) (k : Nat) (t : Ty Empty p)
    (free : argumentFree t = true) (rep : MonoTy → MonoTy) (q : Probe) :
    (replaceActuals rep q).holdsAt c k t ↔ q.holdsAt c k t := by
  apply actuals_only_need_closing_gates
  have none : writtenGateTypes t = [] := List.isEmpty_iff.mp free
  intro g written
  rw [none] at written
  exact False.elim (List.not_mem_nil written)

#print axioms actuals_only_need_closing_gates
end

section

private theorem can_replace_argument_for_gates (c : CastTable) (k cut n : Nat) (gate : List Demand)
    (within : ∀ d ∈ gate, mass d≤n ∧ Below cut (TypeRelabel.names d))
    (arg : MonoTy) :
    ∃ r : MonoTy, GroundCheck.nodeCount r ≤ argumentBudget cut n gate.length ∧
      ∀ d ∈ gate, FitsAt c k r d ↔ FitsAt c k arg d := by
  classical
  let yes := gate.filter (fun d => decide (FitsAt c k arg d))
  let no := gate.filter (fun d => decide (¬ FitsAt c k arg d))
  have fromGate : ∀ d ∈ yes++no, mass d≤n ∧ Below cut (TypeRelabel.names d) := by
    intro d member
    rcases List.mem_append.mp member with pos | neg
    · exact within d (List.mem_filter.mp pos).1
    · exact within d (List.mem_filter.mp neg).1
  have pass : ∀ d ∈ yes, FitsAt c k arg d := fun d used => of_decide_eq_true (List.mem_filter.mp used).2
  have fail : ∀ d ∈ no, ¬ FitsAt c k arg d := fun d used => of_decide_eq_true (List.mem_filter.mp used).2
  obtain ⟨r,small,fits,misses⟩ := (bounded_fixed_depth_argument c k cut n yes no fromGate).mp ⟨arg,pass,fail⟩
  have length_no : no.length ≤ gate.length := List.length_filter_le _ _
  refine ⟨r,Nat.le_trans small (Nat.mul_le_mul_right _ (Nat.succ_le_succ length_no)),?_⟩
  intro d written
  by_cases passes : FitsAt c k arg d
  · have membership : d ∈ yes := List.mem_filter.mpr ⟨written,decide_eq_true passes⟩
    exact ⟨fun _ => passes,fun _ => fits d membership⟩
  · have membership : d ∈ no := List.mem_filter.mpr ⟨written,decide_eq_true passes⟩
    exact ⟨fun fit => False.elim (misses d membership fit),fun h => False.elim (passes h)⟩

private def GateSizeNames {p : Polarity} (cut : Nat) (t : Ty Empty p) : Prop :=
  Below cut (TypeRelabel.names t) →
    (∀ d ∈ writtenGateTypes t, mass d≤mass t ∧ Below cut (TypeRelabel.names d)) ∧
      (writtenGateTypes t).length≤mass t

private def GateSizeNamesRow {p : Polarity} (cut : Nat) (r : RecordTy Empty p) : Prop :=
  Below cut (TypeRelabel.rowNames r) →
    (∀ d ∈ writtenRowGates r, mass d≤rowMass r ∧ Below cut (TypeRelabel.names d)) ∧
      (writtenRowGates r).length≤rowMass r

private theorem formal_shape_bound {p : Polarity} (cut : Nat) (t : Ty Empty p)
    (safe : Below cut (TypeRelabel.names t)) :
    mass (actualFormal t) ≤ mass t ∧ Below cut (TypeRelabel.names (actualFormal t)) := by
  cases p with
  | demand => exact ⟨Nat.le_refl _,safe⟩
  | producer =>
    exact ⟨Nat.le_trans ((endpoint_mass (normalizeDomain t)).1 .demand) (normalized_mass t),
      (read_names_within cut _ (normalize_within cut t safe)).1 .demand⟩

private theorem gates_small {p : Polarity} (cut : Nat) (t : Ty Empty p) : GateSizeNames cut t := by
  apply Ty.rec (motive_1 := fun _ t => GateSizeNames cut t)
    (motive_2 := fun _ r => GateSizeNamesRow cut r) (t := t)
  case arrow =>
    intro _ f out _ forOut known
    obtain ⟨formalNames,fitting⟩ := (below_append _ _ _).mp known
    have one := formal_shape_bound cut f formalNames
    obtain ⟨outSmall,sizeOut⟩ := forOut fitting
    refine ⟨?_,?_⟩
    · intro d membership
      rcases List.mem_cons.mp membership with rfl | rest
      · exact ⟨Nat.le_trans one.1 (by simp [mass] <;> omega),one.2⟩
      · have later := outSmall d rest
        exact ⟨Nat.le_trans later.1 (by simp [mass] <;> omega),later.2⟩
    · simp only [writtenGateTypes,List.length_cons,mass]
      omega
  case record => intro _ _ supply known; exact supply known
  case cons =>
    intro _ _ v r ih tail known
    obtain ⟨_,dr⟩ := (below_cons _ _ _).mp known
    obtain ⟨safeV,safeR⟩ := (below_append _ _ _).mp dr
    obtain ⟨checkedV,smallV⟩ := ih safeV
    obtain ⟨checkedR,smallR⟩ := tail safeR
    refine ⟨?_,?_⟩
    · intro d read
      rcases List.mem_append.mp read with left | right
      · have here := checkedV d left
        exact ⟨Nat.le_trans here.1 (by simp [rowMass] <;> omega),here.2⟩
      · have here := checkedR d right
        exact ⟨Nat.le_trans here.1 (by simp [rowMass] <;> omega),here.2⟩
    · simp only [writtenRowGates,rowMass,List.length_append]
      omega
  all_goals try solve
  | have both {p : Polarity} (a b : Ty Empty p) (n : Nat)
          (h : n=1+mass a+mass b)
          (aSmall : GateSizeNames cut a) (bSmall : GateSizeNames cut b)
          (names : Below cut (TypeRelabel.names a++TypeRelabel.names b)) :
          (∀ d ∈ writtenGateTypes a++writtenGateTypes b, mass d≤n ∧ Below cut (TypeRelabel.names d)) ∧
            (writtenGateTypes a++writtenGateTypes b).length≤n := by
        obtain ⟨aSafe,bSafe⟩ := (below_append _ _ _).mp names
        obtain ⟨aCheck,aCnt⟩ := aSmall aSafe
        obtain ⟨bCheck,bCnt⟩ := bSmall bSafe
        refine ⟨?_,?_⟩
        · intro d ds
          rcases List.mem_append.mp ds with left | right
          · have v := aCheck d left; exact ⟨Nat.le_trans v.1 (by omega),v.2⟩
          · have v := bCheck d right; exact ⟨Nat.le_trans v.1 (by omega),v.2⟩
        · rw [List.length_append]
          omega
    intro a b x y scopes
    exact both a b _ rfl x y scopes
  all_goals intros
  all_goals simp [GateSizeNames,GateSizeNamesRow,writtenGateTypes,writtenRowGates,mass,rowMass]

def probeActuals : Probe → List MonoTy
  | .call a q => a::probeActuals q
  | .field _ q => probeActuals q
  | _ => []

private theorem actuals_map (rep : MonoTy → MonoTy) (q : Probe) :
    probeActuals (replaceActuals rep q) = (probeActuals q).map rep := by
  induction q <;> simp [probeActuals,replaceActuals, *]

/-- Replace *every* actual type in a probe by uniformly bounded written
syntax without changing either of two fixed readings. The cast table
is held fixed, and the bound is not on inference assignments. -/
theorem bound_actuals_of_probe_pair (c : CastTable) (cut k n : Nat) (p : MonoTy) (d : Demand) (q : Probe)
    (sizeP : mass p≤n) (sizeD : mass d≤n)
    (namesP : Below cut (TypeRelabel.names p)) (namesD : Below cut (TypeRelabel.names d)) :
    ∃ out : Probe,
      (∀ arg ∈ probeActuals out, GroundCheck.nodeCount arg≤argumentBudget cut n (2*n)) ∧
      observationSpine out=observationSpine q ∧
      (out.holdsAt c k p ↔ q.holdsAt c k p) ∧ (out.holdsAt c k d ↔ q.holdsAt c k d) := by
  classical
  let gates := writtenGateTypes p ++ writtenGateTypes d
  obtain ⟨scopeP,cntP⟩ := gates_small cut p namesP
  obtain ⟨scopeD,cntD⟩ := gates_small cut d namesD
  have small : ∀ l ∈ gates, mass l ≤ n ∧ Below cut (TypeRelabel.names l) := by
    intro l seen
    rcases List.mem_append.mp seen with lp | ld
    · exact ⟨Nat.le_trans (scopeP l lp).1 sizeP,(scopeP l lp).2⟩
    · exact ⟨Nat.le_trans (scopeD l ld).1 sizeD,(scopeD l ld).2⟩
  have total : gates.length ≤ 2*n := by
    simp only [gates,List.length_append]
    omega
  let result := can_replace_argument_for_gates c (k-1) cut n gates small
  let rep (arg : MonoTy) : MonoTy := Classical.choose (result arg)
  have bound (arg : MonoTy) : GroundCheck.nodeCount (rep arg) ≤ argumentBudget cut n (2*n) :=
    Nat.le_trans (Classical.choose_spec (result arg)).1
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ total))
  have notes : checkGates c k rep gates := fun d seen a => (Classical.choose_spec (result a)).2 d seen
  obtain ⟨np,nd⟩ := (gate_checks_split _ _ _ _ _).mp notes
  refine ⟨replaceActuals rep q,?_,?_,replace_actuals_correct c k rep p np q,replace_actuals_correct c k rep d nd q⟩
  · intro a seen
    rw [actuals_map] at seen
    obtain ⟨original,_,rfl⟩ := List.mem_map.mp seen
    exact bound original
  · induction q <;> simp [replaceActuals,observationSpine, *]

#print axioms bound_actuals_of_probe_pair
end

section
open TypeRelabel

def wholeProbeNames : Probe → List Nat
  | .nominal n => [n]
  | .field l payload => l :: wholeProbeNames payload
  | .call input result => TypeRelabel.names input ++ wholeProbeNames result
  | _ => []

private theorem whole_probe_names_relabel (pi : Perm) (q : Probe) :
    wholeProbeNames (relabelProbe (diagonal pi) q) = (wholeProbeNames q).map pi.forward := by
  induction q <;> simp [wholeProbeNames,relabelProbe,names_relabel, *]

private theorem actuals_relabel (r : Relabel) (q : Probe) :
    probeActuals (relabelProbe r q) = (probeActuals q).map (relabelTy r) := by
  induction q <;> simp [probeActuals,relabelProbe, *]

private theorem spine_relabel (r : Relabel) (q : Probe) :
    observationSpine (relabelProbe r q) = observationSpine q := by
  induction q <;> simp [observationSpine,relabelProbe, *]

private theorem names_of_small_probe (B : Nat) (q : Probe)
    (bounded : ∀ arg ∈ probeActuals q, GroundCheck.nodeCount arg ≤ B) :
    (wholeProbeNames q).length ≤ (B+1)*observationSpine q+1 := by
  induction q with
  | field _ q ih =>
    have tail := ih (fun a known => bounded a known)
    simp only [wholeProbeNames,observationSpine,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
  | call a q ih =>
    have small := Nat.le_trans (TypeRelabel.names_le_nodes a) (bounded a List.mem_cons_self)
    have tail := ih (fun a known => bounded a (List.mem_cons_of_mem _ known))
    simp only [wholeProbeNames,observationSpine,List.length_append,Nat.mul_add,Nat.mul_one]
    omega
  | _ => simp [wholeProbeNames,observationSpine]

private theorem fixed_head_of_known (cut : Nat) (pi : Perm)
    (stays : ∀ n<cut, pi.forward n=n) (h : Head) (small : Below cut (headNames h)) :
    (diagonal pi).head h = h := by
  cases h with
  | nominal n =>
    have within := small n List.mem_cons_self
    change Head.nominal (pi.forward n) = Head.nominal n
    rw [stays n within]
  | _ => rfl

private theorem fixed_packed_cast (cut : Nat) (pi : Perm)
    (stays : ∀ n<cut, pi.forward n=n) (holes : List (Head × Head))
    (safe : ∀ edge ∈ holes, edge ∈ castPairPalette cut) :
    (diagonal pi).pull (omitCasts holes) = omitCasts holes := by
  have each : ∀ e ∈ holes, relabelPair (diagonal pi) e = e := by
    rintro ⟨a,b⟩ loc
    obtain ⟨v,hv,last⟩ := List.mem_flatMap.mp (safe (a,b) loc)
    obtain ⟨w,hw,equal⟩ := List.mem_map.mp last
    cases equal
    exact Prod.ext (fixed_head_of_known cut pi stays a (below_head _ _ hv))
      (fixed_head_of_known cut pi stays b (below_head _ _ hw))
  have sameMap (xs : List (Head × Head))
      (h : ∀ e ∈ xs, relabelPair (diagonal pi) e = e) :
      xs.map (relabelPair (diagonal pi)) = xs := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,h e List.mem_cons_self]
      congr 1
      exact ih (fun p had => h p (List.mem_cons_of_mem _ had))
  have same := sameMap holes each
  have both := pulls_omissions (diagonal pi) holes
  rw [same] at both
  exact both

def referenceHorizon (d : Demand) (p : MonoTy) : Nat :=
  max (GroundCheck.nodeCount d) (GroundCheck.nodeCount p)

private def referencePrefix (d : Demand) (p : MonoTy) : Nat :=
  (pairNames d p).length+2*GroundCheck.nodeCount d

def referenceArgumentBound (d : Demand) (p : MonoTy) : Nat :=
  let r := coherencePacking d p
  if argumentFree (relabelTy r d) && argumentFree (relabelTy r p) then 1
  else argumentBudget (referencePrefix d p) (referenceHorizon d p) (2*referenceHorizon d p)

def referenceNamesBound (d : Demand) (p : MonoTy) : Nat :=
  referencePrefix d p + (referenceArgumentBound d p+1)*referenceHorizon d p+1

/-- A finite reference specification for closed paired coherence. All
depths, names, spine lengths and actual argument node counts are
bounded. Thus the quantifier over probes can be instantiated by a
finite enumerator without positing a bound on inference assignments. -/
theorem closed_paired_coherence_reference (d : Demand) (p : MonoTy) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ k, k≤referenceHorizon d p+1 →
      ∀ q : Probe, observationSpine q≤referenceHorizon d p →
        (∀ a ∈ probeActuals q, GroundCheck.nodeCount a≤referenceArgumentBound d p) →
        Below (referenceNamesBound d p) (wholeProbeNames q) →
        checkProbePair (relabelTy (coherencePacking d p) d) (relabelTy (coherencePacking d p) p) k q = true := by
  constructor
  · intro all k _ q _ _ _
    exact (check_probe_pair_exact _ _ k q).mpr
      (fun c ready => (TypeRelabel.coherence_iff _ d p).mpr all c k q ready)
  · intro every
    apply (coherence_three_bounds d p).mpr
    intro holes holeCount hasNames k depth q spine pass
    let C := omitCasts holes
    let ns := pairNames d p
    let R := coherencePacking d p
    let n := referenceHorizon d p
    let cut := referencePrefix d p
    let P := relabelTy R p
    let D := relabelTy R d
    have massP : mass P≤n := by
      have m := mass_le_node_count P
      change mass P≤GroundCheck.nodeCount (relabelTy R p) at m
      rw [relabel_nodeCount] at m
      exact Nat.le_trans m (Nat.le_max_right _ _)
    have massD : mass D≤n := by
      have m := mass_le_node_count D
      change mass D≤GroundCheck.nodeCount (relabelTy R d) at m
      rw [relabel_nodeCount] at m
      exact Nat.le_trans m (Nat.le_max_left _ _)
    have typeSafe {a : Polarity} (v : Ty Empty a)
        (used : ∀ k ∈ TypeRelabel.names v, k ∈ ns) :
        Below cut (TypeRelabel.names (relabelTy R v)) := by
      intro name enters
      change name ∈ TypeRelabel.names (relabelTy (diagonal (packNames 0 ns)) v) at enters
      rw [names_relabel] at enters
      obtain ⟨old,member,rfl⟩ := List.mem_map.mp enters
      have fresh := (pack_names_correct 0 ns).2 old (used old member)
      exact Nat.lt_of_lt_of_le (by simpa using fresh) (Nat.le_add_right _ _)
    have scopedP := typeSafe p (fun i used => List.mem_eraseDups.mpr (List.mem_append_right _ used))
    have scopedD := typeSafe d (fun i used => List.mem_eraseDups.mpr (List.mem_append_left _ used))
    have bounded : ∃ q' : Probe, (∀ a ∈ probeActuals q', GroundCheck.nodeCount a ≤ referenceArgumentBound d p) ∧
        observationSpine q' = observationSpine q ∧
        (q'.holdsAt C k P ↔ q.holdsAt C k P) ∧ (q'.holdsAt C k D ↔ q.holdsAt C k D) := by
      by_cases free : (argumentFree D && argumentFree P) = true
      · have cap : referenceArgumentBound d p = 1 := by
          unfold referenceArgumentBound
          simpa only [P,D,R] using ite_eq_left free
        obtain ⟨freeD,freeP⟩ := Bool.and_eq_true_iff.mp free
        let dummy : MonoTy → MonoTy := fun _ => .never
        refine ⟨replaceActuals dummy q,?_,?_,ignored_actuals C k P freeP dummy q,ignored_actuals C k D freeD dummy q⟩
        · intro a used
          rw [actuals_map] at used
          rw [cap]
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
          exact Nat.le_refl _
        · exact replaceActuals_spine dummy q
      · have cap : referenceArgumentBound d p = argumentBudget cut n (2*n) := by
          unfold referenceArgumentBound
          simpa only [P,D,R,cut,n] using ite_eq_right free
        rw [cap]
        exact bound_actuals_of_probe_pair C cut k n P D q massP massD scopedP scopedD
    obtain ⟨q',bound,spineEq,passes,needed⟩ := bounded
    have spine' : observationSpine q' ≤ n := by rw [spineEq]; exact spine
    let extra := wholeProbeNames q'
    let pi := packNames cut extra
    let R' := diagonal pi
    let q'' := relabelProbe R' q'
    have keep := (pack_names_correct cut extra).1
    have castSame : R'.pull C = C := fixed_packed_cast cut pi keep holes hasNames
    have sameP : relabelTy R' P = P := ty_fixed P pi (fun i present => keep i (scopedP i present))
    have sameD : relabelTy R' D = D := ty_fixed D pi (fun i present => keep i (scopedD i present))
    have depthStill : observationSpine q'' ≤ n := by rw [spine_relabel]; exact spine'
    have smallActual : ∀ arg ∈ probeActuals q'', GroundCheck.nodeCount arg≤referenceArgumentBound d p := by
      intro arg member
      change arg ∈ probeActuals (relabelProbe R' q') at member
      rw [actuals_relabel] at member
      obtain ⟨before,used,rfl⟩ := List.mem_map.mp member
      rw [relabel_nodeCount]
      exact bound before used
    have few := names_of_small_probe (referenceArgumentBound d p) q' bound
    have many : extra.length ≤ (referenceArgumentBound d p+1)*n+1 :=
      Nat.le_trans few (Nat.add_le_add_right (Nat.mul_le_mul_left _ spine') 1)
    have packedNames : Below (referenceNamesBound d p) (wholeProbeNames q'') := by
      intro i present
      change i ∈ wholeProbeNames (relabelProbe (diagonal pi) q') at present
      rw [whole_probe_names_relabel] at present
      obtain ⟨old,member,rfl⟩ := List.mem_map.mp present
      have good := (pack_names_correct cut extra).2 old member
      dsimp [pi,cut,referenceNamesBound,referencePrefix,ns,n] at good many ⊢
      omega
    have haveP : q''.holdsAt C k P := by
      rw [← sameP]
      apply (holds_iff R' C k P q').mpr
      rw [castSame]
      exact passes.mpr pass
    have gives := (check_probe_pair_exact D P k q'').mp
      (every k depth q'' depthStill smallActual packedNames) C haveP
    rw [← sameD] at gives
    have original := (holds_iff R' C k D q').mp gives
    rw [castSame] at original
    exact needed.mp original

#print axioms closed_paired_coherence_reference
end

section
open TypeRelabel

theorem fits_at_rename (r : Relabel) (c : CastTable) (k : Nat) (a : MonoTy) (d : Demand) :
    FitsAt c k (relabelTy r a) (relabelTy r d) ↔ FitsAt (r.pull c) k a d := by
  constructor
  · intro h q needed
    exact (holds_iff r c k a q).mp (h _ ((holds_iff r CastTable.empty k d q).mpr needed))
  · intro h q needed
    obtain ⟨raw,rfl⟩ := probe_surjective r q
    exact (holds_iff r c k a raw).mpr (h _ ((holds_iff r CastTable.empty k d raw).mp needed))

/-- A single failed formal containment has a rigid counterargument.
The size bound is independent of the length of a surrounding probe. -/
def gateWitnessNodes (cut : Nat) (source target : Demand) : Nat :=
  rigidBudget cut (max (GroundCheck.nodeCount source) (GroundCheck.nodeCount target))

private theorem gateWitnessAt (cut k : Nat) (c : CastTable) (source target : Demand)
    (namesFrom : Below cut (TypeRelabel.names source)) (namesTarget : Below cut (TypeRelabel.names target))
    (arg : MonoTy) (passes : FitsAt c k arg source) (fails : ¬ FitsAt c k arg target) :
    ∃ x : MonoTy, GroundCheck.nodeCount x≤gateWitnessNodes cut source target ∧
      FitsAt c k x source ∧ ¬ FitsAt c k x target := by
  let n := max (GroundCheck.nodeCount source) (GroundCheck.nodeCount target)
  have ft : mass source≤n := Nat.le_trans (mass_le_node_count _) (Nat.le_max_left _ _)
  have tt : mass target≤n := Nat.le_trans (mass_le_node_count _) (Nat.le_max_right _ _)
  obtain ⟨r,keep,drop⟩ := (fixed_depth_argument_failures c k [source] [target]).mp
    ⟨arg,by simpa using passes,by simpa using fails⟩ target List.mem_cons_self
  refine ⟨(pruneShape cut n r).ty .producer,cut_witness_size cut n r,?_,?_⟩
  · exact (prune_fixed_depth_argument c cut n k r source ft namesFrom).mpr (keep _ List.mem_cons_self)
  · exact fun fit => drop ((prune_fixed_depth_argument c cut n k r target tt namesTarget).mp fit)

/-- In a known finite omission palette, formal containment can be
decided source a bounded list of single arguments, not a list of probes
with arbitrarily many independent arguments. Any extra name is packed
without changing the two formals or the cast table. -/
theorem gate_entailment_reference (holes : List (Head × Head)) (cut k : Nat) (source target : Demand)
    (inPalette : ∀ e ∈ holes, e ∈ castPairPalette cut)
    (fromNames : Below cut (TypeRelabel.names source)) (targetNames : Below cut (TypeRelabel.names target)) :
    (∀ a : MonoTy, FitsAt (omitCasts holes) k a source → FitsAt (omitCasts holes) k a target) ↔
    ∀ a : MonoTy, GroundCheck.nodeCount a ≤ gateWitnessNodes cut source target →
      Below (cut+gateWitnessNodes cut source target) (TypeRelabel.names a) →
      FitsAt (omitCasts holes) k a source → FitsAt (omitCasts holes) k a target := by
  let c := omitCasts holes
  let m := gateWitnessNodes cut source target
  constructor
  · exact fun every a _ _ => every a
  · intro covered arg pass
    classical
    by_cases okay : FitsAt c k arg target
    · exact okay
    exfalso
    obtain ⟨a,small,kept,failed⟩ := gateWitnessAt cut k c source target fromNames targetNames arg pass okay
    let names := TypeRelabel.names a
    let pi := packNames cut names
    let R := diagonal pi
    let b := relabelTy R a
    have scope : Below (cut+m) (TypeRelabel.names b) := by
      intro nm seen
      change nm ∈ TypeRelabel.names (relabelTy (diagonal pi) a) at seen
      rw [names_relabel] at seen
      obtain ⟨former,prior,rfl⟩ := List.mem_map.mp seen
      exact Nat.lt_of_lt_of_le ((pack_names_correct cut names).2 former prior)
        (Nat.add_le_add_left (Nat.le_trans (names_le_nodes a) small) cut)
    have bound : GroundCheck.nodeCount b≤m := by
      change GroundCheck.nodeCount (relabelTy R a) ≤ m
      rw [relabel_nodeCount]
      exact small
    have stays := (pack_names_correct cut names).1
    have stableC : R.pull c = c := fixed_packed_cast cut pi stays holes inPalette
    have stableF : relabelTy R source = source := ty_fixed source pi (fun i h => stays i (fromNames i h))
    have stableT : relabelTy R target = target := ty_fixed target pi (fun i h => stays i (targetNames i h))
    have keep : FitsAt c k b source := by
      rw [← stableF]
      apply (fits_at_rename R c k a source).mpr
      rw [stableC]
      exact kept
    have goal := covered b bound scope keep
    rw [← stableT] at goal
    have raw := (fits_at_rename R c k a target).mp goal
    rw [stableC] at raw
    exact failed raw

#print axioms fits_at_rename
#print axioms gate_entailment_reference
end

section
open TypeRelabel

/-- Names on an observation's outer field/call-output route. A call's
actual argument belongs to its gate, not to this list. -/
def routeNames : Probe → List Nat
  | .nominal k => [k]
  | .field l q => l::routeNames q
  | .call _ q => routeNames q
  | _ => []

private theorem route_names_succ (q : Probe) :
    (routeNames q).length ≤ observationSpine q + 1 := by
  induction q <;> simp [routeNames,observationSpine, *] <;> omega

private theorem route_relabel (pi : Perm) (q : Probe) :
    routeNames (relabelProbe (diagonal pi) q) = (routeNames q).map pi.forward := by
  induction q with
  | field label tail ih => simp [routeNames,relabelProbe,ih]
  | call a tail ih => simp [routeNames,relabelProbe,ih]
  | _ => rfl

def routeWidth (d : Demand) (p : MonoTy) : Nat :=
  referencePrefix d p + referenceHorizon d p + 1

/-- If actual arguments are eliminated separately, the observation
route needs only one name per step and one terminal name; it does not
inherit the much larger name bound for the argument syntax. -/
theorem coherence_bounded_routes (p : MonoTy) (d : Demand) :
    (∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d) ↔
    ∀ holes : List (Head × Head), holes.length ≤ GroundCheck.nodeCount d →
      (∀ e ∈ holes, e ∈ coherencePalette d p) →
      ∀ k, k ≤ referenceHorizon d p+1 →
      ∀ q : Probe, observationSpine q ≤ referenceHorizon d p →
        Below (routeWidth d p) (routeNames q) →
        q.holdsAt (omitCasts holes) k (relabelTy (coherencePacking d p) p) →
        q.holdsAt (omitCasts holes) k (relabelTy (coherencePacking d p) d) := by
  constructor
  · intro universal holes _ _ k _ q _ _ pass
    exact (coherence_iff _ d p).mpr universal (omitCasts holes) k q pass
  · intro limited
    apply (coherence_three_bounds d p).mpr
    intro holes count good k level q depth pass
    let cut := referencePrefix d p
    let pi := packNames cut (routeNames q)
    let R := diagonal pi
    let Pack := coherencePacking d p
    let C := omitCasts holes
    let P := relabelTy Pack p
    let D := relabelTy Pack d
    let Q := relabelProbe R q
    have fixed := (pack_names_correct cut (routeNames q)).1
    have nameBound {u : Polarity} (t : Ty Empty u)
        (inside : ∀ x ∈ TypeRelabel.names t, x ∈ pairNames d p) :
        Below cut (TypeRelabel.names (relabelTy Pack t)) := by
      intro i mem
      change i ∈ TypeRelabel.names (relabelTy (diagonal (packNames 0 (pairNames d p))) t) at mem
      rw [names_relabel] at mem
      obtain ⟨fromName,used,rfl⟩ := List.mem_map.mp mem
      have fits := (pack_names_correct 0 (pairNames d p)).2 fromName (inside fromName used)
      exact Nat.lt_of_lt_of_le (by simpa using fits) (Nat.le_add_right _ _)
    have safeP : Below cut (TypeRelabel.names P) :=
      nameBound p (fun x mem => List.mem_eraseDups.mpr (List.mem_append_right _ mem))
    have safeD : Below cut (TypeRelabel.names D) :=
      nameBound d (fun x mem => List.mem_eraseDups.mpr (List.mem_append_left _ mem))
    have stillP : relabelTy R P = P := ty_fixed P pi (fun i h => fixed i (safeP i h))
    have stillD : relabelTy R D = D := ty_fixed D pi (fun i h => fixed i (safeD i h))
    have stillC : R.pull C = C := fixed_packed_cast cut pi fixed holes good
    have small : observationSpine Q ≤ referenceHorizon d p := by rw [spine_relabel]; exact depth
    have safeQ : Below (routeWidth d p) (routeNames Q) := by
      intro i was
      change i ∈ routeNames (relabelProbe (diagonal pi) q) at was
      rw [route_relabel] at was
      obtain ⟨old,used,rfl⟩ := List.mem_map.mp was
      have cnt := route_names_succ q
      have bound := (pack_names_correct cut (routeNames q)).2 old used
      change pi.forward old < cut + referenceHorizon d p + 1
      change pi.forward old < cut + (routeNames q).length at bound
      have knownDepth : observationSpine q ≤ referenceHorizon d p := depth
      omega
    have keep : Q.holdsAt C k P := by
      rw [← stillP]
      apply (holds_iff R C k P q).mpr
      rw [stillC]
      exact pass
    have result := limited holes count good k level Q small safeQ keep
    change Q.holdsAt C k D at result
    rw [← stillD] at result
    have raw := (holds_iff R C k D q).mp result
    rw [stillC] at raw
    exact raw

#print axioms coherence_bounded_routes
end

section
open TypeRelabel

private def keepEdge (holes : List (Head × Head)) (e : Head × Head) : Bool :=
  !(holes.any (sameEdge e))

private theorem keepEdge_exact (holes : List (Head × Head)) (e : Head × Head) :
    keepEdge holes e = true ↔ e ∉ holes := by
  cases allowed : holes.any (sameEdge e) with
  | false =>
    have no : e ∉ holes := fun h => Bool.false_ne_true (allowed.symm.trans ((member_test holes e).mpr h))
    simp [keepEdge,allowed,no]
  | true => simp [keepEdge,allowed,(member_test holes e).mp allowed]

def evaluatePlan (holes : List (Head × Head)) : ClosedCastPlan.Plan → Bool
  | none => false
  | some es => es.all (keepEdge holes)

theorem evaluate_plan_exact (holes : List (Head × Head)) (p : ClosedCastPlan.Plan) :
    evaluatePlan holes p = true ↔ Holds (omitCasts holes) p := by
  cases p <;> simp [evaluatePlan,ClosedCastPlan.Holds,keepEdge_exact,omitCasts,List.all_eq_true]

def observeWithOmissions (holes : List (Head × Head)) (k : Nat)
    {p : Polarity} (t : Ty Empty p) (q : Probe) : Bool :=
  (probeFormula t k q).branches.any
    (fun edges => evaluatePlan holes (some edges))

theorem observe_with_omissions_exact (holes : List (Head × Head)) (k : Nat)
    {p : Polarity} (t : Ty Empty p) (q : Probe) :
    observeWithOmissions holes k t q = true ↔ q.holdsAt (omitCasts holes) k t := by
  rw [← probe_formula_exact (omitCasts holes) t k q,formula_branches]
  simp only [observeWithOmissions,List.any_eq_true,evaluate_plan_exact]

def checkArgument (holes : List (Head × Head)) (k : Nat) (p : MonoTy) (d : Demand) : Bool :=
  evaluatePlan holes (compileAtDepth k p d)

theorem check_argument_exact (holes : List (Head × Head)) (k : Nat) (p : MonoTy) (d : Demand) :
    checkArgument holes k p d = true ↔ FitsAt (omitCasts holes) k p d :=
  (evaluate_plan_exact ..).trans (compile_at_depth_exact ..)

private def knownGateNames (holes : List (Head × Head)) (f g : Demand) : List Nat :=
  TypeRelabel.names f ++ TypeRelabel.names g ++ omissionNames holes

private def upperFor : List Nat → Nat
  | [] => 0
  | n::ns => max (n+1) (upperFor ns)

private theorem upper_for (xs : List Nat) : Below (upperFor xs) xs := by
  induction xs with
  | nil => simp [Below]
  | cons i rest ih =>
    intro j seen
    rcases List.mem_cons.mp seen with rfl | hit
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih j hit) (Nat.le_max_right _ _)

def gateCut (holes : List (Head × Head)) (f g : Demand) : Nat :=
  upperFor (knownGateNames holes f g)

private theorem bounded_head_of (cut : Nat) (h : Head) :
    Below cut (headNames h) → h ∈ boundedHeads cut := by
  cases h <;> simp [Below,headNames,boundedHeads]

theorem gate_cover_finite (holes : List (Head × Head)) (k : Nat) (f g : Demand) :
    let cut := gateCut holes f g
    let width := cut+gateWitnessNodes cut f g
    (∀ a : MonoTy, FitsAt (omitCasts holes) k a f → FitsAt (omitCasts holes) k a g) ↔
      ∀ a : MonoTy, GroundCheck.nodeCount a ≤ gateWitnessNodes cut f g →
        Below width (TypeRelabel.names a) →
        FitsAt (omitCasts holes) k a f → FitsAt (omitCasts holes) k a g := by
  let cut := gateCut holes f g
  change _ ↔ ∀ a : MonoTy, GroundCheck.nodeCount a ≤ gateWitnessNodes cut f g →
    Below (cut+gateWitnessNodes cut f g) (TypeRelabel.names a) →
    FitsAt (omitCasts holes) k a f → FitsAt (omitCasts holes) k a g
  have scope := upper_for (knownGateNames holes f g)
  have left : Below cut (TypeRelabel.names f) :=
    fun l h => scope l (List.mem_append_left _ (List.mem_append_left _ h))
  have right : Below cut (TypeRelabel.names g) :=
    fun l h => scope l (List.mem_append_left _ (List.mem_append_right _ h))
  apply gate_entailment_reference holes cut k f g _ left right
  rintro ⟨head,tail⟩ loc
  have nameOK : Below cut (headNames head ++ headNames tail) := by
    intro i appears
    have belongs : i ∈ omissionNames holes :=
      List.mem_flatMap.mpr ⟨(head,tail),loc,appears⟩
    exact scope i (List.mem_append_right _ belongs)
  obtain ⟨h1,h2⟩ := (below_append _ _ _).mp nameOK
  exact List.mem_flatMap.mpr ⟨head,bounded_head_of cut head h1,
    List.mem_map.mpr ⟨tail,bounded_head_of cut tail h2,rfl⟩⟩

#print axioms checkArgument
#print axioms observe_with_omissions_exact
#print axioms gate_cover_finite
end

#print axioms check
#print axioms check_exact

end
end SparseSeparation

end ClosedCastPlan

#print axioms ClosedCallDomain.transport_at
#print axioms accepts_cast_arrow_iff
#print axioms ClosedCastPlan.compile
#print axioms ClosedCastPlan.exact_in_table
#print axioms ClosedCastPlan.no_plan_iff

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

theorem closed_ceiling_rename {A B : Type} (f : A → B) (t : Ty A .producer) :
    closedCeilingDemand (t.subst (fun _ i => .param (f i))) = closedCeilingDemand t := by
  simp only [closedCeilingDemand,endpoint_read_rename]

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

private def appendFresh (prior incoming : PathSet) : PathSet :=
  prior ++ (incoming.filter (fun ask => !prior.contains ask)).eraseDups

private theorem mem_append_fresh {prior incoming : PathSet} {ask : Ask} :
    ask ∈ appendFresh prior incoming ↔ ask ∈ prior ∨ ask ∈ incoming := by
  by_cases used : ask ∈ prior <;> simp [appendFresh,used]

/-- Join all distinct requests from the previous frontier. An incomplete
model still cannot decide satisfiability; every written edge and terminal
is checked after reconstruction. -/
private def improve {n : Nat} (previous : Paths n) (memo : Paths n) (e : Link n) : Paths n :=
  let candidates := appendFresh (find memo e.start) (outgoing previous e)
  write e.start candidates memo

private def seed {n : Nat} (memo : Paths n) (c : Terminal n) : Paths n :=
  write c.slot (c.paths ++ find memo c.slot) memo

private def sweep {n : Nat} (links : List (Link n)) (previous : Paths n) : Paths n :=
  links.foldl (improve previous) previous

private def closePaths {n : Nat} (links : List (Link n)) (base : Paths n) : Nat → Paths n
  | 0 => base
  | k+1 => sweep links (closePaths links base k)


/-- Written requests are exactly the authored seeds, the one-field request
introduced by a labelled edge, and requests transported along written edges.
The index counts edge hops, including unlabelled subtype edges. -/
private inductive WrittenRequest {n : Nat} (links : List (Link n)) (base : Paths n) :
    Nat → Fin n → Ask → Prop where
  | seed {i path} (used : path ∈ find base i) : WrittenRequest links base 0 i path
  | field {e f} (written : e ∈ links) (label : e.label = some f) :
      WrittenRequest links base 1 e.start ⟨[f], .any⟩
  | follow {e k path} (written : e ∈ links)
      (tail : WrittenRequest links base k e.into path) :
      WrittenRequest links base (k+1) e.start (e.prepend path)

private theorem mem_improve_iff {n : Nat} (prev memo : Paths n) (e : Link n)
    (i : Fin n) (ask : Ask) :
    ask ∈ find (improve prev memo e) i ↔
      ask ∈ find memo i ∨ (i = e.start ∧ ask ∈ outgoing prev e) := by
  by_cases same : i = e.start
  · subst i
    simp only [improve,find_write,ite_true,mem_append_fresh,true_and]
  · have different : i.val ≠ e.start.val := fun h => same (Fin.ext h)
    simp [improve,find_write,different,same]

private theorem mem_fold_improve_iff {n : Nat} (prev memo : Paths n)
    (edges : List (Link n)) (i : Fin n) (ask : Ask) :
    ask ∈ find (edges.foldl (improve prev) memo) i ↔
      ask ∈ find memo i ∨ ∃ e ∈ edges, i = e.start ∧ ask ∈ outgoing prev e := by
  induction edges generalizing memo with
  | nil => simp
  | cons e tail ih =>
    rw [List.foldl_cons,ih,mem_improve_iff]
    constructor
    · rintro ((existing | fromFirst) | ⟨later, written, fromLater⟩)
      · exact Or.inl existing
      · exact Or.inr ⟨e,List.mem_cons_self,fromFirst⟩
      · exact Or.inr ⟨later,List.mem_cons_of_mem _ written,fromLater⟩
    · rintro (existing | ⟨came, written, fromEdge⟩)
      · exact Or.inl (Or.inl existing)
      · rcases List.mem_cons.mp written with rfl | fromTail
        · exact Or.inl (Or.inr fromEdge)
        · exact Or.inr ⟨came,fromTail,fromEdge⟩

private theorem mem_outgoing_iff {n : Nat} (prev : Paths n) (e : Link n) (ask : Ask) :
    ask ∈ outgoing prev e ↔
      (∃ f, e.label = some f ∧ ask = ⟨[f], .any⟩) ∨
      ∃ tail ∈ find prev e.into, e.prepend tail = ask := by
  cases e with
  | mk i j label =>
    cases label <;>
      simp [outgoing,Link.prepend,List.mem_map,eq_comm (a := ask)]

/-- No width-based truncation: each request authored along at most `hops`
edges reaches this table, and the table contains no request without such
a written derivation. -/
private theorem mem_close_paths_iff_written {n : Nat}
    (links : List (Link n)) (base : Paths n) (i : Fin n) (ask : Ask) (hops : Nat) :
    ask ∈ find (closePaths links base hops) i ↔
      ∃ k ≤ hops, WrittenRequest links base k i ask := by
  induction hops generalizing i ask with
  | zero =>
    constructor
    · intro h
      exact ⟨0, Nat.le_refl 0, .seed h⟩
    · rintro ⟨h,le,written⟩
      have eq : h = 0 := Nat.eq_zero_of_le_zero le
      subst h
      cases written with
      | seed h => exact h
  | succ hops ih =>
    simp only [closePaths,sweep,mem_fold_improve_iff]
    constructor
    · rintro (carry | ⟨e,edge,rfl,out⟩)
      · obtain ⟨h,le,written⟩ := (ih _ _).mp carry
        exact ⟨h,by omega,written⟩
      · rcases (mem_outgoing_iff _ _ _).mp out with ⟨f,label,rfl⟩ | ⟨tail,seen,rfl⟩
        · exact ⟨1,by omega,.field edge label⟩
        · obtain ⟨h,le,written⟩ := (ih _ _).mp seen
          exact ⟨h+1,by omega,.follow edge written⟩
    · rintro ⟨h,le,written⟩
      cases written with
      | seed used => exact Or.inl ((ih _ _).mpr ⟨0,by omega,.seed used⟩)
      | field written label =>
        exact Or.inr ⟨_,written,rfl,(mem_outgoing_iff _ _ _).mpr (Or.inl ⟨_,label,rfl⟩)⟩
      | follow written prior =>
        exact Or.inr ⟨_,written,rfl,(mem_outgoing_iff _ _ _).mpr (Or.inr
          ⟨_,(ih _ _).mpr ⟨_,by omega,prior⟩,rfl⟩)⟩


/-- The list records the source of each step which contributes to a
request. It is proof-only and is not part of the executable table. -/
private inductive RequestTrail {n : Nat} (links : List (Link n)) (base : Paths n) :
    Fin n → Ask → List (Fin n) → Prop where
  | seed {i ask} (used : ask ∈ find base i) : RequestTrail links base i ask []
  | field {e f} (written : e ∈ links) (label : e.label = some f) :
      RequestTrail links base e.start ⟨[f], .any⟩ [e.start]
  | follow {e ask seen} (written : e ∈ links)
      (tail : RequestTrail links base e.into ask seen) :
      RequestTrail links base e.start (e.prepend ask) (e.start :: seen)

private theorem WrittenRequest.has_trail {n : Nat} {ls : List (Link n)} {base : Paths n}
    {k i a} (h : WrittenRequest ls base k i a) : ∃ seen, RequestTrail ls base i a seen := by
  induction h with
  | seed used => exact ⟨[],.seed used⟩
  | field written label => exact ⟨_,.field written label⟩
  | follow written _ ih =>
    obtain ⟨seen,tail⟩ := ih
    exact ⟨_,.follow written tail⟩

private theorem RequestTrail.to_written {n : Nat} {ls : List (Link n)} {base : Paths n}
    {i a seen} (h : RequestTrail ls base i a seen) : WrittenRequest ls base seen.length i a := by
  induction h with
  | seed used => exact .seed used
  | field written label => exact .field written label
  | follow written _ ih => exact .follow written ih

private theorem RequestTrail.seen_written_source {n : Nat} {ls : List (Link n)} {base : Paths n}
    {i a seen} (h : RequestTrail ls base i a seen) : seen ⊆ ls.map Link.start := by
  induction h with
  | seed => simp
  | field written _ =>
    intro j mem
    rcases List.mem_singleton.mp mem with rfl
    exact List.mem_map.mpr ⟨_,written,rfl⟩
  | follow written _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact List.mem_map.mpr ⟨_,written,rfl⟩
    · exact ih rest

private def RankAllowsSilentCycles {n : Nat} (ls : List (Link n)) (rank : Fin n → Nat) : Prop :=
  (∀ e ∈ ls, rank e.into ≤ rank e.start) ∧
  (∀ e ∈ ls, ∀ f, e.label = some f → rank e.into < rank e.start)

private theorem silent_of_rank_eq {n : Nat} {ls : List (Link n)} {rank : Fin n → Nat}
    (allowed : RankAllowsSilentCycles ls rank) {e : Link n}
    (used : e ∈ ls) (same : rank e.into = rank e.start) : e.label = none := by
  cases label : e.label with
  | none => rfl
  | some f =>
    have smaller := allowed.2 e used f label
    omega

private theorem RequestTrail.rank_le_of_seen {n : Nat} {ls : List (Link n)}
    {base : Paths n} {rank : Fin n → Nat} (allowed : RankAllowsSilentCycles ls rank)
    {i a seen} (trail : RequestTrail ls base i a seen) {j : Fin n} (member : j ∈ seen) :
    rank j ≤ rank i := by
  induction trail with
  | seed => contradiction
  | field written label =>
    rw [List.mem_singleton] at member
    simp [member]
  | follow written _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih later) (allowed.1 _ written)

private theorem RequestTrail.suffix_at_equal_rank {n : Nat} {ls : List (Link n)}
    {base : Paths n} {rank : Fin n → Nat} (allowed : RankAllowsSilentCycles ls rank)
    {i a seen} (trail : RequestTrail ls base i a seen) {j : Fin n}
    (member : j ∈ seen) (same : rank i = rank j) (distinct : seen.Nodup) :
    ∃ rest, RequestTrail ls base j a rest ∧ rest.Nodup := by
  induction trail with
  | seed => contradiction
  | field written label =>
    rcases List.mem_singleton.mp member with rfl
    exact ⟨_,.field written label,distinct⟩
  | @follow e ask prior written tail ih =>
    rcases List.mem_cons.mp member with head | later
    · subst j
      exact ⟨_,.follow written tail,distinct⟩
    · have lower := tail.rank_le_of_seen allowed later
      have upper := allowed.1 e written
      have eqTarget : rank e.into = rank j := by omega
      have sameEdge : rank e.into = rank e.start := by omega
      have silent := silent_of_rank_eq allowed written sameEdge
      simpa only [Link.prepend,silent] using ih later eqTarget (List.nodup_cons.mp distinct).2

private theorem RequestTrail.remove_silent_cycles {n : Nat} {ls : List (Link n)}
    {base : Paths n} {rank : Fin n → Nat} (allowed : RankAllowsSilentCycles ls rank)
    {i a seen} (trail : RequestTrail ls base i a seen) :
    ∃ short, RequestTrail ls base i a short ∧ short.Nodup := by
  induction trail with
  | seed used => exact ⟨[],.seed used,List.nodup_nil⟩
  | field written label => exact ⟨_,.field written label,by simp⟩
  | @follow e ask visited written tail ih =>
    obtain ⟨short, shortened, distinct⟩ := ih
    by_cases revisited : e.start ∈ short
    · have lower := shortened.rank_le_of_seen allowed revisited
      have same : rank e.into = rank e.start := Nat.le_antisymm (allowed.1 e written) lower
      have silent := silent_of_rank_eq allowed written same
      simpa only [Link.prepend,silent] using
        shortened.suffix_at_equal_rank allowed revisited same distinct
    · exact ⟨_,.follow written shortened,List.nodup_cons.mpr ⟨revisited,distinct⟩⟩

/-- A rank which can stay constant only on unlabelled edges permits
subtype cycles. Every written request has a route of at most one hop
per written source: a return to the same source traverses only silent
edges and can be deleted without changing the requested path or head. -/
private theorem mem_close_paths_ranked {n : Nat} (links : List (Link n)) (base : Paths n)
    (rank : Fin n → Nat) (allowed : RankAllowsSilentCycles links rank) (i : Fin n) (ask : Ask) :
    ask ∈ find (closePaths links base links.length) i ↔
      ∃ k, WrittenRequest links base k i ask := by
  rw [mem_close_paths_iff_written]
  constructor
  · rintro ⟨k,_,written⟩
    exact ⟨k,written⟩
  · rintro ⟨k,written⟩
    obtain ⟨seen,route⟩ := written.has_trail
    obtain ⟨short,shorter,distinct⟩ := route.remove_silent_cycles allowed
    have length := distinct.length_le_of_subset shorter.seen_written_source
    exact ⟨_,by simpa only [List.length_map] using length,shorter.to_written⟩

/-- One step carried out at the start is the same as one at the end
of a fixed-length sweep sequence. -/
private theorem close_paths_shift {n : Nat} (links : List (Link n)) (base : Paths n)
    (hops : Nat) :
    closePaths links (sweep links base) hops = sweep links (closePaths links base hops) := by
  induction hops with
  | zero => rfl
  | succ hops ih =>
    simpa only [closePaths] using congrArg (sweep links) ih

private theorem close_paths_fixed {n : Nat} (links : List (Link n)) (base : Paths n)
    (fixed : sweep links base = base) (hops : Nat) :
    closePaths links base hops = base := by
  induction hops with
  | zero => rfl
  | succ hops ih => simp only [closePaths,ih,fixed]

private def pathsSame {n : Nat} : Paths n → Paths n → Bool
  | [], [] => true
  | (i,a)::as, (j,b)::bs => (i.val == j.val) && (a == b) && pathsSame as bs
  | _, _ => false

private theorem paths_same_iff {n : Nat} (a b : Paths n) :
    pathsSame a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [pathsSame]
  | cons x xs ih =>
    rcases x with ⟨i,a⟩
    cases b with
    | nil => simp [pathsSame]
    | cons y ys =>
      rcases y with ⟨j,b⟩
      simp only [pathsSame,Bool.and_eq_true,beq_iff_eq,ih,List.cons.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h,rfl⟩,rfl⟩
        exact ⟨⟨Fin.ext h,rfl⟩,rfl⟩
      · rintro ⟨⟨rfl,rfl⟩,rfl⟩
        exact ⟨⟨rfl,rfl⟩,rfl⟩

/-- The same exact finite sweep, terminating early only when a complete
round is identical. In particular a large but shallow table never spends
a pass for each written edge after it has stopped changing. -/
private def closePathsFast {n : Nat} (links : List (Link n)) : Nat → Paths n → Paths n
  | 0, base => base
  | hops+1, base =>
    let next := sweep links base
    if pathsSame next base then base else closePathsFast links hops next

private theorem close_paths_fast_eq {n : Nat} (links : List (Link n)) (hops : Nat) (base : Paths n) :
    closePathsFast links hops base = closePaths links base hops := by
  induction hops generalizing base with
  | zero => rfl
  | succ hops ih =>
    simp only [closePathsFast]
    split
    · rename_i same
      exact (close_paths_fixed links base ((paths_same_iff _ _).mp same) _).symm
    · exact (ih _).trans (close_paths_shift links base hops)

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
  rcases (mem_improve_iff _ _ _ _ _).mp used with prior | ⟨rfl, added⟩
  · exact current i path prior
  · exact outgoing_necessary a previous e edge prev path added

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
  closePathsFast links links.length (terminals.foldl seed [])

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
    rw [← close_paths_fast_eq] at necessity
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


namespace ProductiveLoop

/-- The finite values approaching the one-field loop: place bottom
after an arbitrary number of actual records. -/
def chain (label : Nat) (p : Polarity) : Nat → Ty Empty p
  | 0 => .never
  | h+1 => .record (.cons label (chain label p h) .nil)

theorem chain_loop (label n : Nat) :
    Subtype (chain label .producer n)
      (.record (.cons label (chain label .producer n) .nil)) := by
  induction n with
  | zero => exact Order.never_is_bottom _
  | succ n ih =>
    apply RecordOrder.covariant
    apply RecordOrder.consCovariant _ ih
    intro f d seen
    simp [CastExtension.fieldAt] at seen

private def fieldWord (label : Nat) : Nat → Probe → Probe
  | 0 => id
  | n+1 => fun q => .field label (fieldWord label n q)

private def wordDemand (label : Nat) : Nat → Demand
  | 0 => .any
  | n+1 => .record (.cons label (wordDemand label n) .nil)

private theorem loops_accept_each_word (label : Nat) (t : MonoTy)
    (closed : Subtype t (.record (.cons label t .nil))) (n : Nat) :
    Accepts CastTable.empty t (wordDemand label n) := by
  induction n with
  | zero => exact FunctionOrder.acceptsAny _ _
  | succ n ih =>
    apply closed CastTable.empty _
    apply (RecordOrder.record_acceptance _ _ _).mpr
    intro f d seen
    by_cases same : label = f
    · subst f
      have eq : wordDemand label n = d := by simpa [wordDemand,CastExtension.fieldAt] using seen
      subst d
      exact ⟨t,by simp [CastExtension.fieldAt],ih⟩
    · simp [CastExtension.fieldAt,same] at seen

private theorem word_observed (label n : Nat) :
    (fieldWord label n .trivial).holdsAt CastTable.empty 0 (wordDemand label n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact (CastExtension.holds_field _ _ _ _ _).mpr
      ⟨wordDemand label n,by simp [CastExtension.fieldAt],ih⟩

/-- The same finite prefix, but without a bottom at its end. -/
private def topChain (label : Nat) : Nat → MonoTy
  | 0 => .any
  | n+1 => .record (.cons label (topChain label n) .nil)

private theorem top_chain_lacks_next (label n : Nat) :
    ¬ (fieldWord label (n+1) .trivial).holdsAt CastTable.empty 0 (topChain label n) := by
  induction n with
  | zero => simp [fieldWord,topChain,Probe.holdsAt,Probe.step]
  | succ n ih =>
    intro has
    obtain ⟨child,seen,holds⟩ :=
      (CastExtension.holds_field CastTable.empty 0 (.cons label (topChain label n) .nil)
        label (fieldWord label (n+1) .trivial)).mp has
    have same : topChain label n = child := by simpa [CastExtension.fieldAt] using seen
    cases same
    exact ih holds

/-- A finite demand admitted by all the bottom-truncated prefixes cannot
tell a sufficiently long top-truncated prefix from those loop models. -/
private theorem top_accepts_if_all_bottom (label fuel : Nat) (d : Demand)
    (small : GroundCheck.nodeCount d < fuel) (allBottom : ∀ j,
      Accepts CastTable.empty (chain label .producer j) d)
    (n : Nat) (enough : fuel ≤ n) : Accepts CastTable.empty (topChain label n) d := by
  induction fuel generalizing d n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => omega
    | succ n =>
      have next : fuel ≤ n := by omega
      cases d with
      | any => exact FunctionOrder.acceptsAny _ _
      | param i => exact nomatch i
      | int =>
        have h := allBottom 1 0 .int (Or.inl rfl)
        exact False.elim h
      | bool =>
        have h := allBottom 1 0 .bool (Or.inl rfl)
        exact False.elim h
      | unit =>
        have h := allBottom 1 0 .unit (Or.inl rfl)
        exact False.elim h
      | nominal c =>
        have h := allBottom 1 0 (.nominal c) (Or.inl rfl)
        exact False.elim h
      | never =>
        have h := allBottom 1 0 .int True.intro
        exact False.elim h
      | arrow arg result =>
        have h := allBottom 1 0 (.call .never .trivial)
          ⟨True.intro,CastExtension.triv CastTable.empty 0 result⟩
        exact False.elim h
      | inter l r =>
        change 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < fuel+1 at small
        exact (Order.accepts_inter_iff _ _ _ _).mpr
          ⟨ih l (by omega) (fun k => ((Order.accepts_inter_iff _ _ _ _).mp (allBottom k)).1)
              (n+1) (by omega),
            ih r (by omega) (fun k => ((Order.accepts_inter_iff _ _ _ _).mp (allBottom k)).2)
              (n+1) (by omega)⟩
      | record row =>
        change 1+GroundCheck.fieldCount row < fuel+1 at small
        apply (RecordOrder.record_acceptance _ _ _).mpr
        intro f required seen
        have bottomField (j : Nat) := (RecordOrder.record_acceptance _ _ _).mp
          (allBottom (j+1)) f required seen
        by_cases same : label = f
        · subst f
          have acceptedChild (j : Nat) :
              Accepts CastTable.empty (chain label .producer j) required := by
            obtain ⟨p,found,accepted⟩ := bottomField j
            change CastExtension.fieldAt (.cons label (chain label .producer j) .nil) label = some p at found
            have eq : chain label .producer j = p := by simpa [CastExtension.fieldAt] using found
            simpa only [eq] using accepted
          have size := GroundCheck.fieldNodeCount row label required seen
          exact ⟨topChain label n,by simp [CastExtension.fieldAt],
            ih required (by omega) acceptedChild n next⟩
        · obtain ⟨p,found,_⟩ := bottomField 0
          change CastExtension.fieldAt (.cons label (chain label .producer 0) .nil) f = some p at found
          simp [CastExtension.fieldAt,same] at found


private theorem chains_mono (label : Nat) {a b : Nat} (ante : a ≤ b) :
    Subtype (chain label .producer a) (chain label .producer b) := by
  induction ante with
  | refl => exact Order.subtype_refl _
  | step _ ih => exact Order.subtype_trans ih (chain_loop label _)

private theorem bottom_chain_below_top (label n : Nat) :
    Subtype (chain label .producer n) (topChain label n) := by
  induction n with
  | zero => exact Order.never_is_bottom _
  | succ n ih =>
    apply RecordOrder.covariant
    apply RecordOrder.consCovariant _ ih
    intro f d seen
    simp [CastExtension.fieldAt] at seen

private theorem eventual_same_on_demand (label : Nat) (d : Demand) :
    ∃ lo, ∀ n ≥ lo, Accepts CastTable.empty (chain label .producer n) d ↔
      Accepts CastTable.empty (topChain label n) d := by
  classical
  by_cases all : ∀ j, Accepts CastTable.empty (chain label .producer j) d
  · refine ⟨GroundCheck.nodeCount d + 1, fun n large => ?_⟩
    exact ⟨fun _ => top_accepts_if_all_bottom label _ d (by simp) all n large, fun _ => all n⟩
  · obtain ⟨j,failed⟩ := Classical.not_forall.mp all
    refine ⟨j,fun n later => ?_⟩
    have stillFailed (tested : Accepts CastTable.empty (chain label .producer n) d) : False :=
      failed (chains_mono label later CastTable.empty d tested)
    exact ⟨fun isBottom => False.elim (stillFailed isBottom),
      fun isTop => bottom_chain_below_top label n CastTable.empty d isTop⟩

private theorem eventual_same_on_panel (label : Nat) (ds : List Demand) :
    ∃ lo, ∀ n ≥ lo, ∀ d ∈ ds, Accepts CastTable.empty (chain label .producer n) d ↔
      Accepts CastTable.empty (topChain label n) d := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨here,agrees⟩ := eventual_same_on_demand label d
    obtain ⟨other,rest⟩ := ih
    refine ⟨max here other,fun n large test present => ?_⟩
    rcases List.mem_cons.mp present with rfl | later
    · exact agrees _ (Nat.le_trans (Nat.le_max_left _ _) large)
    · exact rest _ (Nat.le_trans (Nat.le_max_right _ _) large) _ later

/-- No fixed finite panel of closed demands decides this productive
loop by testing the incoming producer. One finite model and one finite
non-model have the same answers to every demand in the panel. -/
theorem no_finite_demand_panel (label : Nat) (ds : List Demand) :
    ∃ a b : MonoTy,
      Subtype a (.record (.cons label a .nil)) ∧
      ¬ Subtype b (.record (.cons label b .nil)) ∧
      (∀ d ∈ ds, Accepts CastTable.empty a d ↔ Accepts CastTable.empty b d) := by
  obtain ⟨n,same⟩ := eventual_same_on_panel label ds
  refine ⟨chain label .producer n,topChain label n,chain_loop label n,?_,same n (Nat.le_refl _)⟩
  intro cycle
  exact top_chain_lacks_next label n
    (loops_accept_each_word label _ cycle (n+1) _ _ (word_observed label (n+1)))

/-- In particular, there is no single finite closed demand representing
the productive loop, even with arbitrary arrows and intersections. -/
theorem no_finite_demand_exactly_describes_loop (label : Nat) (d : Demand) :
    ¬ ∀ a : MonoTy, Accepts CastTable.empty a d ↔
      Subtype a (.record (.cons label a .nil)) := by
  intro proposed
  obtain ⟨a,b,model,notModel,same⟩ := no_finite_demand_panel label [d]
  exact notModel ((proposed b).mp ((same d List.mem_cons_self).mp ((proposed a).mpr model)))

/-- Follow the demanded field through the actual incoming producer.
Every union arm must reach bottom. The clock is a bound on the given
syntax tree; it is not a limit on the number or depth of candidate types. -/
private def incomingDepth (label : Nat) : Nat → MonoTy → Option Nat
  | 0,_ => none
  | fuel+1,t =>
    match t with
    | .never => some 0
    | .union a b => do
      let da ← incomingDepth label fuel a
      let db ← incomingDepth label fuel b
      some (max da db)
    | .record row => do
      let child ← CastExtension.fieldAt row label
      let d ← incomingDepth label fuel child
      some (d+1)
    | _ => none

private theorem incoming_depth_sound (label fuel : Nat) (t : MonoTy) (n : Nat)
    (seen : incomingDepth label fuel t = some n) :
    Subtype t (chain label .producer n) := by
  induction fuel generalizing t n with
  | zero => contradiction
  | succ fuel ih =>
    cases t <;> try contradiction
    case never => exact Order.never_is_bottom _
    case union a b =>
      unfold incomingDepth at seen
      cases left : incomingDepth label fuel a with
      | none => simp [left] at seen
      | some u =>
        cases right : incomingDepth label fuel b with
        | none => simp [left,right] at seen
        | some v =>
          have eq : max u v = n := by simpa [left,right] using seen
          subst n
          have ha := Order.subtype_trans (ih a u left) (chains_mono label (Nat.le_max_left u v))
          have hb := Order.subtype_trans (ih b v right) (chains_mono label (Nat.le_max_right u v))
          exact fun c d h => (Order.accepts_union_iff _ _ _ _).mpr ⟨ha c d h,hb c d h⟩
    case record row =>
      unfold incomingDepth at seen
      cases found : CastExtension.fieldAt row label with
      | none => simp [found] at seen
      | some child =>
        cases result : incomingDepth label fuel child with
        | none => simp [found,result] at seen
        | some m =>
          have eq : m+1 = n := by simpa [found,result] using seen
          subst n
          apply RecordOrder.covariant
          intro f required got
          by_cases same : label = f
          · subst f
            have eq : chain label .producer m = required := by
              simpa [CastExtension.fieldAt] using got
            subst required
            exact ⟨child,found,ih child m result⟩
          · simp [CastExtension.fieldAt,same] at got

private theorem incoming_depth_complete (label fuel : Nat) (t : MonoTy)
    (high : GroundCheck.nodeCount t < fuel)
    (all : ∀ n, (fieldWord label n .trivial).holdsAt CastTable.empty 0 t) :
    ∃ n, incomingDepth label fuel t = some n := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    have first := all 1
    cases t with
    | never => exact ⟨0,rfl⟩
    | param i => exact nomatch i
    | union a b =>
      change 1+GroundCheck.nodeCount a+GroundCheck.nodeCount b < fuel+1 at high
      have both (n : Nat) : (fieldWord label n .trivial).holdsAt CastTable.empty 0 a ∧
          (fieldWord label n .trivial).holdsAt CastTable.empty 0 b := by
        cases n with
        | zero => exact ⟨CastExtension.triv _ _ _,CastExtension.triv _ _ _⟩
        | succ n => exact all (n+1)
      obtain ⟨u,left⟩ := ih a (by omega) (fun n => (both n).1)
      obtain ⟨v,right⟩ := ih b (by omega) (fun n => (both n).2)
      exact ⟨max u v,by simp [incomingDepth,left,right]⟩
    | record row =>
      change 1+GroundCheck.fieldCount row < fuel+1 at high
      obtain ⟨child,found,_⟩ :=
        (CastExtension.holds_field CastTable.empty 0 row label .trivial).mp first
      have short := GroundCheck.fieldNodeCount row label child found
      have allChild (n : Nat) : (fieldWord label n .trivial).holdsAt CastTable.empty 0 child := by
        obtain ⟨other,there,held⟩ :=
          (CastExtension.holds_field CastTable.empty 0 row label (fieldWord label n .trivial)).mp (all (n+1))
        rw [found] at there
        cases there
        exact held
      obtain ⟨m,out⟩ := ih child (by omega) allChild
      exact ⟨m+1,by simp [incomingDepth,found,out]⟩
    | _ => simp [fieldWord,Probe.holdsAt,Probe.step] at first

private theorem chain_same_observations (label n : Nat) (p q : Polarity) (casts : CastTable)
    (depth : Nat) (probe : Probe) :
    probe.holdsAt casts depth (chain label p n) ↔ probe.holdsAt casts depth (chain label q n) := by
  induction n generalizing probe with
  | zero => exact ⟨fun _ => FunctionOrder.neverProbe _ _ _,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | succ n ih =>
    cases probe <;> try (cases depth <;> rfl)
    case field field child =>
      simp only [chain,CastExtension.holds_field]
      by_cases same : label = field
      · subst field
        simpa [CastExtension.fieldAt] using ih child
      · simp [CastExtension.fieldAt,same]

/-- With the incoming producer known, a coherent pair satisfying the
loop exists exactly when the incoming producer is below some finite
same-label chain ending at bottom. The proof computes a sufficient
depth from the incoming syntax, not from upper-only demands. -/
theorem loop_has_paired_model_iff_chain (label : Nat) (incoming : MonoTy) :
    (∃ (a : MonoTy) (d : Demand),
        (∀ c k q, Probe.holdsAt c k a q → Probe.holdsAt c k d q) ∧
        Subtype a (.record (.cons label a .nil)) ∧ Accepts CastTable.empty incoming d) ↔
      ∃ n, Subtype incoming (chain label .producer n) := by
  constructor
  · rintro ⟨a,d,mirror,loop,low⟩
    have seen (n : Nat) :=
      low 0 (fieldWord label n .trivial) (mirror CastTable.empty 0 _
        (loops_accept_each_word label a loop n 0 _ (word_observed label n)))
    obtain ⟨n,yes⟩ := incoming_depth_complete label (GroundCheck.nodeCount incoming+1)
      incoming (by omega) seen
    exact ⟨n,incoming_depth_sound label _ _ _ yes⟩
  · rintro ⟨n,below⟩
    have fits : Accepts CastTable.empty (chain label .producer n) (chain label .demand n) :=
      fun k q held => (chain_same_observations label n .demand .producer _ k q).mp held
    exact ⟨chain label .producer n,chain label .demand n,
      fun c k q h => (chain_same_observations label n .producer .demand c k q).mp h,
      chain_loop label n,below CastTable.empty _ fits⟩

end ProductiveLoop

end SignedPaths
end Yulang.Goal.ProjectionGraph

namespace Yulang.Goal.ProjectionGraph.RankedProjection
abbrev Word := Nat × List Nat
def extend (w : Word) (l : Nat) : Word := (w.1,w.2 ++ [l])

def Written {n : Nat} (es : List (Edge n)) (w : Fin n → Word) : Prop :=
  ∀ e ∈ es, w e.payload = extend (w e.receiver) e.label

def Preserves {n : Nat} (p : Partition n) (w : Fin n → Word) : Prop :=
  p.size = n ∧ ∀ i, w (p.rep i) = w i

private def redirect {n : Nat} (p : Partition n) (drop stay : Fin n) : Partition n :=
  p.map fun i => if i = drop then stay else i

private theorem redirect_read {n : Nat} (p : Partition n) (sz : p.size = n)
    (drop stay i : Fin n) :
    (redirect p drop stay).rep i = if p.rep i = drop then stay else p.rep i := by
  have v : i.val < p.size := by simp [sz]
  unfold Partition.rep
  simp [redirect,Array.getD,v]

private theorem preserves_redirect {n : Nat} (p : Partition n) (w : Fin n → Word)
    (h : Preserves p w) (drop stay : Fin n) (same : w stay = w drop) :
    Preserves (redirect p drop stay) w := by
  refine ⟨by simp [redirect,h.1],?_⟩
  intro i
  rw [redirect_read p h.1]
  split
  · rename_i eq
    rw [same,←eq,h.2]
  · exact h.2 i

private theorem preserves_merge {n : Nat} (p : Partition n) (w : Fin n → Word)
    (h : Preserves p w) (i j : Fin n) (same : w i = w j) :
    Preserves (merge p i j) w := by
  have same' : w (p.rep i)=w (p.rep j) := by rw [h.2,h.2,same]
  unfold merge
  dsimp only
  split
  · exact h
  split
  · exact preserves_redirect p w h _ _ same'
  · exact preserves_redirect p w h _ _ same'.symm

private theorem preserves_agree {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (laws : Written es w) (p : Partition n) (h : Preserves p w)
    (a b : Edge n) (ha : a ∈ es) (hb : b ∈ es) :
    Preserves (agree p a b) w := by
  unfold agree
  split
  · rename_i ready
    obtain ⟨lab,receivers⟩ := Bool.and_eq_true_iff.mp ready
    have hl : a.label = b.label := beq_iff_eq.mp lab
    have he : p.rep a.receiver = p.rep b.receiver := beq_iff_eq.mp receivers
    have hu : w a.receiver = w b.receiver := by rw [← h.2 a.receiver,← h.2 b.receiver,he]
    exact preserves_merge p w h _ _ (by rw [laws a ha,laws b hb,hu,hl])
  · exact h

private theorem preserves_fold {n : Nat} {A : Type} (p : Partition n) (w : Fin n → Word)
    (step : Partition n → A → Partition n) (xs : List A)
    (holds : ∀ r, Preserves r w → ∀ x ∈ xs, Preserves (step r x) w)
    (hp : Preserves p w) : Preserves (xs.foldl step p) w := by
  induction xs generalizing p with
  | nil => exact hp
  | cons a tail ih =>
    exact ih (step p a) (fun r hr x hx => holds r hr x (List.mem_cons_of_mem a hx))
      (holds p hp a List.mem_cons_self)

private theorem preserves_round {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (laws : Written es w) (p : Partition n) (h : Preserves p w) :
    Preserves (round es p) w := by
  unfold round
  exact preserves_fold p w _ es
    (fun r hr a ha => preserves_fold r w _ es
      (fun q hq b hb => preserves_agree es w laws q hq a b ha hb) hr) h

theorem preserves_saturation {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (laws : Written es w) (p : Partition n) (h : Preserves p w) (fuel : Nat) :
    Preserves (saturate es fuel p) w := by
  induction fuel generalizing p with
  | zero => exact h
  | succ k ih =>
    unfold saturate
    dsimp only
    split
    · exact h
    · exact ih _ (preserves_round es w laws p h)

theorem written_relabel {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (laws : Written es w) (p : Partition n) (h : Preserves p w) :
    Written ((es.map (relabel p)).eraseDups) w := by
  intro e mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  change w (p.rep x.payload) = extend (w (p.rep x.receiver)) x.label
  rw [h.2,h.2,laws x hx]

theorem relabeled_keeps_words {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (laws : Written es w) :
    Written ((es.map (relabel (saturate es n (identity n)))).eraseDups) w :=
  written_relabel es w laws _ (preserves_saturation es w laws _ (by
    constructor
    · simp [identity]
    · intro i
      simp [identity,Partition.rep,Array.getD]) n)

inductive Walk {n : Nat} (edges : List (Edge n)) : Fin n → List Nat → Fin n → Prop where
  | nil (i) : Walk edges i [] i
  | step {i k j : Fin n} {l : Nat} {ls : List Nat}
      (edge : (⟨i,l,k⟩ : Edge n) ∈ edges) (tail : Walk edges k ls j) :
      Walk edges i (l::ls) j

theorem walk_words {n : Nat} {es : List (Edge n)} {w : Fin n → Word} (h : Written es w)
    {i j : Fin n} {ls : List Nat} (walk : Walk es i ls j) :
    w j = ((w i).1,(w i).2++ls) := by
  induction walk with
  | nil => simp
  | step edge _ ih =>
    rw [ih,h _ edge]
    simp [extend,List.append_assoc]

theorem walks_same_word {n : Nat} {es : List (Edge n)} {w : Fin n → Word} (h : Written es w)
    {i j : Fin n} {a b : List Nat} (one : Walk es i a j) (two : Walk es i b j) : a = b := by
  have hA := walk_words h one
  have hB := walk_words h two
  rw [hA] at hB
  exact List.append_inj_right (congrArg Prod.snd hB) rfl

theorem walk_has_no_cycle {n : Nat} {es : List (Edge n)} {w : Fin n → Word} (h : Written es w)
    {i : Fin n} {a : List Nat} (loop : Walk es i a i) : a = [] :=
  walks_same_word h loop (.nil i)

end Yulang.Goal.ProjectionGraph.RankedProjection

namespace Yulang.Goal.ProjectionGraph.RankedProjection

/-- A predecessor table with a decreasing rank computes the word at a node.
The necessary syntax proof has to establish these parent/rank hypotheses
for actual emitted rows, rather than assuming them from the test corpus. -/
def ancestorWord {n : Nat} (parents : Fin n → Option (Edge n)) (rank : Fin n → Nat)
    (earlier : ∀ i e, parents i = some e → rank e.receiver < rank i) (i : Fin n) : Word :=
  match _chosen : parents i with
  | none => (i.val,[])
  | some e => extend (ancestorWord parents rank earlier e.receiver) e.label
termination_by rank i
decreasing_by exact earlier i e _chosen

theorem word_of_ranked_predecessor {n : Nat} (es : List (Edge n))
    (parents : Fin n → Option (Edge n)) (rank : Fin n → Nat)
    (earlier : ∀ i e, parents i = some e → rank e.receiver < rank i)
    (registered : ∀ e ∈ es, parents e.payload = some e) :
    Written es (ancestorWord parents rank earlier) := by
  intro e mem
  rw [ancestorWord,registered e mem]

theorem different_labels_disjoint {n : Nat} {es : List (Edge n)} {w : Fin n → Word}
    (h : Written es w) {root sa sb endpt : Fin n} {l r : Nat} {a b : List Nat}
    (edgeA : (⟨root,l,sa⟩ : Edge n) ∈ es) (edgeB : (⟨root,r,sb⟩ : Edge n) ∈ es)
    (apart : l ≠ r) (left : Walk es sa a endpt) (right : Walk es sb b endpt) :
    False := by
  have same := walks_same_word h (.step edgeA left) (.step edgeB right)
  exact apart (List.cons.inj same).1

theorem branch_not_root {n : Nat} {es : List (Edge n)} {w : Fin n → Word}
    (h : Written es w) {root child : Fin n} {l : Nat} {a : List Nat}
    (edge : (⟨root,l,child⟩ : Edge n) ∈ es) (tail : Walk es child a root) : False := by
  have same := walk_has_no_cycle h (.step edge tail)
  cases same

end Yulang.Goal.ProjectionGraph.RankedProjection

namespace Yulang.Goal.ProjectionGraph.RankedProjection

/-- Each nonroot word is supplied by one declared predecessor, not merely
compatible with the edges that happen to be present. -/
def Anchored {n : Nat} (es : List (Edge n)) (w : Fin n → Word) : Prop :=
  ∀ i, w i = (i.val,[]) ∨
    ∃ e ∈ es, e.payload = i ∧ w i = extend (w e.receiver) e.label

theorem words_of_single_parent_anchored {n : Nat} (es : List (Edge n))
    (unique : ∀ e ∈ es, ∀ f ∈ es, e.payload = f.payload → e = f)
    (rank : Fin n → Nat) (earlier : ∀ e ∈ es, rank e.receiver < rank e.payload) :
    ∃ w, Written es w ∧ Anchored es w := by
  classical
  let parent (i : Fin n) : Option (Edge n) :=
    if h : ∃ e ∈ es, e.payload = i then some (Classical.choose h) else none
  have before : ∀ i e, parent i = some e → rank e.receiver < rank i := by
    intro i e hs
    unfold parent at hs
    split at hs
    · rename_i h
      have eq := Option.some.inj hs
      subst e
      have both := Classical.choose_spec h
      exact Nat.lt_of_lt_of_eq (earlier _ both.1) (congrArg rank both.2)
    · simp at hs
  have registered : ∀ e ∈ es, parent e.payload = some e := by
    intro e mem
    have present : ∃ f ∈ es, f.payload = e.payload := ⟨e,mem,rfl⟩
    have both := Classical.choose_spec present
    have same := unique _ both.1 e mem both.2
    simp [parent,present,same]
  refine ⟨ancestorWord parent rank before,word_of_ranked_predecessor es parent rank before registered,?_⟩
  intro i
  by_cases atI : ∃ e ∈ es, e.payload = i
  · have chosen : parent i = some (Classical.choose atI) := by simp [parent,atI]
    have facts := Classical.choose_spec atI
    refine .inr ⟨_,facts.1,facts.2,?_⟩
    rw [ancestorWord,chosen]
  · have absent : parent i = none := by simp [parent,atI]
    left
    rw [ancestorWord,absent]

/-- Drop the rootedness information when only path preservation is needed. -/
theorem words_of_single_parent {n : Nat} (es : List (Edge n))
    (unique : ∀ e ∈ es, ∀ f ∈ es, e.payload = f.payload → e = f)
    (rank : Fin n → Nat) (earlier : ∀ e ∈ es, rank e.receiver < rank e.payload) :
    ∃ w, Written es w := by
  obtain ⟨w,written,_⟩ := words_of_single_parent_anchored es unique rank earlier
  exact ⟨w,written⟩

end Yulang.Goal.ProjectionGraph.RankedProjection

namespace Yulang.Goal.ProjectionGraph.CertifiedExpansion
open RankedProjection

private theorem plan_member {n : Nat} {es : List (Edge n)} {i : Fin n} {e : Edge n}
    (mem : e ∈ plan es i) : e ∈ es ∧ e.receiver = i := by
  have h := List.mem_filter.mp (List.mem_eraseDups.mp mem)
  exact ⟨h.1,beq_iff_eq.mp h.2⟩

private theorem distinctLabelPlan {n : Nat} (l : List (Edge n))
    (identifies : ∀ e ∈ l, ∀ f ∈ l, e.label = f.label → e = f) :
    (l.eraseDups.map Edge.label).Nodup :=
  match l with
  | [] => by simp
  | e::tail => by
    rw [List.eraseDups_cons,List.map_cons,List.nodup_cons]
    constructor
    · intro repeated
      obtain ⟨f,fm,eq⟩ := List.mem_map.mp repeated
      obtain ⟨fm,notEq⟩ := List.mem_filter.mp (List.mem_eraseDups.mp fm)
      have same := identifies e List.mem_cons_self f (List.mem_cons_of_mem _ fm) eq.symm
      subst f
      simp at notEq
    · exact distinctLabelPlan _ (fun x hx y hy rel =>
        identifies x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
          y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1) rel)
termination_by l.length
decreasing_by
  have k := List.length_filter_le (l := tail) (p := fun f => !f == e)
  simp only [List.length_cons]
  omega

private theorem plan_labels_nodup {n : Nat} {es : List (Edge n)}
    (fits : consistent es = true) (i : Fin n) :
    ((plan es i).map Edge.label).Nodup := by
  unfold plan
  apply distinctLabelPlan
  intro e he f hf labs
  obtain ⟨em,er⟩ := List.mem_filter.mp he
  obtain ⟨fm,fr⟩ := List.mem_filter.mp hf
  have sameReceiver : e.receiver = f.receiver := (beq_iff_eq.mp er).trans (beq_iff_eq.mp fr).symm
  have payload := consistent_eq fits em fm sameReceiver labs
  cases e
  cases f
  simp_all

def OriginPaths {n : Nat} (es : List (Edge n)) (i : Fin n) (ls : List (Fin n)) : Prop :=
  ∀ j ∈ ls, ∃ path, Walk es i path j

def MemoPaths {n : Nat} (es : List (Edge n)) {w : Fin n → Nat} (m : CertMemo n w) : Prop :=
  ∀ i c, m.find i = some c → ∃ ls, c.origins = some ls ∧ OriginPaths es i ls

private abbrev ReadChild {n : Nat} {w : Fin n → Nat} (m : CertMemo n w) (e : Edge n) :=
  (m.find e.payload).map (fun c => (e.label,c))

private theorem receives_children {n : Nat} {w : Fin n → Nat} (m : CertMemo n w)
    (l : List (Edge n)) (fs : List (Nat × Certified n w))
    (read : l.mapM (ReadChild m) = some fs) :
    ∀ e ∈ l, ∃ c, m.find e.payload = some c := by
  induction l generalizing fs with
  | nil => simp
  | cons h tail ih =>
    cases gets : m.find h.payload with
    | none => simp [List.mapM_cons,ReadChild,gets] at read
    | some c =>
      cases later : tail.mapM (ReadChild m) with
      | none => simp [List.mapM_cons,ReadChild,gets,later] at read
      | some rs =>
        intro e he
        rcases List.mem_cons.mp he with rfl | mem
        · exact ⟨c,gets⟩
        · exact ih rs later _ mem

private theorem gather_paths {n : Nat} {w : Fin n → Nat} {es : List (Edge n)}
    (words : Fin n → Word) (written : Written es words) (m : CertMemo n w) (good : MemoPaths es m)
    (i : Fin n) (l : List (Edge n))
    (used : ∀ e ∈ l, e ∈ es ∧ e.receiver = i)
    (distinct : (l.map Edge.label).Nodup)
    (ready : ∀ e ∈ l, ∃ c, m.find e.payload = some c) :
    ∃ fs ls, l.mapM (ReadChild m) = some fs ∧ allOrigins fs = some ls ∧
      ls.Nodup ∧ i ∉ ls ∧
      ∀ j ∈ ls, ∃ e ∈ l, ∃ path, Walk es e.payload path j := by
  induction l with
  | nil => exact ⟨[],[], rfl, rfl, by simp, by simp, by simp⟩
  | cons e tail ih =>
    obtain ⟨c,head⟩ := ready e List.mem_cons_self
    obtain ⟨orig,picked,paths⟩ := good e.payload c head
    have em := used e List.mem_cons_self
    have eKey : (⟨i,e.label,e.payload⟩ : Edge n) = e := by
      cases e
      congr 1
      exact em.2.symm
    have newUsed : ∀ f ∈ tail, f ∈ es ∧ f.receiver = i :=
      fun f hf => used f (List.mem_cons_of_mem _ hf)
    obtain ⟨different,tailUnique⟩ := List.nodup_cons.mp distinct
    obtain ⟨rs,ls,tailRead,tailOrigins,nodup,avoids,fromTail⟩ :=
      ih newUsed tailUnique (fun f hf => ready f (List.mem_cons_of_mem _ hf))
    refine ⟨(e.label,c)::rs,orig++ls,?_,?_,?_,?_,?_⟩
    · simp [List.mapM_cons,ReadChild,head,tailRead]
    · change ((do
        let xs ← ((e.label,c)::rs).mapM (fun f => f.2.origins)
        pure xs.flatten) : Option (List (Fin n))) = some (orig++ls)
      simp only [List.mapM_cons,picked]
      cases rr : rs.mapM (fun f => f.2.origins) with
      | none => simp [allOrigins,rr] at tailOrigins
      | some raw =>
        have eq : raw.flatten = ls := by simpa [allOrigins,rr] using tailOrigins
        simp [eq]
    · refine List.nodup_append.mpr ⟨(c.sound orig picked).1,nodup,?_⟩
      intro j hj k hk together
      subst k
      obtain ⟨p,path⟩ := paths j hj
      obtain ⟨f,ft,q,tailPath⟩ := fromTail j hk
      have inf := newUsed f ft
      have fKey : (⟨i,f.label,f.payload⟩ : Edge n) = f := by
        cases f
        congr 1
        exact inf.2.symm
      have apart : e.label ≠ f.label := by
        intro eq
        exact different (eq ▸ List.mem_map_of_mem ft)
      exact different_labels_disjoint written (eKey ▸ em.1) (fKey ▸ inf.1) apart path tailPath
    · intro same
      rcases List.mem_append.mp same with belongs | belongs
      · obtain ⟨p,path⟩ := paths i belongs
        exact branch_not_root written (eKey ▸ em.1) path
      · exact avoids belongs
    · intro j hj
      rcases List.mem_append.mp hj with front | rest
      · obtain ⟨path,trace⟩ := paths j front
        exact ⟨e,List.mem_cons_self,path,trace⟩
      · obtain ⟨f,fm,path,trace⟩ := fromTail j rest
        exact ⟨f,List.mem_cons_of_mem _ fm,path,trace⟩

/-- Once its distinct labeled children have entries, the certified builder
for a path-ranked graph succeeds with real origins, without the legacy
constant cost guard. Every charged slot lies on one of its written paths. -/
theorem certNext_path_ready {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words) (checks : consistent es = true)
    (m : CertMemo n (itWeight es seed)) (good : MemoPaths es m) (i : Fin n)
    (ready : ∀ e ∈ plan es i, ∃ c, m.find e.payload = some c) :
    ∃ c ls, certNext es seed m i = some c ∧ c.origins = some ls ∧ OriginPaths es i ls := by
  cases eq : plan es i with
  | nil =>
    refine ⟨baseCert es seed i eq,[i],?_,rfl,?_⟩
    · unfold certNext
      split
      · rfl
      · rename_i hd tl no
        have impossible := eq.symm.trans no
        contradiction
    · intro j hj
      have same : j = i := by simpa using hj
      subst j
      exact ⟨[],Walk.nil i⟩
  | cons e tail =>
    have fits : ∀ f ∈ e::tail, f ∈ es ∧ f.receiver = i :=
      fun f hf => plan_member (eq ▸ hf)
    have different : ((e::tail).map Edge.label).Nodup := eq ▸ plan_labels_nodup checks i
    obtain ⟨fs,ls,read,origins,nd,notSelf,children⟩ :=
      gather_paths words written m good i (e::tail) fits different (fun f hf => ready f (eq ▸ hf))
    have goodJoin : (i::ls).Nodup := List.nodup_cons.mpr ⟨notSelf,nd⟩
    have count : itWeight es seed i = 2+fs.length := by
      calc
        itWeight es seed i = 2+(e::tail).length := by rw [itWeight,eq]
        _ = 2+fs.length := congrArg (2+·) (option_map_len _ _ _ read).symm
    let c : Certified n (itWeight es seed) :=
      ⟨Sized.record (certEntries fs), (joinedOrigins fs i count).val, (joinedOrigins fs i count).property⟩
    have joined (count : itWeight es seed i = 2+fs.length) :
        (joinedOrigins fs i count).val = some (i::ls) := by
      unfold joinedOrigins
      split
      · rename_i no
        rw [origins] at no
        contradiction
      · rename_i zs yes
        have same := Option.some.inj (yes.symm.trans origins)
        subst zs
        split
        · rfl
        · contradiction
    have origin : c.origins = some (i::ls) := joined count
    refine ⟨c,i::ls,?_,origin,?_⟩
    · change (e::tail).mapM (fun x => (m.find x.payload).map (fun t => (x.label,t))) = some fs at read
      unfold certNext
      split
      · rename_i no
        have impossible := eq.symm.trans no
        contradiction
      · rename_i x xs yes
        have same := eq.symm.trans yes
        cases same
        split
        · rename_i no
          rw [read] at no
          contradiction
        · rename_i out got
          have identical := Option.some.inj (got.symm.trans read)
          subst out
          dsimp only
          have filled : (joinedOrigins fs i count).val.isSome = true := by rw [joined count]; rfl
          split
          · rfl
          · rename_i no
            exact False.elim (no (Bool.or_eq_true_iff.mpr (.inr filled)))
    · intro j hj
      rcases List.mem_cons.mp hj with same | rest
      · subst j
        exact ⟨[],Walk.nil i⟩
      · obtain ⟨f,fm,path,trace⟩ := children j rest
        have recv := (fits f fm).2
        have step : (⟨i,f.label,f.payload⟩ : Edge n) ∈ es := by
          rw [←recv]
          cases f
          exact (fits _ fm).1
        exact ⟨f.label::path, Walk.step step trace⟩

end Yulang.Goal.ProjectionGraph.CertifiedExpansion

namespace Yulang.Goal.ProjectionGraph.SaturationProof

def WellFormed {n : Nat} (p : Partition n) : Prop :=
  p.size = n ∧ ∀ i, p.rep (p.rep i) = p.rep i

structure Step {n : Nat} (p q : Partition n) : Prop where
  well : WellFormed q
  retained : ∀ i, q.rep i = i → p.rep i = i
  exact : (∀ i, p.rep i = i → q.rep i = i) → q = p
  downward : ∀ i, (q.rep i).val ≤ (p.rep i).val

private theorem reflStep {n : Nat} {p : Partition n} (wf : WellFormed p) : Step p p :=
  ⟨wf,fun _ h => h,fun _ => rfl,fun _ => Nat.le_refl _⟩

private theorem Step.trans {n : Nat} {p q r : Partition n}
    (pq : Step p q) (qr : Step q r) : Step p r := by
  refine ⟨qr.well, fun i h => pq.retained i (qr.retained i h),?_,
    fun i => Nat.le_trans (qr.downward i) (pq.downward i)⟩
  intro all
  have e₁ : q = p := pq.exact (fun i hi => qr.retained i (all i hi))
  have e₂ : r = q := qr.exact (fun i hi => all i (pq.retained i hi))
  exact e₂.trans e₁

private def redirect {n : Nat} (p : Partition n) (discard keep : Fin n) : Partition n :=
  p.map fun i => if i = discard then keep else i

private theorem redirect_rep {n : Nat} (p : Partition n) (sz : p.size = n)
    (discard keep i : Fin n) :
    (redirect p discard keep).rep i = if p.rep i = discard then keep else p.rep i := by
  have hi : i.val < p.size := by simp [sz]
  simp [redirect,Partition.rep,Array.getD,hi]

private theorem redirect_step {n : Nat} {p : Partition n} (wf : WellFormed p)
    {discard keep : Fin n} (dd : p.rep discard = discard) (kk : p.rep keep = keep)
    (lower : keep.val < discard.val) : Step p (redirect p discard keep) := by
  have apart : keep ≠ discard := fun e => (Nat.ne_of_lt lower) (congrArg Fin.val e)
  have atKeep : (redirect p discard keep).rep keep = keep := by
    rw [redirect_rep p wf.1,kk]
    simp [apart]
  constructor
  · refine ⟨by simp [redirect,wf.1],?_⟩
    intro i
    by_cases which : p.rep i = discard
    · have eq : (redirect p discard keep).rep i = keep := by simp [redirect_rep p wf.1,which]
      rw [eq,atKeep]
    · have eq : (redirect p discard keep).rep i = p.rep i := by simp [redirect_rep p wf.1,which]
      rw [eq,redirect_rep p wf.1,wf.2 i]
      simp [which]
  · intro i fixed
    rw [redirect_rep p wf.1] at fixed
    by_cases which : p.rep i = discard
    · have eq : keep=i := by simpa [which] using fixed
      subst i
      exact kk
    · simpa [which] using fixed
  · intro everything
    have clash := everything discard dd
    rw [redirect_rep p wf.1,dd] at clash
    simp at clash
    exact False.elim (apart clash)
  · intro i
    rw [redirect_rep p wf.1]
    split
    · rename_i same
      simpa only [same] using Nat.le_of_lt lower
    · exact Nat.le_refl _

private theorem merge_step {n : Nat} {p : Partition n} (wf : WellFormed p)
    (i j : Fin n) : Step p (merge p i j) := by
  unfold merge
  dsimp only
  split
  · exact reflStep wf
  · rename_i ne
    split
    · rename_i before
      exact redirect_step wf (wf.2 j) (wf.2 i) before
    · rename_i notBefore
      have distinct : (p.rep i).val ≠ (p.rep j).val := fun eq => ne (Fin.ext eq)
      have after : (p.rep j).val < (p.rep i).val := by omega
      exact redirect_step wf (wf.2 i) (wf.2 j) after

private theorem merge_equates {n : Nat} {p : Partition n} (wf : WellFormed p) (i j : Fin n) :
    (merge p i j).rep i = (merge p i j).rep j := by
  unfold merge
  dsimp only
  split
  · assumption
  · rename_i ne
    split
    · change (redirect p (p.rep j) (p.rep i)).rep i = (redirect p (p.rep j) (p.rep i)).rep j
      rw [redirect_rep p wf.1,redirect_rep p wf.1]
      simp [ne]
    · change (redirect p (p.rep i) (p.rep j)).rep i = (redirect p (p.rep i) (p.rep j)).rep j
      rw [redirect_rep p wf.1,redirect_rep p wf.1]
      simp [show p.rep j ≠ p.rep i from fun e => ne e.symm]

private theorem agree_step {n : Nat} {p : Partition n} (wf : WellFormed p)
    (a b : Edge n) : Step p (agree p a b) := by
  unfold agree
  split
  · exact merge_step wf _ _
  · exact reflStep wf

private theorem fold_step {n : Nat} {A : Type} (f : Partition n → A → Partition n)
    (every : ∀ p, WellFormed p → ∀ a, Step p (f p a))
    (ls : List A) (p : Partition n) (wf : WellFormed p) :
    Step p (ls.foldl f p) := by
  induction ls generalizing p with
  | nil => exact reflStep wf
  | cons a tail ih =>
    have step := every p wf a
    exact step.trans (ih _ step.well)

private theorem fold_fixed {n : Nat} {A : Type} (f : Partition n → A → Partition n)
    (every : ∀ p, WellFormed p → ∀ a, Step p (f p a))
    (ls : List A) (p : Partition n) (wf : WellFormed p) (fixed : ls.foldl f p = p) :
    ∀ a ∈ ls, f p a = p := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have initial := every p wf x
    have rest := fold_step f every xs (f p x) initial.well
    change xs.foldl f (f p x) = p at fixed
    have same : f p x = p := initial.exact (fun i hi => rest.retained i (by rw [fixed]; exact hi))
    intro a mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact same
    · rw [same] at fixed
      exact ih fixed a tail

private theorem round_step {n : Nat} (es : List (Edge n)) (p : Partition n)
    (wf : WellFormed p) : Step p (round es p) := by
  unfold round
  exact fold_step _ (fun q h a => fold_step _ (fun r k b => agree_step k a b) es q h) es p wf

private def FixedCount {n : Nat} (p : Partition n) : Nat :=
  (List.finRange n).countP fun i => decide (p.rep i = i)

private theorem strictly_more {α : Type} (xs : List α) (p q : α → Bool)
    (mono : ∀ x ∈ xs, p x = true → q x = true)
    (i : α) (mem : i ∈ xs) (before : p i = false) (after : q i = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at mem
  | cons b bs ih =>
    have sub : ∀ x ∈ bs, p x = true → q x = true := fun x hx => mono x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp mem with rfl | tail
    · have keep := List.countP_mono_left sub
      simp only [List.countP_cons,before,after,Bool.false_eq_true,ite_false,ite_true]
      omega
    · have strict := ih sub tail
      have h := mono b List.mem_cons_self
      cases bp : p b <;> cases bq : q b <;> simp_all <;> omega

private theorem step_decreases {n : Nat} {p q : Partition n} (move : Step p q) (neq : q ≠ p) :
    FixedCount q < FixedCount p := by
  classical
  have someLost : ∃ i, p.rep i = i ∧ q.rep i ≠ i := by
    by_cases present : ∃ i, p.rep i = i ∧ q.rep i ≠ i
    · exact present
    · exact False.elim (neq (move.exact (fun i pi => Classical.byContradiction fun qi => present ⟨i,pi,qi⟩)))
  obtain ⟨i,hi,lo⟩ := someLost
  exact strictly_more _ _ _ (fun j _ h => by
    simpa using move.retained j (of_decide_eq_true h)) i (by simp) (by simp [lo]) (by simp [hi])

/-- One representative is lost whenever a round changes this partition.
A full input-sized budget therefore always reaches an actual fixed point. -/
theorem saturation_stable {n : Nat} (es : List (Edge n)) (fuel : Nat) (p : Partition n)
    (wf : WellFormed p) (enough : FixedCount p ≤ fuel) :
    WellFormed (saturate es fuel p) ∧ round es (saturate es fuel p) = saturate es fuel p := by
  induction fuel generalizing p with
  | zero =>
    have stay : round es p = p := by
      by_cases settled : round es p = p
      · exact settled
      · have lost := step_decreases (round_step es p wf) settled
        omega
    exact ⟨wf,stay⟩
  | succ k ih =>
    by_cases stay : round es p = p
    · simpa [saturate,stay] using And.intro wf stay
    · have move := round_step es p wf
      have diff := step_decreases move stay
      have more : FixedCount (round es p) ≤ k := by omega
      have done := ih _ move.well more
      simpa [saturate,stay] using done

theorem saturation_downward {n : Nat} (es : List (Edge n)) (fuel : Nat) (p : Partition n)
    (wf : WellFormed p) : ∀ i, ((saturate es fuel p).rep i).val ≤ (p.rep i).val := by
  induction fuel generalizing p with
  | zero => exact fun _ => Nat.le_refl _
  | succ k ih =>
    intro i
    by_cases same : round es p = p
    · simp [saturate,same]
    · have move := round_step es p wf
      simpa [saturate,same] using Nat.le_trans (ih _ move.well i) (move.downward i)

theorem relabeled_consistent {n : Nat} (es : List (Edge n)) :
    consistent ((es.map (relabel (saturate es n (identity n)))).eraseDups) = true := by
  let p : Partition n := saturate es n (identity n)
  have identity_good : WellFormed (identity n) := by simp [WellFormed,identity,Partition.rep,Array.getD]
  have budget : FixedCount (identity n) ≤ n := by
    simpa [FixedCount] using
      List.countP_le_length (l := List.finRange n) (p := fun i => decide ((identity n).rep i = i))
  obtain ⟨wf,fixed⟩ := saturation_stable es n (identity n) identity_good budget
  change WellFormed p at wf
  change round es p = p at fixed
  have localFixed : ∀ a ∈ es, ∀ b ∈ es, agree p a b = p := by
    intro a am b bm
    have outer := fold_fixed (fun q x => es.foldl (fun r y => agree r x y) q)
      (fun q h x => fold_step _ (fun r k y => agree_step k x y) es q h) es p wf fixed a am
    exact fold_fixed _ (fun r k y => agree_step k a y) es p wf outer b bm
  change consistent ((es.map (relabel p)).eraseDups) = true
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hx)
  obtain ⟨b,bm,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hy)
  have fixedPair := localFixed a am b bm
  unfold agree at fixedPair
  split at fixedPair
  · have eq := merge_equates wf a.payload b.payload
    rw [fixedPair] at eq
    simp [relabel,eq]
  · rename_i compare
    have stop : ¬(((relabel p a).receiver == (relabel p b).receiver) &&
                    ((relabel p a).label == (relabel p b).label)) = true := by
      simpa [relabel,Bool.and_comm] using compare
    cases test : (((relabel p a).receiver == (relabel p b).receiver) &&
                  ((relabel p a).label == (relabel p b).label))
    · rfl
    · exact False.elim (stop test)

end Yulang.Goal.ProjectionGraph.SaturationProof

namespace Yulang.Goal.ProjectionGraph.CertifiedExpansion
open RankedProjection

private theorem certNext_has_paths {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words) (checks : consistent es = true)
    (m : CertMemo n (itWeight es seed)) (good : MemoPaths es m) (i : Fin n)
    {c : Certified n (itWeight es seed)} (inserted : certNext es seed m i = some c) :
    ∃ ls, c.origins = some ls ∧ OriginPaths es i ls := by
  have ready : ∀ e ∈ plan es i, ∃ x, m.find e.payload = some x := by
    unfold certNext at inserted
    split at inserted
    · rename_i eq
      simp [eq]
    · rename_i hd tl eq
      split at inserted
      · contradiction
      · rename_i fs reads
        rw [eq]
        exact receives_children m (hd::tl) fs reads
  obtain ⟨c',ls,out,origins,paths⟩ := certNext_path_ready seed words written checks m good i ready
  have same := Option.some.inj (inserted.symm.trans out)
  subst c'
  exact ⟨ls,origins,paths⟩

private theorem certFill_find {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (i : Fin n) :
    (certFill es seed m).find i = (m.find i).orElse (fun _ => certNext es seed m i) := by
  simp [certFill,CertMemo.find,Array.getD]

private theorem certFill_paths {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words) (checks : consistent es = true)
    (m : CertMemo n (itWeight es seed)) (good : MemoPaths es m) :
    MemoPaths es (certFill es seed m) := by
  intro i c found
  rw [certFill_find] at found
  cases old : m.find i with
  | none => exact certNext_has_paths seed words written checks m good i (by simpa [old] using found)
  | some oldVal =>
    have eq : oldVal = c := by simpa [old] using found
    subst c
    exact good i oldVal old

private def Full {n : Nat} {w : Fin n → Nat} (m : CertMemo n w) : Prop :=
  ∀ i, ∃ x, m.find i = some x

private theorem ofFn_find {n : Nat} {w : Fin n → Nat}
    (m : CertMemo n w) (sz : m.size = n) :
    Array.ofFn (fun i => m.find i) = m := by
  apply Array.ext (by simp [sz])
  intro i lo hi
  let k : Fin n := ⟨i,by omega⟩
  rw [Array.getElem_ofFn]
  show m.find k = m[i]
  simp [CertMemo.find,Array.getD,hi,k]

private theorem rank_as_count {n : Nat} {w : Fin n → Nat}
    (m : CertMemo n w) (sz : m.size = n) :
    certRank m = (List.finRange n).countP (fun i => (m.find i).isSome) := by
  calc
    certRank m = m.countP Option.isSome := by rw [Array.countP_eq_size_filter]; rfl
    _ = (List.ofFn (fun i => m.find i)).countP Option.isSome := by
      rw [← Array.countP_toList,←Array.toList_ofFn,ofFn_find m sz]
    _ = _ := by
      have arranged : (List.finRange n).map (fun i => m.find i) = List.ofFn (fun i => m.find i) := by
        simp [List.finRange,Function.comp_def]
      rw [← arranged,List.countP_map]
      rfl

private theorem rank_le {n : Nat} {w : Fin n → Nat}
    (m : CertMemo n w) (sz : m.size = n) : certRank m ≤ n := by
  rw [rank_as_count m sz]
  simpa using List.countP_le_length (p := fun i => (m.find i).isSome) (l := List.finRange n)

private theorem certFill_size {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) : (certFill es seed m).size = n := by simp [certFill]

private theorem rank_increases {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (sz : m.size = n) (i : Fin n)
    (missing : m.find i = none) (new : (certFill es seed m).find i ≠ none) :
    certRank m < certRank (certFill es seed m) := by
  rw [rank_as_count m sz,rank_as_count _ (certFill_size es seed m)]
  have mono : ∀ j ∈ List.finRange n, (m.find j).isSome = true →
      ((certFill es seed m).find j).isSome = true := by
    intro j _ present
    rw [certFill_find]
    cases atJ : m.find j with
    | none => simp [atJ] at present
    | some a => rfl
  have after : ((certFill es seed m).find i).isSome = true := by
    cases atI : (certFill es seed m).find i with
    | none => exact False.elim (new atI)
    | some a => rfl
  exact SaturationProof.strictly_more _ _ _ mono i (by simp) (by simp [missing]) after

private theorem certFill_eq_full {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : CertMemo n (itWeight es seed)) (sz : m.size = n) (full : Full m) :
    certFill es seed m = m := by
  unfold certFill
  have equal : (fun i => (m.find i).orElse (fun _ => certNext es seed m i)) = fun i => m.find i := by
    funext i
    obtain ⟨a,h⟩ := full i
    simp [h]
  rw [equal, ofFn_find m sz]

private theorem exists_max_mem {α : Type} (xs : List α) (f : α → Nat) (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f y ≤ f x := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a rest ih =>
    by_cases z : rest = []
    · subst rest
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨x,xm,largest⟩ := ih z
      by_cases up : f a ≤ f x
      · refine ⟨x,List.mem_cons_of_mem _ xm,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with rfl | tail
        · exact up
        · exact largest _ tail
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro y ym
        rcases List.mem_cons.mp ym with rfl | tail
        · exact Nat.le_refl _
        · have q := largest _ tail
          omega

private theorem ready_missing {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words)
    (m : CertMemo n (itWeight es seed)) (notFull : ¬ Full m) :
    ∃ i, m.find i = none ∧ ∀ e ∈ plan es i, ∃ x, m.find e.payload = some x := by
  classical
  let missing := (List.finRange n).filter (fun i => !(m.find i).isSome)
  have nonempty : missing ≠ [] := by
    intro notMissing
    apply notFull
    intro i
    cases hi : m.find i with
    | some x => exact ⟨x,rfl⟩
    | none =>
      have yes : i ∈ missing := by simp [missing,hi]
      simp [notMissing] at yes
  obtain ⟨i,im,maximal⟩ := exists_max_mem missing (fun j => (words j).2.length) nonempty
  have hi : m.find i = none := by
    cases same : m.find i
    · rfl
    · simp [missing,same] at im
  refine ⟨i,hi,?_⟩
  intro e he
  cases child : m.find e.payload with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have found : e.payload ∈ missing := by simp [missing,child]
    obtain ⟨used,rec⟩ := plan_member he
    have more := maximal e.payload found
    have growth := congrArg (fun w : Word => w.2.length) (written e used)
    rw [rec] at growth
    simp only [extend,List.length_append,List.length_singleton] at growth
    omega

/-- One pass creates an additional certified entry whenever some slot is
missing. Thus the actual early-stopping builder cannot stop early on a
written, deterministic graph, and its input-dependent size fuel suffices. -/
theorem certTables_path_complete {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words) (checks : consistent es = true)
    (m : CertMemo n (itWeight es seed)) (sz : m.size = n) (paths : MemoPaths es m)
    (fuel : Nat) (enough : n - certRank m < fuel) :
    Full (certTables es seed fuel m) ∧ MemoPaths es (certTables es seed fuel m) := by
  classical
  induction fuel generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases full : Full m
    · simp [certTables,certFill_eq_full _ _ _ sz full,full,paths]
    · obtain ⟨i,missing,ready⟩ := ready_missing seed words written m full
      obtain ⟨c,ls,get,origin,walks⟩ := certNext_path_ready seed words written checks m paths i ready
      have new : (certFill es seed m).find i = some c := by simp [certFill_find,missing,get]
      have growth := rank_increases seed m sz i missing (by simp [new])
      have newSize := certFill_size es seed m
      have bound := rank_le (certFill es seed m) newSize
      have can : n - certRank (certFill es seed m) < k := by omega
      have more := certFill_paths seed words written checks m paths
      have diff : ¬ certRank (certFill es seed m) = certRank m := by omega
      simp only [certTables,beq_iff_eq,ite_eq_right diff]
      exact ih _ newSize more can

theorem cert_tables_of_written {n : Nat} {es : List (Edge n)} (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written es words) (checks : consistent es = true) :
    ∀ i, ∃ c ls, (certTables es seed (n+1) (Array.replicate n none)).find i = some c ∧
                  c.origins = some ls ∧ OriginPaths es i ls := by
  let initial : CertMemo n (itWeight es seed) := Array.replicate n none
  have initPaths : MemoPaths es initial := by
    intro i c impossible
    simp [initial,CertMemo.find,Array.getD_eq_getD_getElem?,i.isLt] at impossible
  obtain ⟨full,path⟩ := certTables_path_complete seed words written checks initial (by simp [initial])
    initPaths (n+1) (by omega)
  intro i
  obtain ⟨c,found⟩ := full i
  obtain ⟨ls,picked,trace⟩ := path i c found
  exact ⟨c,ls,found,picked,trace⟩

end Yulang.Goal.ProjectionGraph.CertifiedExpansion

namespace Yulang.Goal.ProjectionGraph.CertifiedExpansion
open RankedProjection

/-- For a source projection forest with a shared nested edge, no size or
origin-list failure can prevent the actual fallback from producing a plan.
Slots outside the relabeled graph remain unused. This is not a statement
that the completed proposal solves the other authored constraints. -/
theorem certPlan_of_written {n : Nat} (bs : List (Bound (Fin n))) (seed : Fin n → MonoTy)
    (words : Fin n → Word) (written : Written (bs.filterMap decode) words)
    (nested : hasSharedNestedEdge (bs.filterMap decode) = true) :
    ∃ result, certPlan bs seed = some result := by
  let edges := bs.filterMap decode
  let parts := saturate edges n (identity n)
  let graph := (edges.map (relabel parts)).eraseDups
  have glyphs : Written graph words := relabeled_keeps_words edges words written
  have consistentRows : consistent graph = true := SaturationProof.relabeled_consistent edges
  let memo := certTables graph (restrictSeeds graph seed) (n+1) (Array.replicate n none)
  have ready : ∀ i, (memo.find i).isSome = true := by
    intro i
    obtain ⟨c,_,member,_,_⟩ :=
      cert_tables_of_written (restrictSeeds graph seed) words glyphs consistentRows i
    change memo.find i = some c at member
    simp [member]
  have done : graph.all (fun e => (memo.find e.receiver).isSome && (memo.find e.payload).isSome) = true :=
    List.all_eq_true.mpr (fun e _ => by simp [ready])
  let result := fun i =>
    let k := parts.rep i
    if active graph k then (memo.find k).map (fun v => v.entry.ty) else none
  refine ⟨result,?_⟩
  have q : hasSharedNestedEdge edges = true := nested
  change (if !hasSharedNestedEdge edges then none else
    if !consistent graph then none else
      if graph.all (fun e => (memo.find e.receiver).isSome && (memo.find e.payload).isSome)
      then some result else none) = some result
  simp [q,consistentRows,done]

/-- Direct interface for an issuer with fresh result allocations and an
allocation-event rank, without exposing the path witnesses to the caller. -/
theorem certPlan_of_ranked_edges {n : Nat} (bs : List (Bound (Fin n))) (seed : Fin n → MonoTy)
    (parents : ∀ e ∈ bs.filterMap decode, ∀ f ∈ bs.filterMap decode,
      e.payload = f.payload → e = f)
    (r : Fin n → Nat)
    (rank : ∀ e ∈ bs.filterMap decode, r e.receiver < r e.payload)
    (nested : hasSharedNestedEdge (bs.filterMap decode) = true) :
    ∃ result, certPlan bs seed = some result := by
  obtain ⟨words,written⟩ := words_of_single_parent (bs.filterMap decode) parents r rank
  exact certPlan_of_written bs seed words written nested

end Yulang.Goal.ProjectionGraph.CertifiedExpansion

namespace Yulang.Goal.ProjectionGraph.RankedProjection

private theorem extend_inj {a b : Word} {x y : Nat} (eq : extend a x = extend b y) :
    a = b ∧ x = y := by
  have roots : a.1 = b.1 := by simpa only [extend] using congrArg (fun x : Word => x.1) eq
  have seq := congrArg (fun z : Word => z.2.reverse) eq
  simp only [extend,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append] at seq
  obtain ⟨labels,rest⟩ := List.cons.inj seq
  have path : a.2 = b.2 := by
    have same := congrArg List.reverse rest
    simpa using same
  exact ⟨Prod.ext roots path,labels⟩

private theorem word_closes {n : Nat} {es : List (Edge n)} {w : Fin n → Word}
    (rooted : Anchored es w) (p : Partition n)
    (closed : ∀ a ∈ es, ∀ b ∈ es, p.rep a.receiver = p.rep b.receiver →
      a.label = b.label → p.rep a.payload = p.rep b.payload)
    (i j : Fin n) (same : w i = w j) : p.rep i = p.rep j := by
  have aux (k : Nat) : ∀ i j : Fin n, (w i).2.length = k → w i = w j → p.rep i = p.rep j := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i j size eq
      rcases rooted i with baseI | ⟨a,am,ai,wa⟩
      · rcases rooted j with baseJ | ⟨b,bm,bj,wb⟩
        · exact congrArg p.rep (Fin.ext (by simpa [baseI,baseJ] using congrArg Prod.fst eq))
        · rw [baseI,wb] at eq
          have units := congrArg (fun x : Word => x.2.length) eq
          simp [extend] at units
      · rcases rooted j with baseJ | ⟨b,bm,bj,wb⟩
        · rw [wa,baseJ] at eq
          have units := congrArg (fun x : Word => x.2.length) eq
          simp [extend] at units
        · obtain ⟨prev,label⟩ := extend_inj (wa.symm.trans (eq.trans wb))
          have measure := congrArg (fun x : Word => x.2.length) wa
          simp only [extend,List.length_append,List.length_singleton] at measure
          have smaller : (w a.receiver).2.length < k := by omega
          have conn := closed a am b bm (ih _ smaller _ _ rfl prev) label
          simpa only [ai,bj] using conn
  exact aux _ _ _ rfl same

/-- On the ranked forest, saturation neither identifies two different
root/label words nor leaves an identical pair of words in different classes. -/
theorem saturated_word_exact {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (written : Written es w) (rooted : Anchored es w) (i j : Fin n) :
    (saturate es n (identity n)).rep i = (saturate es n (identity n)).rep j ↔ w i = w j := by
  let p : Partition n := saturate es n (identity n)
  have keeps : Preserves p w := preserves_saturation es w written _ (by
    constructor
    · simp [identity]
    · intro k
      simp [identity,Partition.rep,Array.getD]) n
  have good := SaturationProof.relabeled_consistent es
  change p.rep i = p.rep j ↔ w i = w j
  constructor
  · intro eq
    calc
      w i = w (p.rep i) := (keeps.2 i).symm
      _ = w (p.rep j) := congrArg w eq
      _ = w j := keeps.2 j
  · intro eq
    apply word_closes rooted p ?_ i j eq
    intro a am b bm recv label
    exact consistent_eq good
      (List.mem_eraseDups.mpr (List.mem_map_of_mem am))
      (List.mem_eraseDups.mpr (List.mem_map_of_mem bm)) recv label

/-- The quotient of a ranked projection forest is again a ranked forest.
The original order is kept when relabeling the written rows. -/
theorem quotient_single_parent {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (written : Written es w) (rooted : Anchored es w) :
    let parts := saturate es n (identity n)
    let graph := (es.map (relabel parts)).eraseDups
    (∀ e ∈ graph, ∀ f ∈ graph, e.payload = f.payload → e = f) ∧
      ∀ e ∈ graph, (w e.receiver).2.length < (w e.payload).2.length := by
  dsimp only
  let p : Partition n := saturate es n (identity n)
  let graph := (es.map (relabel p)).eraseDups
  change (∀ e ∈ graph, ∀ f ∈ graph, e.payload = f.payload → e = f) ∧
    ∀ e ∈ graph, (w e.receiver).2.length < (w e.payload).2.length
  have after : Written graph w := relabeled_keeps_words es w written
  constructor
  · intro e em f fm same
    obtain ⟨a,ah,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp em)
    obtain ⟨b,bh,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp fm)
    have targets : w a.payload = w b.payload :=
      (saturated_word_exact es w written rooted _ _).mp same
    obtain ⟨parents,labels⟩ := extend_inj ((written a ah).symm.trans (targets.trans (written b bh)))
    have receivers := (saturated_word_exact es w written rooted _ _).mpr parents
    change p.rep a.receiver = p.rep b.receiver at receivers
    unfold relabel at same ⊢
    simp_all
  · intro e em
    have lengths := congrArg (fun word : Word => word.2.length) (after e em)
    simp only [extend,List.length_append,List.length_singleton] at lengths
    omega

/-- Ordered merging chooses the least original slot in exactly its
root/label-word class. This supplies the representative part of the
specification for a possible parent-first interning implementation. -/
theorem saturated_word_minimum {n : Nat} (es : List (Edge n)) (w : Fin n → Word)
    (written : Written es w) (rooted : Anchored es w) (i : Fin n) :
    let p := saturate es n (identity n)
    w (p.rep i) = w i ∧ ∀ j, w j = w i → (p.rep i).val ≤ j.val := by
  dsimp only
  have initial : SaturationProof.WellFormed (identity n) := by
    simp [SaturationProof.WellFormed,identity,Partition.rep,Array.getD]
  have keeps : Preserves (saturate es n (identity n)) w :=
    preserves_saturation es w written _ ⟨initial.1,by intro k; simp [identity,Partition.rep,Array.getD]⟩ n
  refine ⟨keeps.2 i,?_⟩
  intro j same
  have reps := (saturated_word_exact es w written rooted i j).mpr same.symm
  rw [reps]
  simpa [identity,Partition.rep,Array.getD] using
    SaturationProof.saturation_downward es n (identity n) initial j

end Yulang.Goal.ProjectionGraph.RankedProjection

namespace Yulang.Goal.ProjectionGraph

private def rawRank {n : Nat} (m : Memo n) : Nat :=
  (m.filter Option.isSome).size

private theorem raw_ext {n : Nat} (m m' : Memo n) (sm : m.size = n) (sm' : m'.size = n)
    (same : ∀ i, lookup m i = lookup m' i) : m = m' := by
  apply Array.ext (sm.trans sm'.symm)
  intro i p q
  let k : Fin n := ⟨i,by simpa [sm] using p⟩
  have h := same k
  rw [lookup_in_array m sm k,lookup_in_array m' sm' k] at h
  exact h

private theorem raw_rank_as_count {n : Nat} (m : Memo n) (sz : m.size = n) :
    rawRank m = (List.finRange n).countP (fun i => (lookup m i).isSome) := by
  have unfold : (Array.ofFn (fun i : Fin n => lookup m i) : Memo n) = m :=
    raw_ext _ _ (by simp) sz (fun i => lookup_ofFn _ _)
  calc
    rawRank m = m.countP Option.isSome := by rw [Array.countP_eq_size_filter]; rfl
    _ = (List.ofFn (fun i : Fin n => lookup m i)).countP Option.isSome := by
      rw [← Array.countP_toList,← Array.toList_ofFn,unfold]
    _ = _ := by
      have ordered : (List.finRange n).map (fun i : Fin n => lookup m i) =
          List.ofFn (fun i : Fin n => lookup m i) := by simp [List.finRange,Function.comp_def]
      rw [← ordered,List.countP_map]
      rfl

private theorem raw_rank_le {n : Nat} (m : Memo n) (sz : m.size = n) : rawRank m ≤ n := by
  rw [raw_rank_as_count m sz]
  simpa using List.countP_le_length (p := fun i => (lookup m i).isSome) (l := List.finRange n)

private def rawOffer {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (i : Fin n) : Option MonoTy :=
  match plan es i with
  | [] => some (seed i)
  | hd::tl => shape m (hd::tl)

private theorem raw_fill_lookup {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (i : Fin n) :
    lookup (fill es seed m) i = (lookup m i).orElse (fun _ => rawOffer es seed m i) := by
  rw [fill,lookup_ofFn]
  cases h : lookup m i <;> rfl

private theorem raw_fill_keeps {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (i : Fin n) (v : MonoTy) (entry : lookup m i = some v) :
    lookup (fill es seed m) i = some v := by simp [raw_fill_lookup,entry]

private theorem raw_fill_size {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) : (fill es seed m).size = n := by simp [fill]

private theorem raw_rank_strict_or_stable {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (sz : m.size = n) :
    fill es seed m = m ∨ rawRank m < rawRank (fill es seed m) := by
  by_cases present : ∃ i : Fin n, lookup m i = none ∧ (lookup (fill es seed m) i).isSome = true
  · right
    obtain ⟨i,missing,new⟩ := present
    rw [raw_rank_as_count m sz,raw_rank_as_count _ (raw_fill_size es seed m)]
    have keeps : ∀ j ∈ List.finRange n, (lookup m j).isSome = true →
        (lookup (fill es seed m) j).isSome = true := by
      intro j _ ready
      obtain ⟨a,got⟩ := Option.isSome_iff_exists.mp ready
      simp [raw_fill_keeps es seed m j a got]
    exact SaturationProof.strictly_more _ _ _ keeps i (by simp) (by simp [missing]) new
  · left
    apply raw_ext _ _ (raw_fill_size es seed m) sz
    intro i
    cases old : lookup m i with
    | some a => exact raw_fill_keeps es seed m i a old
    | none =>
      cases next : lookup (fill es seed m) i with
      | none => rfl
      | some v => exact False.elim (present ⟨i,old,by simp [next]⟩)

private theorem raw_tables_stable {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (fuel : Nat) (m : Memo n) (sz : m.size = n) (enough : n+1 ≤ rawRank m + fuel) :
    fill es seed (tables es seed fuel m) = tables es seed fuel m := by
  induction fuel generalizing m with
  | zero =>
    have rank := raw_rank_le m sz
    omega
  | succ k ih =>
    rcases raw_rank_strict_or_stable es seed m sz with stable | grows
    · simp [tables,stable]
    · have diff : ((fill es seed m).filter Option.isSome).size ≠ (m.filter Option.isSome).size :=
        Nat.ne_of_gt (show rawRank m < rawRank (fill es seed m) from grows)
      simp only [tables,beq_iff_eq,diff,ite_false]
      exact ih _ (raw_fill_size es seed m) (by omega)

private def WrittenRaw {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) (m : Memo n) : Prop :=
  ∀ i t, lookup m i = some t → rawOffer es seed m i = some t

private theorem raw_offer_preserves {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (i : Fin n) (t : MonoTy) (offered : rawOffer es seed m i = some t) :
    rawOffer es seed (fill es seed m) i = some t := by
  cases rs : plan es i with
  | nil => simpa only [rawOffer,rs] using offered
  | cons x xs =>
    have old : shape m (x::xs) = some t := by simpa only [rawOffer,rs] using offered
    have children := (shape_ready_iff m (x::xs)).mp (by simp [old])
    simp only [rawOffer,rs]
    rw [shape_agrees (fill es seed m) m (x::xs) ?_]
    · exact old
    · intro e mem
      obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (children e mem)
      exact (raw_fill_keeps es seed m e.payload v h).trans h.symm

private theorem raw_fill_written {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (written : WrittenRaw es seed m) : WrittenRaw es seed (fill es seed m) := by
  intro i t found
  apply raw_offer_preserves
  rw [raw_fill_lookup] at found
  cases old : lookup m i with
  | none => simpa [old] using found
  | some previous =>
    have same : previous = t := by simpa [old] using found
    subst t
    exact written i previous old

private theorem raw_tables_written {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (fuel : Nat) (m : Memo n) (written : WrittenRaw es seed m) :
    WrittenRaw es seed (tables es seed fuel m) := by
  induction fuel generalizing m with
  | zero => exact written
  | succ k ih =>
    simp only [tables]
    split
    · exact written
    · exact ih _ (raw_fill_written es seed m written)

private theorem raw_stable_offer_kept {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (m : Memo n) (stable : fill es seed m = m) (written : WrittenRaw es seed m)
    (i : Fin n) (t : MonoTy) (proposal : rawOffer es seed m i = some t) :
    lookup m i = some t := by
  cases old : lookup m i with
  | none =>
    have once : lookup (fill es seed m) i = some t := by simp [raw_fill_lookup,old,proposal]
    rw [stable] at once
    exact old.symm.trans once
  | some already =>
    exact (written i already old).symm.trans proposal

#print axioms raw_tables_stable
#print axioms raw_tables_written
end Yulang.Goal.ProjectionGraph

namespace Yulang.Goal.ProjectionGraph.CertifiedExpansion

private def dominates {n : Nat} {w : Fin n → Nat} (raw : ProjectionGraph.Memo n)
    (cert : CertMemo n w) : Prop :=
  ∀ i x, cert.find i = some x → ProjectionGraph.lookup raw i = some x.entry.ty

private theorem lift_children {n : Nat} {w : Fin n → Nat} (raw : ProjectionGraph.Memo n)
    (cert : CertMemo n w) (relation : dominates raw cert) (rows : List (Edge n))
    (values : List (Nat × Certified n w))
    (read : (rows.mapM (fun e => (cert.find e.payload).map (fun t => (e.label,t)))) = some values) :
    (rows.mapM (fun e => (ProjectionGraph.lookup raw e.payload).map (fun t => (e.label,t)))) =
      some (values.map (fun v => (v.1,v.2.entry.ty))) := by
  induction rows generalizing values with
  | nil =>
    simp at read
    subst values
    rfl
  | cons e es ih =>
    cases head : cert.find e.payload with
    | none => simp [List.mapM_cons,head] at read
    | some x =>
      cases tail : es.mapM (fun e => (cert.find e.payload).map (fun t => (e.label,t))) with
      | none => simp [List.mapM_cons,head,tail] at read
      | some rest =>
        have equiv : (e.label,x)::rest = values := by simpa [List.mapM_cons,head,tail] using read
        subst values
        simp [List.mapM_cons,relation e.payload x head,ih rest tail]

private theorem next_offer {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (raw : ProjectionGraph.Memo n) (cert : CertMemo n (itWeight es seed))
    (relation : dominates raw cert) (i : Fin n) (result : Certified n (itWeight es seed))
    (found : certNext es seed cert i = some result) :
    ProjectionGraph.rawOffer es seed raw i = some result.entry.ty := by
  unfold certNext at found
  split at found
  · rename_i nil
    have same := Option.some.inj found
    subst result
    simp [ProjectionGraph.rawOffer,nil,baseCert,Sized.of]
  · rename_i hd tl plans
    split at found
    · contradiction
    · rename_i vs collected
      dsimp only at found
      split at found
      · have same := Option.some.inj found
        subst result
        have children := lift_children raw cert relation (hd::tl) vs collected
        simp only [ProjectionGraph.rawOffer,plans,ProjectionGraph.shape,children]
        change some (Ty.record ((vs.map (fun v => (v.1,v.2.entry.ty))).foldr
          (fun x tail => .cons x.1 x.2 tail) .nil)) = _
        simp [Sized.record,rowTree,certEntries,List.foldr_map]
      · contradiction

private theorem stable_dominates_fill {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (raw : ProjectionGraph.Memo n) (stable : ProjectionGraph.fill es seed raw = raw)
    (written : ProjectionGraph.WrittenRaw es seed raw)
    (cert : CertMemo n (itWeight es seed)) (relation : dominates raw cert) :
    dominates raw (certFill es seed cert) := by
  intro i result after
  rw [certFill_find] at after
  cases old : cert.find i with
  | some c =>
    have same : c=result := by simpa [old] using after
    subst result
    exact relation i c old
  | none =>
    have got : certNext es seed cert i = some result := by simpa [old] using after
    exact ProjectionGraph.raw_stable_offer_kept es seed raw stable written i result.entry.ty
      (next_offer es seed raw cert relation i result got)

private theorem stable_dominates_tables {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy)
    (raw : ProjectionGraph.Memo n) (stable : ProjectionGraph.fill es seed raw = raw)
    (written : ProjectionGraph.WrittenRaw es seed raw)
    (fuel : Nat) (cert : CertMemo n (itWeight es seed)) (relation : dominates raw cert) :
    dominates raw (certTables es seed fuel cert) := by
  induction fuel generalizing cert with
  | zero => exact relation
  | succ k ih =>
    simp only [certTables]
    split
    · exact relation
    · exact ih _ (stable_dominates_fill es seed raw stable written cert relation)

private theorem raw_table_covers_cert_table {n : Nat} (es : List (Edge n)) (seed : Fin n → MonoTy) :
    dominates (ProjectionGraph.tables es seed (n+1) (Array.replicate n none))
      (certTables es seed (n+1) (Array.replicate n none)) := by
  let raw : ProjectionGraph.Memo n := ProjectionGraph.tables es seed (n+1) (Array.replicate n none)
  have stable : ProjectionGraph.fill es seed raw = raw := by
    apply ProjectionGraph.raw_tables_stable
    · simp
    · omega
  have written : ProjectionGraph.WrittenRaw es seed raw := by
    apply ProjectionGraph.raw_tables_written
    intro i t bad
    simp [ProjectionGraph.lookup,Array.getD_eq_getD_getElem?,i.isLt] at bad
  apply stable_dominates_tables es seed raw stable written
  intro i t bad
  simp [CertMemo.find,Array.getD_eq_getD_getElem?,i.isLt] at bad

#print axioms raw_table_covers_cert_table
end Yulang.Goal.ProjectionGraph.CertifiedExpansion

namespace Yulang.Goal.ProjectionGraph.CertifiedExpansion

/-- After uncapped deterministic row assembly, the former certified
fallback cannot produce a distinct proposal. Both plans use the same
deduplicated dependency graph and seeds at its active endpoints. -/
theorem uncapped_plan_subsumes_cert {n : Nat} (bounds : List (Bound (Fin n)))
    (seed : Fin n → MonoTy) (candidate : Fin n → Option MonoTy)
    (got : certPlan bounds seed = some candidate) :
    proposeAllEdges bounds seed = some candidate := by
  let edges := bounds.filterMap decode
  let grouping := saturate edges n (identity n)
  let relabeled := edges.map (relabel grouping)
  let graph := relabeled.eraseDups
  let start := restrictSeeds graph seed
  let cm := certTables graph start (n+1) (Array.replicate n none)
  let rm : ProjectionGraph.Memo n := tables graph start (n+1) (Array.replicate n none)
  have relation : dominates rm cm := raw_table_covers_cert_table graph start
  have seeds : givesPlan grouping graph (restrictSeeds relabeled seed) =
      givesPlan grouping graph start := by
    apply givesPlan_seeds_exact
    intro i activeI
    have left := restrict_seed_agrees relabeled seed i activeI
    have same : seed i = start i := by
      have used := (support_active graph i).mpr activeI
      simp [start,restrictSeeds,used]
    exact left.symm.trans same
  change (if !hasSharedNestedEdge edges then none else
    if !consistent graph then none else
    if graph.all (fun e => (cm.find e.receiver).isSome && (cm.find e.payload).isSome)
      then some (fun i =>
        if active graph (grouping.rep i) then (cm.find (grouping.rep i)).map (fun v => v.entry.ty) else none)
      else none) = some candidate at got
  cases shared : hasSharedNestedEdge edges with
  | false => simp [shared] at got
  | true =>
    cases coherent : consistent graph with
    | false => simp [shared,coherent] at got
    | true =>
      have same : (if graph.all (fun e => (cm.find e.receiver).isSome && (cm.find e.payload).isSome)
        then some (fun i =>
          if active graph (grouping.rep i) then (cm.find (grouping.rep i)).map (fun v => v.entry.ty) else none)
        else none) = some candidate := by
        simpa only [shared,coherent,Bool.not_true,Bool.false_eq_true,ite_false] using got
      cases ok : graph.all (fun e => (cm.find e.receiver).isSome && (cm.find e.payload).isSome) with
      | false => simp [ok] at same
      | true =>
        have allRaw : graph.all (fun e => (lookup rm e.receiver).isSome && (lookup rm e.payload).isSome) = true := by
          apply List.all_eq_true.mpr
          intro e member
          obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok e member)
          obtain ⟨a,seenA⟩ := Option.isSome_iff_exists.mp l
          obtain ⟨b,seenB⟩ := Option.isSome_iff_exists.mp r
          simp [relation e.receiver a seenA,relation e.payload b seenB]
        have sameValue : ∀ i, active graph i = true →
            lookup rm i = (cm.find i).map (fun v => v.entry.ty) := by
          intro i live
          obtain ⟨e,member,coin⟩ := List.any_eq_true.mp live
          obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok e member)
          have atI : (cm.find i).isSome = true := by
            rcases Bool.or_eq_true_iff.mp coin with a | b
            · exact (beq_iff_eq.mp a) ▸ l
            · exact (beq_iff_eq.mp b) ▸ r
          obtain ⟨v,ready⟩ := Option.isSome_iff_exists.mp atI
          simp [ready,relation i v ready]
        have empty : (Array.ofFn (fun (_ : Fin n) => none) : ProjectionGraph.Memo n) =
            Array.replicate n none := by
          apply ProjectionGraph.raw_ext (n := n) _ _ (by simp) (by simp)
          intro i
          rw [lookup_ofFn]
          simp [lookup,Array.getD_eq_getD_getElem?,i.isLt]
        change (if hasSharedNestedEdge edges then
            if consistent graph then givesPlan grouping graph (restrictSeeds relabeled seed) else none
            else none) = some candidate
        rw [ite_eq_left shared,ite_eq_left coherent,seeds]
        unfold givesPlan
        rw [empty]
        change (if graph.all (fun e => (lookup rm e.receiver).isSome && (lookup rm e.payload).isSome)
          then some (fun i =>
            if active graph (grouping.rep i) then lookup rm (grouping.rep i) else none)
          else none) = some candidate
        rw [ite_eq_left allRaw]
        have returned : (fun i =>
            if active graph (grouping.rep i) then (cm.find (grouping.rep i)).map (fun v => v.entry.ty) else none)
            = candidate := Option.some.inj (by simpa only [ok,ite_true] using same)
        rw [← returned]
        congr 1
        funext i
        split
        · exact sameValue (grouping.rep i) (by assumption)
        · rfl

#print axioms uncapped_plan_subsumes_cert
end Yulang.Goal.ProjectionGraph.CertifiedExpansion
