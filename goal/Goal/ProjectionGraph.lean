import Goal.GroundCheck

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
