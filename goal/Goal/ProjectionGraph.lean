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

private inductive Atom where
  | any | never | int | bool | unit | nominal (family : Nat)
  deriving BEq, ReflBEq, LawfulBEq

private def Atom.ty {α : Type} (p : Polarity) : Atom → Ty α p
  | .any => .any
  | .never => .never
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal family => .nominal family

private def Atom.read {α : Type} {p : Polarity} : Ty α p → Option Atom
  | .any => some .any
  | .never => some .never
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal family => some (.nominal family)
  | _ => none

private theorem atom_subst {n : Nat} {p : Polarity} (a : Assignment n) (head : Atom) :
    (head.ty (α := Fin n) p).subst a = head.ty p := by cases head <;> rfl

private theorem atom_probes (head : Atom) (p q : Polarity) (c : CastTable)
    (k : Nat) (test : Probe) :
    test.holdsAt c k (head.ty p) ↔ test.holdsAt c k (head.ty q) := by
  cases head <;> cases k <;> cases test <;> rfl

/-- A required terminal head, reached by a possibly empty chain of written
first-visible record labels. Any contributes no terminal constraint. -/
private structure Ask where
  labels : List Nat
  head : Atom
  deriving BEq, ReflBEq, LawfulBEq

private def shape {α : Type} (p : Polarity) (last : Atom) : List Nat → Ty α p
  | [] => last.ty p
  | l::tail => .record (.cons l (shape p last tail) .nil)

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

private theorem after_iff {paths : List Ask} {l : Nat} {rest : List Nat} {head : Atom} :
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

private def chooseHead : List Ask → Option Atom
  | [] => none
  | ⟨[],.any⟩ :: tail => chooseHead tail
  | ⟨[],head⟩ :: _ => some head
  | _ :: tail => chooseHead tail

private theorem head_chosen (paths : List Ask) (head : Atom) (chosen : chooseHead paths = some head) :
    (⟨[],head⟩ : Ask) ∈ paths := by
  induction paths with
  | nil => contradiction
  | cons req tail ih =>
    rcases req with ⟨labels,other⟩
    cases labels with
    | nil =>
      cases other with
      | any => exact List.mem_cons_of_mem _ (ih chosen)
      | _ =>
        simp only [chooseHead, Option.some.injEq] at chosen
        subst head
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

private def forest {α : Type} (p : Polarity) :
    Nat → List Ask → Ty α p
  | 0,ps => (chooseHead ps |>.getD .any).ty p
  | n+1,ps =>
    match children ps with
    | [] => (chooseHead ps |>.getD .any).ty p
    | labels@(_::_) => .record (pathFields (fun l => forest p n (afterLabel ps l)) labels)

private def depthOf (ps : List Ask) : Nat :=
  ps.foldl (fun n path => max n path.labels.length) 0

private theorem forest_subst {n : Nat} {p : Polarity} (a : Assignment n)
    (fuel : Nat) (ps : List Ask) :
    (forest (α := Fin n) p fuel ps).subst a = forest p fuel ps := by
  induction fuel generalizing ps with
  | zero => exact atom_subst a _
  | succ fuel ih =>
    have fields (labels : List Nat) :
        (pathFields (fun l => forest p fuel (afterLabel ps l)) labels).subst a =
          pathFields (fun l => forest p fuel (afterLabel ps l)) labels := by
      induction labels with
      | nil => rfl
      | cons f tail rest => simp only [pathFields,RecordTy.subst,ih,rest]
    cases roots : children ps with
    | nil => simpa [forest,roots] using atom_subst (p := p) a (chooseHead ps |>.getD .any)
    | cons f gs =>
      simp only [forest,roots,Ty.subst]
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
  | zero => exact leaf_observation ps p casts depth q haveProbe
  | succ fuel ih =>
    cases roots : children ps with
    | nil => exact leaf_observation ps p casts depth q (by simpa [forest,roots] using haveProbe)
    | cons f rest =>
      rw [forest,roots] at haveProbe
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
  | zero => exact atom_probes _ _ _ _ _ _
  | succ fuel ih =>
    cases roots : children ps with
    | nil => simpa [forest,roots] using atom_probes (chooseHead ps |>.getD .any) p q casts depth test
    | cons f rest =>
      simp only [forest,roots]
      cases test <;> try (cases depth <;> rfl)
      case field label probe =>
        rw [CastExtension.holds_field,CastExtension.holds_field,pathFields_found,pathFields_found]
        by_cases present : label ∈ f::rest
        · simpa [present] using ih (afterLabel ps label) probe
        · simp [present]

private def treeShape {α : Type} (p : Polarity) (paths : List Ask) : Ty α p :=
  forest p (depthOf paths) paths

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

/-- A terminal can be a producer ceiling or a demand check. At these
neutral atomic heads, the two readings require the same probes. -/
private structure Terminal (n : Nat) where
  slot : Fin n
  head : Atom
  producerCeiling : Bool

private def Terminal.bound {n : Nat} (c : Terminal n) : Bound (Fin n) :=
  if c.producerCeiling then .subtype (.param c.slot) (c.head.ty .producer)
  else .accepts (.param c.slot) (c.head.ty .demand)

private theorem terminal_required {n : Nat} (a : Assignment n) (c : Terminal n)
    (given : Apply.Holds a c.bound) :
    Accepts CastTable.empty (a .producer c.slot) (c.head.ty .demand) := by
  by_cases ceiling : c.producerCeiling = true
  · simp only [Terminal.bound,ceiling,ite_true,Apply.Holds,Ty.subst,atom_subst] at given
    exact given CastTable.empty _ (fun k q h => (atom_probes _ .demand .producer _ k q).mp h)
  · simpa [Terminal.bound,ceiling,Apply.Holds,Ty.subst,atom_subst] using given

private theorem terminal_supplied {n : Nat} (a : Assignment n) (c : Terminal n)
    (given : Accepts CastTable.empty (a .producer c.slot) (c.head.ty .demand)) :
    Apply.Holds a c.bound := by
  by_cases ceiling : c.producerCeiling = true
  · simp only [Terminal.bound,ceiling,ite_true,Apply.Holds,Ty.subst,atom_subst]
    apply FunctionOrder.subtype_of_probes
    intro casts k q prior
    exact CastExtension.empty_accepts_extends _ _ given casts k q
      ((atom_probes _ .producer .demand casts k q).mp prior)
  · simpa [Terminal.bound,ceiling,Apply.Holds,Ty.subst,atom_subst] using given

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
  write c.slot (⟨[],c.head⟩ :: find memo c.slot) memo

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
    rcases List.mem_cons.mp seen with rfl | prior
    · exact terminal_required a c holds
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
  terminals.all (fun t => GroundCheck.accepts (producerAt memo t.slot) (t.head.ty .demand))

private theorem plan_necessary {n : Nat} (links : List (Link n)) (terminals : List (Terminal n))
    (a : Assignment n) (valid : ∀ e ∈ links, Apply.Holds a e.bound)
    (seeded : ∀ t ∈ terminals, Apply.Holds a t.bound) (i : Fin n) :
    Accepts CastTable.empty (a .producer i) (demandAt (plan links terminals) i) := by
  intro k q h
  rcases forest_observation _ _ _ _ _ _ h with rfl | ⟨path,seen,probe⟩
  · exact CastExtension.triv _ _ _
  · have roots : Necessary a (terminals.foldl seed []) :=
      seed_fold_preserves a [] (by intro _ _ none; contradiction) terminals seeded
    exact close_paths_necessary links a valid _ roots _ i path seen k q probe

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
    Apply.Holds (fun p i => treeShape p (find memo i)) t.bound :=
  terminal_supplied _ t ((GroundCheck.accepts_iff _ _).mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 t authored))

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
    match Atom.read d with
    | some head => .terminal ⟨i,head,false⟩
    | none => .other b
  | b@(.subtype (.param i) t) =>
    match Atom.read t with
    | some head => .terminal ⟨i,head,true⟩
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
    rename_i fields
    cases fields <;> try rfl
    rename_i label value tail
    cases value <;> try rfl
    cases tail <;> rfl
  | accepts l r => cases l <;> cases r <;> rfl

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
  (linksOf rows).any (fun e => e.label.isSome) &&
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
    cases t with
    | mk i h side =>
      cases side <;> simpa [Use.original,Terminal.bound,Apply.Holds,Ty.subst,atom_subst,
        fill,apart] using holds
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
  let rows := program s.bounds
  if eligible rows then
    let table := plan (linksOf rows) (terminalsOf rows)
    if checked (linksOf rows) (terminalsOf rows) table then
      some ⟨s.parameters, rows.filterMap (Use.reduced table), s.body⟩
    else none
  else none

theorem prepare_equisatisfiable (s out : Scheme) (prepared : prepare s = some out) :
    (∃ t, out.Instance t) ↔ ∃ t, s.Instance t := by
  let rows := program s.bounds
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
        have placed : Use.read b ∈ rows := List.mem_map.mpr ⟨b,written,rfl⟩
        have go := reconstruct rows table a permitted ready reduced _ placed
        rw [original_read] at go
        cases b <;> exact go
      · rintro ⟨_,a,good,valid,_⟩
        have initial : ∀ row ∈ rows, Apply.Holds a row.original := by
          intro row mem
          obtain ⟨b,seen,rfl⟩ := List.mem_map.mp mem
          rw [original_read]
          cases b <;> exact valid _ seen
        refine ⟨s.body.subst a,a,good,?_,rfl⟩
        intro b seen
        have go := restrict rows a good initial b seen
        cases b <;> exact go
    · simp [admitted,ready] at prepared
  · simp [admitted] at prepared


end SignedPaths
end Yulang.Goal.ProjectionGraph
