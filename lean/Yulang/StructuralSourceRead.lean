import Yulang.StructuralSource
import Yulang.SccAlgorithm

/-!
Two answers for one generated graph. Keep the exact, individual literal
tags to test *all* instances of the scheme. The scalar boundary combines
the same literals into a numeric mask and reads its downward closure.
Both answers use the original slot computations and operation signatures.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source

open Region (Lower)
open Call (Op)
open OperationPackets (Interface)
open InfiniteRowHygiene (Included emptyRow)
open StructuralBase (Subtype)

variable {Atom : Type} {n : Nat}

def mask : Inference.Base → Lower
  | .int => ⟨1,false,false⟩
  | .bool => ⟨2,false,false⟩
  | .str => ⟨4,false,false⟩
  | .rat => ⟨8,false,false⟩
  | .float => ⟨16,false,false⟩
  | .unit => ⟨0,true,false⟩

def Node.lower : Node → Lower
  | .lit b => mask b
  | _ => Lower.empty

def Node.named : Node → Bool
  | .var _ | .ask .. => true
  | _ => false

def Node.kept : Node → Bool
  | .branch .. => false
  | _ => true

def selected (g : Net) (p : Node → Bool) :=
  (List.range g.size).filter fun i => g[i]?.any p

def entries (g : Net) (p : Node → Bool) := (selected g p).map fun i => (i,i)

def trace (g : Net) (edges : Node → List Nat) :=
  algorithm (g.map edges) (selected g Node.kept)

variable {g : Net} {i j : Nat} {edges : Node → List Nat}

private theorem selected_mem {p : Node → Bool} :
    i ∈ selected g p ↔ i < g.size ∧ g[i]?.any p := by simp [selected]

private theorem checked (ok : Bounded (g.map edges)) :
    Local.check (trace g edges) = true := by
  apply algorithm_ok ok
  intro i member
  rw [Array.size_map]
  exact (selected_mem.mp member).1

private theorem active (p : Node → Bool) (hp : ∀ x, p x → x.kept) :
    Region.Registered (trace g edges) (entries g p) := by
  intro e mem
  obtain ⟨i,member,rfl⟩ := List.mem_map.mp mem
  change i ∈ selected g Node.kept
  obtain ⟨lt,hit⟩ := selected_mem.mp member
  apply selected_mem.mpr
  refine ⟨lt,?_⟩
  rw [Array.getElem?_eq_getElem lt] at hit ⊢
  exact hp _ hit

private theorem named (x : Node) (h : x.named) : x.kept := by
  cases x <;> simp_all [Node.kept,Node.named]

private theorem seeded : Region.Seeded (trace g edges) (g.map Node.lower) := by
  intro i lt nonempty
  change i < (g.map edges).size at lt
  rw [Array.size_map] at lt
  apply selected_mem.mpr
  refine ⟨lt,?_⟩
  simp [Region.lower,lt] at nonempty ⊢
  cases eq : g[i] <;> simp [Node.kept]
  simp [eq,Node.lower] at nonempty

private def index (edges : Node → List Nat) (h : i < g.size) :
    Fin (trace g edges).before.size := ⟨i, by change i < (g.map edges).size; simp [h]⟩

def ids (g : Net) (edges : Node → List Nat) (p : Node → Bool) (i : Nat) :=
  if h : i < g.size then Region.ids (trace g edges) (entries g p) (index edges h) else []

theorem mem_ids (ok : Bounded (g.map edges)) (lt : i < g.size)
    (p : Node → Bool) (hp : ∀ x, p x → x.kept) :
    j ∈ ids g edges p i ↔ Path (g.map edges) i j ∧ g[j]?.any p := by
  rw [ids,dite_eq_left lt,Region.ids_mem (Local.accepts (checked ok)) (active p hp)]
  constructor
  · rintro ⟨s,mem,path⟩
    obtain ⟨t,m,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨path,(selected_mem.mp m).2⟩
  · rintro ⟨path,hit⟩
    have small := path.lt ok (by simpa using lt)
    rw [Array.size_map] at small
    exact ⟨j,List.mem_map.mpr ⟨j,selected_mem.mpr ⟨small,hit⟩,rfl⟩,path⟩

def result (g : Net) (i : Nat) : Answer :=
  if h : i < g.size then
    Region.scalar (trace g Node.values) (entries g Node.named) (g.map Node.lower)
      (index Node.values h)
  else ([],Lower.empty)

theorem result_names (g : Net) (i : Nat) : (result g i).1 = ids g Node.values Node.named i := by
  unfold result ids
  split <;> rfl

theorem result_mask (ok : Closed g) (lt : i < g.size) (t : Lower.Tag) :
    (result g i).2.Has t ↔ ∃ j, Path (g.map Node.values) i j ∧
      (Region.lower (g.map Node.lower) j).Has t := by
  rw [result,dite_eq_left lt]
  exact Region.lower_exact (checked ok.values)
    (Array.size_map.trans (Array.size_map (f := Node.values)).symm) seeded (index Node.values lt) t

private theorem represented (x : Node) : supported x.lower := by
  cases x with
  | lit b => cases b <;> rfl
  | _ => rfl

theorem result_supported (ok : Closed g) (lt : i < g.size) : supported (result g i).2 := by
  apply (supported_iff _).mpr
  intro t hit
  obtain ⟨j,path,member⟩ := (result_mask ok lt t).mp hit
  have small := path.lt ok.values (by simpa using lt)
  rw [Array.size_map] at small
  simp [Region.lower,small] at member
  exact (supported_iff _).mp (represented g[j]) t member

variable (api : Interface n Op Atom) (Γ : List (Computation n))

def params (g : Net) : Parameters n := fun i => sourceAt api Γ g[i]?

/-- Retain individual tags as well as all named inputs. -/
def exactValue (g : Net) (i : Nat) : Value n :=
  join ((ids g Node.values Node.kept i).map fun j => (params api Γ g j).1)

def effects (g : Net) (i : Nat) : Row n := fun o =>
  ∃ j ∈ ids g Node.rows Node.named i, (params api Γ g j).2 o

def least (g : Net) (i : Nat) : Computation n :=
  (exactValue api Γ g i, effects api Γ g i)

/-- Use the same signed row but the downward-closed scalar alternatives
of a structural output. -/
def projected (g : Net) (i : Nat) : Computation n :=
  (output (params api Γ g) (result g i).1 (result g i).2, effects api Γ g i)

theorem exactValue_le (ok : Closed g) (lt : i < g.size) (v : Value n) :
    Subtype Included (exactValue api Γ g i) v ↔ Values api Γ g i v := by
  rw [exactValue,join_le]
  simp only [List.forall_mem_map,mem_ids ok.values lt Node.kept (fun _ h => h)]
  constructor
  · intro h j path
    by_cases kept : g[j]?.any Node.kept
    · exact h j ⟨path,kept⟩
    cases eq : g[j]? with
    | none => exact .bottom _
    | some x =>
      cases x <;> simp [eq,Node.kept] at kept
      exact .bottom _
  · exact fun h j m => h j m.1

theorem effects_le (ok : Closed g) (lt : i < g.size) (r : Row n) :
    Included (effects api Γ g i) r ↔ Rows api Γ g i r := by
  constructor
  · intro sub j path o hit
    apply sub o
    have name : g[j]?.any Node.named := by
      cases eq : g[j]? with
      | none => rw [eq] at hit; exact False.elim hit
      | some x =>
        rw [eq] at hit
        cases x with
        | lit | branch => exact False.elim hit
        | _ => rfl
    exact ⟨j,(mem_ids ok.rows lt _ named).mpr ⟨path,name⟩,hit⟩
  · rintro h o ⟨j,mem,hit⟩
    exact h j ((mem_ids ok.rows lt _ named).mp mem).1 o hit

def Below (a b : Computation n) := Subtype Included a.1 b.1 ∧ Included a.2 b.2

theorem least_iff (ok : Closed g) (lt : i < g.size) (c : Computation n) :
    Solution api Γ g i c ↔ Valid api Γ g i ∧ Below (least api Γ g i) c := by
  simp only [Solution,Below,least,exactValue_le api Γ ok lt,effects_le api Γ ok lt]

private theorem own_tag (b : Inference.Base) : (mask b).Has (tag b) := by
  cases b <;> rfl

theorem widened (ok : Closed g) (lt : i < g.size) :
    Below (least api Γ g i) (projected api Γ g i) := by
  refine ⟨(exactValue_le api Γ ok lt _).mpr ?_, fun _ hit => hit⟩
  intro j path
  obtain ⟨inputs,scalar⟩ :=
    (output_le (params api Γ g) (result g i).1 (result g i).2 _).mp (.refl _)
  have variableAlternative (h : g[j]?.any Node.named) :
      Subtype Included (params api Γ g j).1 (projected api Γ g i).1 := by
    apply inputs
    rw [result_names,mem_ids ok.values lt _ named]
    exact ⟨path,h⟩
  by_cases name : g[j]?.any Node.named
  · exact variableAlternative name
  cases eq : g[j]? with
  | none => exact .bottom _
  | some x =>
    cases x with
    | var | ask => simp [eq,Node.named] at name
    | branch => exact .bottom _
    | lit b =>
      apply scalar b
      exact (result_mask ok lt _).mpr ⟨j,path,by simpa [Region.lower,eq,Node.lower] using own_tag b⟩

/-- Widening preserves every instance test precisely when each extra
numeric alternative is already below the exact answer. -/
theorem widening_exact (ok : Closed g) (lt : i < g.size) :
    (∀ c, Below (projected api Γ g i) c ↔ Below (least api Γ g i) c) ↔
    ∀ b, (result g i).2.Has (tag b) → Subtype Included (.base b) (exactValue api Γ g i) := by
  constructor
  · intro same
    have le := (same _).mpr (show Below (least api Γ g i) _ from ⟨.refl _, fun _ h => h⟩)
    exact ((output_le _ _ _ _).mp le.1).2
  · intro covered c
    have reverse : Below (projected api Γ g i) (least api Γ g i) := by
      refine ⟨(output_le _ _ _ _).mpr ⟨?_,covered⟩, fun _ h => h⟩
      intro j mem
      rw [result_names,mem_ids ok.values lt _ named] at mem
      exact (exactValue_le api Γ ok lt _).mp (.refl _) j mem.1
    have direct := widened api Γ ok lt
    exact ⟨fun h => ⟨.trans direct.1 h.1,h.2⟩,fun h => ⟨.trans reverse.1 h.1,h.2⟩⟩

/-- The generated vertices are scalar outputs with named external
computations. A protocol may give a name any type, including an arrow.
There are no local products, arrows, plans or handler origins. -/
def shape (g : Net) : Base :=
  ⟨⟨g.size,[],[],[],[],[],[],[],[],[]⟩,[],[],[],[],[],[],[],[],[],[],[],
    ⟨[],[],[],[],[],[],[],[],[],[],selected g Node.named⟩,⟨[],[],[],[]⟩⟩

def boundary (g : Net) : Boundary :=
  ⟨trace g Node.values,trace g Node.rows,g.map Node.lower,entries g Node.named,shape g⟩

private theorem rule_output (lt : i < g.size) :
    rule (boundary g).originalView (i,true) = some (.scalar i none) := by
  simp [rule,Boundary.originalView,boundary,shape,lt,guard]

theorem valid (ok : Closed g) (lt : i < g.size) : (boundary g).Valid [(i,true)] := by
  refine ⟨checked ok.values,checked ok.rows,active _ named,active _ named,?_,seeded,?_⟩
  · exact Array.size_map.trans (Array.size_map (f := Node.values)).symm
  · apply Postorder.add (xs := []) .nil
    intro r rule
    cases Option.some.inj ((rule_output lt).symm.trans rule)
    simp [Rule.children]

/-- Only the generated graphs and the source parameters are used.
No external traversal order or equality of a reused projection is needed. -/
theorem projected_read (ok : Closed g) (lt : i < g.size) :
    (boundary g).At (params api Γ g) (i,true) (projected api Γ g i).1 ∧
    (boundary g).project (params api Γ g) [(i,true)] (i,true) = some (projected api Γ g i).1 := by
  suffices original :
      (boundary g).At (params api Γ g) (i,true) (projected api Γ g i).1 from
    ⟨original,(Boundary.project_iff _ (valid ok lt) (.head _)).mpr original⟩
  refine ⟨.node (.output (result g i).1 (result g i).2) [],?_,
    .form .nil (.scalar (result_supported ok lt))⟩
  have root : original (trace g Node.values) (entries g Node.named) (g.map Node.lower) i =
      some (result g i) := by
    have bound : i < (trace g Node.values).before.size := (index Node.values lt).isLt
    rw [original,dite_eq_left bound,result,dite_eq_left lt,
      Region.scalar_eq (checked ok.values) (active _ named)
        (Array.size_map.trans (Array.size_map (f := Node.values)).symm) seeded]
    rfl
  apply Reads.form (rule_output lt) (children := fun _ => .node .union [])
  · simp [Rule.children]
  · simp [boundary,Rule.finish,root]

/-- Input checks emitted by a single scan. A request or condition needs
the exact value of one child. Its effects flow to the enclosing row, so
they are not restricted by the input value type. -/
inductive Obligation where
  | bound (slot : Nat)
  | condition (vertex : Nat)
  | payload (op : Op) (vertex : Nat)
  deriving DecidableEq

def requirement : Node → Option Obligation
  | .var s => some (.bound s)
  | .ask k j => some (.payload k j)
  | .branch j _ _ => some (.condition j)
  | .lit _ => none

def requirements (g : Net) := g.toList.filterMap requirement

def Holds (g : Net) : Obligation → Prop
  | .bound s => s < Γ.length
  | .condition j => Subtype Included (exactValue api Γ g j) (.base .bool)
  | .payload k j => Subtype Included (exactValue api Γ g j) (api.input k)

def Ready (g : Net) := ∀ r ∈ requirements g, Holds api Γ g r

private theorem check_iff {x : Node} (ok : Closed g) (found : g[i]? = some x) :
    Check api Γ g i ↔ ∀ r, requirement x = some r → Holds api Γ g r := by
  unfold Check
  rw [found]
  cases x with
  | var | lit => simp [requirement,Holds]
  | ask _ j | branch j _ _ =>
    have lt : j < g.size := ok found j (.head _)
    simp [requirement,Holds,exactValue_le api Γ ok lt]

theorem ready_iff (label : Atom → Inference.Base) (e : Expr Atom) :
    let (net,root) := generate label e
    Ready api Γ net ↔ Valid api Γ net root := by
  dsimp only
  have allVertices := every_generated label e (Check api Γ (generate label e).1)
  dsimp only at allVertices
  rw [Valid,allVertices]
  have ok := (generate_ok label e).1
  constructor
  · intro all j lt
    rw [check_iff api Γ ok (Array.getElem?_eq_getElem lt)]
    intro r h
    exact all r (List.mem_filterMap.mpr ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem lt),h⟩)
  · intro all r mem
    obtain ⟨x,present,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨j,lt,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp present)
    exact (check_iff api Γ ok (Array.getElem?_eq_getElem lt)).mp (all j lt) r eq

/-- A single literal already distinguishes the two answers. The raw tag
is a solution even though the reported mask also permits integers. -/
theorem strict_numeric (label : Atom → Inference.Base) (a : Atom)
    (numeric : label a = .rat ∨ label a = .float) :
    let e := Expr.lit a
    let (net,root) := generate label e
    let raw : Computation n := (.base (label a),emptyRow)
    Ready api Γ net ∧ Below (least api Γ net root) raw ∧ ¬ Below (projected api Γ net root) raw := by
  let net : Net := #[.lit (label a)]
  have ok : Closed net := (generate_ok label (.lit a)).1
  have lt : 0 < net.size := by simp [net]
  have found : net[0]? = some (.lit (label a)) := by rfl
  refine ⟨?_,⟨(exactValue_le api Γ ok lt _).mpr ?_,(effects_le api Γ ok lt _).mpr ?_⟩,?_⟩
  · change Ready api Γ net
    simp [Ready,requirements,net,requirement]
  · rw [Values,every_iff found,found]
    exact ⟨.refl _,by simp [Node.values]⟩
  · rw [Rows,every_iff found,found]
    exact ⟨fun _ h => h,by simp [Node.rows]⟩
  · intro sub
    have integer : (result net 0).2.Has (tag .int) := by
      apply (result_mask ok lt _).mpr
      refine ⟨0,.start,?_⟩
      simp [Region.lower,net,Node.lower]
      rcases numeric with h | h <;> rw [h] <;> rfl
    have bad : Subtype Included (.base .int : Value n) (.base (label a)) :=
      ((output_le (params api Γ net) (result net 0).1 _ _).mp sub.1).2 .int integer
    exact StructuralBase.distinct_bases_not_subtypes (by rcases numeric with h | h <;> simp [h]) bad

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source
