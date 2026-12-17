import Yulang.DispatchMap
import Yulang.SccKernelReach

/-! Check the entire numeric dispatch table at the graph on which it was
built. An entry is present even for a vertex that will never be selected
by a source occurrence. A skipped table is observed as all `none`.

The checker replaces hash-set visits with four finite bit closures. The
graph and the classification of a producer as fixed or open are inputs.
For an open producer we check its actual pair of endpoints, including the
unit and range flags. A source node's assignment to a port and execution
of the selected implementation are outside the observation. -/
namespace Yulang.UnifiedInference.DispatchReplay

open SccProjection (Graph Bounded next source_lt)
open SccProjection.Kernel (close close_iff)
open SccProjection.Components (edges mem_edges transpose transpose_edge transpose_path)
open SccProjection.Region (Lower)
open Fresh (Base)
open AssociatedBounds (Query Fixed atom floor)
open DispatchRepresentation (build Wider)

structure Port where
  lower : Lower
  alternative : Option Lower

structure Snapshot where
  edges : Graph
  ports : Array Port

def Snapshot.port (s : Snapshot) (i : Nat) :=
  s.ports[i]?.getD ⟨Lower.empty, none⟩

private def Port.cap (p : Port) : Base := if p.lower = atom .rat then .rat else .float

def Port.valid (p : Port) :=
  p.alternative.all fun lo => decide (p.lower = atom p.cap ∧ lo = atom .int)

def Snapshot.query (s : Snapshot) (start : Nat) : Query Nat :=
  ⟨s.edges, start, fun i =>
     if (s.port i).alternative.isSome then .child i else .fixed (s.port i).lower,
   fun i => (s.port i).cap⟩

/-- A mask for the ports which can reach a seed in the original graph.
The finite closure runs on the reverse edges with no `HashSet` operations. -/
def mask (g : Graph) (seed : Nat → Bool) : Nat :=
  close g.size ((edges g).map Prod.swap) ((List.range g.size).filter seed)

variable {g : Graph} {i : Nat}

theorem mask_eq (ok : Bounded g) (hi : i < g.size) (seed : Nat → Bool) :
    (mask g seed).testBit i = (SccProjection.Broadcast.marks g seed)[i]?.getD false := by
  have valid : Bounded (transpose g) := by
    intro a b e
    rw [show (transpose g).size = g.size from SccProjection.Components.size_scatter ..]
    exact source_lt ((transpose_edge ok).mp e)
  have rev (a b) : (a,b) ∈ (edges g).map Prod.swap ↔ b ∈ next (transpose g) a := by
    rw [transpose_edge ok, ← mem_edges]
    constructor
    · intro m
      obtain ⟨⟨x,y⟩,e,eq⟩ := List.mem_map.mp m
      cases eq
      exact e
    · exact fun e => List.mem_map.mpr ⟨_,e,rfl⟩
  have result := close_iff valid rev ((List.range g.size).filter seed) i
  rw [show (transpose g).size = g.size from SccProjection.Components.size_scatter ..] at result
  rw [Bool.eq_iff_iff, mask, result, SccProjection.Broadcast.marked seed ok hi]
  simp only [List.mem_filter, List.mem_range, transpose_path ok]
  exact ⟨fun ⟨j,⟨_,h⟩,p⟩ => ⟨j,p,h⟩, fun ⟨j,p,h⟩ => ⟨j,⟨p.lt ok hi,h⟩,p⟩⟩

private def chosen (q : Query Nat) (b : Base) : Nat → Bool :=
  let hit := mask q.graph (DispatchRepresentation.minHit q.cap q.terms b)
  let over := mask q.graph (DispatchRepresentation.mayExceed q.cap q.terms b)
  fun i => hit.testBit i && !over.testBit i

def decisions (q : Query Nat) : Nat → Option Base :=
  let wide := chosen q .float
  let rational := chosen q .rat
  fun i => if wide i then some .float else if rational i then some .rat else none

theorem decisions_eq (q : Query Nat) (ok : Bounded q.graph) (hi : i < q.graph.size) :
    decisions q i = (build q).get i := by
  unfold decisions chosen
  simp only [mask_eq ok hi]
  rfl

def replay (s : Snapshot) : List (Option Base) :=
  (List.range s.edges.size).map (decisions (s.query 0))

def wellFormed (s : Snapshot) : Bool :=
  decide (s.ports.size = s.edges.size) &&
  s.edges.toList.all (fun xs => xs.all fun j => decide (j < s.edges.size)) &&
  s.ports.toList.all Port.valid

def check (s : Snapshot) (actual : List (Option Base)) : Bool :=
  wellFormed s && decide (actual = replay s)

variable {s : Snapshot} {actual : List (Option Base)}

structure Valid (s : Snapshot) : Prop where
  size : s.ports.size = s.edges.size
  bounded : Bounded s.edges
  sources : ∀ i (hi : i < s.ports.size), Port.valid s.ports[i]

private theorem valid_iff : check s actual = true ↔ Valid s ∧ actual = replay s := by
  simp only [check, wellFormed, Bool.and_eq_true_iff, decide_eq_true_eq, Array.all_toList,
    Array.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨size, edges⟩, ports⟩, result⟩
    refine ⟨⟨size, ?_, ports⟩, result⟩
    intro a b e
    have ha := source_lt e
    apply edges a ha b
    simpa [next, ha] using e
  · rintro ⟨valid, result⟩
    refine ⟨⟨⟨valid.size, ?_⟩, valid.sources⟩, result⟩
    intro a ha b e
    exact valid.bounded (show b ∈ next s.edges a by simpa [next, ha] using e)

theorem wellFormed_iff : wellFormed s ↔ Valid s := by
  simpa [check] using (valid_iff (s := s) (actual := replay s))

/-- Including the negative results: a shorter observation, an extra port
or a missing hint all invalidate equality. The choice of start is immaterial. -/
theorem check_iff (start : Nat) :
    check s actual = true ↔ Valid s ∧
      actual = (List.range s.edges.size).map (build (s.query start)).get := by
  have same : replay s = (List.range s.edges.size).map (decisions (s.query start)) := rfl
  rw [valid_iff, same]
  apply and_congr_right
  intro valid
  rw [List.map_congr_left (f := decisions (s.query start)) (g := (build (s.query start)).get)
    (fun _ m => decisions_eq _ valid.bounded (List.mem_range.mp m : _ < s.edges.size))]

theorem checked (ok : check s actual) (start : Nat) :
    Valid s ∧ actual.length = s.edges.size ∧
    ∀ i < s.edges.size, actual[i]? = some ((build (s.query start)).get i) := by
  obtain ⟨valid, rfl⟩ := (check_iff start).mp ok
  exact ⟨valid, by simp, fun j hj => by simp [hj]⟩

/-- The two local tests use exactly the numeric endpoints observed at
the port. A recorded child denotes one shared choice at every use. -/
theorem endpoints (ok : check s actual) (hi : i < s.edges.size) (start : Nat) :
    let q := s.query start
    let p := s.port i
    (q.terms i).atChoice q.cap = p.lower ∧
    (q.terms i).atChoice (floor ∘ q.cap) = p.alternative.getD p.lower ∧
    (p.alternative.isSome → Wider (q.cap i)) := by
  obtain ⟨valid, _⟩ := valid_iff.mp ok
  have bound : i < s.ports.size := by rwa [valid.size]
  have port : (s.port i).valid := by simpa [Snapshot.port, bound] using valid.sources i bound
  simp only [Snapshot.query]
  generalize portEq : s.port i = p at *
  cases alt : p.alternative with
  | none => simp [AssociatedBounds.Source.atChoice]
  | some lo =>
    simp [Port.valid, alt] at port
    obtain ⟨cap, lower⟩ := port
    simp only [Option.isSome_some, ↓reduceIte, AssociatedBounds.Source.atChoice,
      Function.comp_apply, Option.getD_some, portEq, cap.symm, lower]
    have wide : Wider p.cap := by unfold Port.cap; split <;> simp [Wider]
    have least : floor p.cap = .int := by unfold Port.cap; split <;> rfl
    simp [least, wide]

theorem selects (ok : check s actual) (hi : i < s.edges.size) (b : Base) :
    actual[i]? = some (some b) ↔ Wider b ∧ Fixed (s.query i) b := by
  obtain ⟨valid, _, all⟩ := checked ok i
  rw [all i hi, Option.some.injEq]
  exact DispatchRepresentation.get_iff (s.query i) valid.bounded hi b

theorem absent (ok : check s actual) (hi : i < s.edges.size) :
    actual[i]? = some none ↔ ∀ b, Wider b → ¬ Fixed (s.query i) b := by
  constructor
  · intro missing b w h
    have hit := (selects ok hi b).mpr ⟨w,h⟩
    simp [missing] at hit
  · intro no
    have found := (checked ok i).2.2 i hi
    cases atPort : (build (s.query i)).get i with
    | none => exact found.trans (congrArg some atPort)
    | some b =>
      obtain ⟨wide, fixed⟩ := (selects ok hi b).mp (found.trans (congrArg some atPort))
      exact False.elim (no b wide fixed)

theorem faithful {b result : Base} {ξ : Nat → Base} {α β γ}
    (ok : check s actual) (hi : i < s.edges.size) (found : actual[i]? = some (some b))
    (legal : AssociatedBounds.Admissible (s.query i).cap ξ)
    (ty : ∀ t, AssociatedBounds.Denotes (s.query i) ξ t ↔ (atom result).Has t)
    {x : DispatchRepresentation.Item α} (value : DispatchRepresentation.IsValue (s.query i) ξ x)
    (convert : Base → DispatchRepresentation.Item α → β) (dispatch : Base → β → γ) :
    DispatchRepresentation.Safe (DispatchRepresentation.attach b x) ∧
    DispatchRepresentation.use convert dispatch (DispatchRepresentation.attach b x) =
      dispatch result (convert result x) :=
  DispatchRepresentation.specializes ((selects ok hi b).mp found).2 legal ty value convert dispatch

/- An open float cap alone cannot choose the float dictionary. Adding
a fixed producer can fix the answer. A third independent producer (unit)
invalidates it. Both ends of a cycle see the same rational producer. -/
private def sample : Snapshot :=
  ⟨#[[], [], [0,1], [2], [5], [4,4]],
   #[⟨atom .float, some (atom .int)⟩, ⟨atom .float, none⟩, ⟨⟨0,false,false⟩, none⟩,
     ⟨⟨0,true,false⟩, none⟩, ⟨atom .rat, none⟩, ⟨⟨0,false,false⟩, none⟩]⟩

example : check sample [none,some .float,some .float,none,some .rat,some .rat] =
    true := by decide +kernel
example : check sample [some .float,some .float,some .float,none,some .rat,some .rat] =
    false := by decide +kernel
example : check sample [none,some .float,some .float,none,some .rat] =
    false := by decide +kernel
example : check ⟨#[[]], #[⟨atom .rat, some (atom .rat)⟩]⟩ [none] = false := by decide +kernel
example : check ⟨#[[1]], #[⟨atom .rat, none⟩]⟩ [some .rat] = false := by decide +kernel

end Yulang.UnifiedInference.DispatchReplay
