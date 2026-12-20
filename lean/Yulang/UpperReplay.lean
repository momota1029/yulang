import Yulang.RustUpper

/-!
# Replay a call of Graph::propagate_upper_bounds

Verify the pre-pass fold of independent uses, every stack pop, the
published upper bounds and all local lower comparisons. No result of
solving the graph is supplied as an initial condition. Uses carried
from another invocation are inputs to this one. Source attribution and
the order of diagnostics are separate questions.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.Replay

open Region (Lower)
open Rust (program Loop)
open Structural.Core (supported)
open Structural.Core.Source.Replay (scalar)

structure Sample where
  graph : Graph
  demands : Array (List Lower)
  before : List Cap
  order : List Nat
  after : List Cap
  lower : Array Lower
  comparisons : List Bool

def Sample.uses (d : Sample) : Demands := fun i => d.demands[i]?.getD []
def Sample.start (d : Sample) := initial d.graph (combine ∘ d.uses)
def Sample.lo (d : Sample) (i : Nat) := d.lower[i]?.getD Lower.empty
def Sample.tests (d : Sample) (a : Array Cap) :=
  (List.range d.graph.size).map fun i => pass (d.lo i) (a[i]?.getD none)

def follow (g : Graph) : State → List Nat → Option (Array Cap)
  | ⟨a,[]⟩,[] => some a
  | ⟨a,i::xs⟩,j::js =>
    if i = j then follow g (program.pop g a i xs) js else none
  | _,_ => none

def check (d : Sample) :=
  decide (d.demands.size = d.graph.size) && decide (d.lower.size = d.graph.size) &&
  (List.range d.graph.size).all (fun i => (next d.graph i).all fun j => decide (j < d.graph.size)) &&
  decide (d.start.table.toList = d.before) &&
  match follow d.graph d.start d.order with
  | none => false
  | some a => decide (a.toList = d.after) && decide (d.tests a = d.comparisons)

theorem follow_iff {g : Graph} {s : State} {xs : List Nat} {a : Array Cap} :
    follow g s xs = some a ↔ Loop g s xs ⟨a,[]⟩ := by
  constructor
  · induction xs generalizing s with
    | nil =>
      rcases s with ⟨b,_|_⟩
      · intro h; cases h; exact .done
      · intro h; contradiction
    | cons j js ih =>
      rcases s with ⟨b,_|⟨i,is⟩⟩
      · intro h; contradiction
      rw [follow]
      split
      · rename_i e; subst j; exact fun h => .step (ih h)
      intro h; contradiction
  · intro h
    suffices ∀ {s xs r}, Loop g s xs r → follow g s xs = some r.table from this h
    intro s xs r loop
    induction loop with
    | done => rfl
    | step _ ih => rw [follow,ite_eq_left rfl]; exact ih

structure Matches (d : Sample) : Prop where
  rows : d.demands.size = d.graph.size
  lowers : d.lower.size = d.graph.size
  ok : Bounded d.graph
  before : d.start.table.toList = d.before
  loop : Loop d.graph d.start d.order ⟨d.after.toArray,[]⟩
  comparisons : d.tests d.after.toArray = d.comparisons

variable {d : Sample}

theorem check_iff (d : Sample) : check d ↔ Matches d := by
  unfold check
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨rows,lo⟩,edges⟩,before⟩,rest⟩
    cases e : follow d.graph d.start d.order with
    | none => simp [e] at rest
    | some a =>
      simp only [e,Bool.and_eq_true,decide_eq_true_eq] at rest
      refine ⟨rows,lo,fun {_ _} edge => edges _ (source_lt edge) _ edge,before,?_,?_⟩
      · rw [← rest.1]; exact follow_iff.mp e
      · rw [← rest.1]; exact rest.2
  · intro h
    refine ⟨⟨⟨⟨h.rows,h.lowers⟩,fun _ _ _ e => h.ok e⟩,h.before⟩,?_⟩
    rw [follow_iff.mpr h.loop]
    simp [h.comparisons]

theorem result (h : check d) (j : Nat) :
    d.after[j]?.getD none = bound d.graph d.uses j := by
  have m := (check_iff _).mp h
  have same := m.loop.result m.ok
  simpa only [bound,State.read,List.getElem?_toArray] using congrArg (fun s => s.read j) same

theorem observed_iff (h : check d) (j : Nat) (t : Option Lower.Tag) :
    Allows (d.after[j]?.getD none) t ↔ ∀ a, Uses d.graph d.uses j a → Allows (some a) t := by
  rw [result h]
  exact bound_iff ((check_iff d).mp h).ok _ _ _

theorem accepted_iff {n : Nat} (h : check d)
    (valid : ∀ j, j < d.graph.size → (d.lo j).Normal ∧ supported (d.lo j)) :
    d.comparisons.all id ↔ original d.graph d.uses (fun j => scalar (n := n) (d.lo j)) := by
  have m := (check_iff _).mp h
  rw [← m.comparisons,← ground_iff m.ok _ _ valid]
  simp only [Sample.tests,List.all_eq_true,List.forall_mem_map,List.mem_range,id_eq,
    List.getElem?_toArray,result h]

/-- Classify the measured lower masks separately. A range never gets
decoded as a structural type. It still participates in the tag test. -/
def measure (d : Sample) (core : Bool) :=
  check d &&
  (List.range d.graph.size).all (fun i =>
    decide (Lower.canonical (d.lo i).scalars = (d.lo i).scalars) &&
    (d.uses i).all (fun a =>
      decide (a.scalars.toNat < 32) && decide (Lower.canonical a.scalars = a.scalars))) &&
  decide (((List.range d.graph.size).all (fun i => supported (d.lo i))) = core)

variable {core : Bool}

theorem measure_iff (d : Sample) (core : Bool) :
    measure d core ↔ check d ∧
      (∀ i, i < d.graph.size → (d.lo i).Normal ∧
        ∀ a ∈ d.uses i, a.scalars.toNat < 32 ∧ a.Normal) ∧
      (core ↔ ∀ i, i < d.graph.size → supported (d.lo i)) := by
  simp only [measure,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Lower.Normal,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [eq_comm,Bool.eq_iff_iff]
  simp only [List.all_eq_true,List.mem_range]

theorem all_tags (h : measure d core) (j : Nat) (hj : j < d.graph.size) :
    d.comparisons[j]? = some true ↔
      ∀ a, Uses d.graph d.uses j a → ∀ t, (d.lo j).Has t → a.Has t := by
  obtain ⟨actual,valid,_⟩ := (measure_iff _ _).mp h
  have m := (check_iff d).mp actual
  have atPort : d.comparisons[j]? = some (pass (d.lo j) (d.after[j]?.getD none)) := by
    rw [← m.comparisons]
    simp [Sample.tests,hj]
  have acceptance (x : Cap) : pass (d.lo j) x ↔
      ∀ t, (d.lo j).Has t → Allows x (some t) := by
    cases x <;> simp [pass,Allows,fits (valid j hj).1]
  rw [atPort,Option.some.injEq,acceptance]
  simp only [observed_iff actual]
  exact ⟨fun f a m t h => f t h a m,fun f t h a m => f a m t h⟩

theorem core_iff (n : Nat) (h : measure d true) :
    d.comparisons.all id ↔ original d.graph d.uses (fun j => scalar (n := n) (d.lo j)) := by
  obtain ⟨actual,valid,ground⟩ := (measure_iff _ _).mp h
  exact accepted_iff actual fun j hj => ⟨(valid j hj).1,ground.mp rfl j hj⟩

private theorem unique {g : Graph} {s t : State} {p q x y : Nat}
    (a : Run g s p x t) (b : Run g s q y t) : p = q ∧ x = y := by
  induction a generalizing q y with
  | done => cases b; exact ⟨rfl,rfl⟩
  | step _ ih =>
    cases b with
    | step rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem measured_cost (h : measure d core) :
    d.order.length ≤ 8 * d.graph.size ∧ Rust.reads d.graph d.order ≤ 8 * Local.arcCount d.graph := by
  obtain ⟨actual,valid,_⟩ := (measure_iff _ _).mp h
  have m := (check_iff d).mp actual
  have run := m.loop.run
  rw [m.loop.result m.ok] at run
  obtain ⟨_,_,ref,p,e⟩ := normal_cost (ds := d.uses) m.ok (fun i hi => (valid i hi).2)
  obtain ⟨rfl,rfl⟩ := unique run ref
  exact ⟨p,e⟩

/-- Optional diagnostic for structural clients. It inspects the local
uses that reach one port, not just the resulting mask. It is not part
of the linear worklist. This tests the interpretation of the six
structural tags only, as in `source_iff`. -/
def complete (d : Sample) (j : Nat) :=
  let uses := perPort (clients d.graph d.uses) j
  uses.isEmpty || uses.any fun a =>
    uses.all fun b => Structural.Core.Source.Replay.subset a b

theorem complete_iff (n : Nat) (h : check d) (j : Nat) :
    complete d j ↔ ∀ v : Structural.Core.Value n,
      Admits v (d.after[j]?.getD none) ↔ ∀ a, Uses d.graph d.uses j a →
        StructuralBase.Subtype InfiniteRowHygiene.Included v (scalar a) := by
  rw [result h,structural_iff ((check_iff _).mp h).ok]
  have nil (xs : List Lower) : xs.isEmpty ↔ ∀ x, x ∉ xs := by
    cases xs with
    | nil => simp
    | cons a xs => exact ⟨by simp,fun no => (no a List.mem_cons_self).elim⟩
  simp only [complete,Bool.or_eq_true,nil,List.any_eq_true,List.all_eq_true,perPort_iff,
    clients_iff,Least]

section

-- Two sites feed one supplier. Nested demands admit a least use.
-- Incomparable ones can yield the same mask as an explicit bottom
-- demand but have a different set of structural solutions.
private def conflict (a b z : Lower) : Sample :=
  ⟨#[[],[0],[0]], #[[],[a],[b]], [none,some a,some b], [2,0,1,0],
    [some z,some a,some b], #[.empty,.empty,.empty], [true,true,true]⟩

private def nested := conflict ⟨8,false,false⟩ ⟨16,false,false⟩ ⟨8,false,false⟩
private def disjoint := conflict ⟨2,false,false⟩ ⟨4,false,false⟩ .empty
private def explicitBottom := conflict .empty ⟨4,false,false⟩ .empty

example : measure nested true = true ∧ complete nested 0 = true := by decide +kernel
example : measure disjoint true = true ∧ complete disjoint 0 = false := by decide +kernel
example : measure explicitBottom true = true ∧ complete explicitBottom 0 = true := by decide +kernel

end

/-- One actual upper-cap store: sender, receiver, prior receiver cap,
frozen sender cap, and cap read back from the receiver after the store. -/
abbrev Write := Nat × Nat × Cap × Cap × Cap

def edgeWrites (i : Nat) (sent : Cap) : State → List Nat → List Write
  | _, [] => []
  | s, j :: js =>
    let old := s.read j
    let installed := program.merge old sent
    let rest := edgeWrites i sent (program.edge sent s j) js
    if installed = old then rest else (i, j, old, sent, installed) :: rest

/-- Reconstruct the write observation from the checked visit order.
In particular the sent cap stays fixed even with self edges. -/
def expectedWrites (g : Graph) (s : State) : List Nat → List Write
  | [] => []
  | i :: order =>
    edgeWrites i (s.read i) ⟨s.table, s.work.tail⟩ (next g i) ++
      expectedWrites g (program.pop g s.table i s.work.tail) order

def measureWrites (d : Sample) (core : Bool) (actual : List Write) : Bool :=
  measure d core && decide (actual = expectedWrites d.graph d.start d.order)

theorem measureWrites_iff (d : Sample) (core : Bool) (actual : List Write) :
    measureWrites d core actual = true ↔
      measure d core = true ∧ actual = expectedWrites d.graph d.start d.order := by
  simp [measureWrites]

theorem measuredWrites (h : measureWrites d core actual = true) :
    Matches d ∧ actual = expectedWrites d.graph d.start d.order := by
  obtain ⟨m, w⟩ := (measureWrites_iff d core actual).mp h
  have checked : check d = true := by
    exact ((measure_iff d core).mp m).1
  exact ⟨(check_iff d).mp checked, w⟩

/-- Apply only installed caps, checking the receiver before each store.
This does not traverse the graph or execute the worklist. -/
def applyWrites (a : Array Cap) : List Write → Option (Array Cap)
  | [] => some a
  | (_, j, old, sent, installed) :: rest =>
    if a[j]?.getD none = old ∧ program.merge old sent = installed then
      applyWrites (a.setIfInBounds j installed) rest
    else none

private theorem applyWrites_append (a : Array Cap) (xs ys : List Write) :
    applyWrites a (xs ++ ys) = (applyWrites a xs).bind (applyWrites · ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons w xs ih =>
    rcases w with ⟨i, j, old, sent, installed⟩
    simp only [List.cons_append, applyWrites]
    split
    · apply ih
    · rfl

private theorem applyWrites_edges (i : Nat) (sent : Cap) (s : State) (js : List Nat) :
    applyWrites s.table (edgeWrites i sent s js) =
      some ((js.foldl (program.edge sent) s).table) := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    rw [edgeWrites, List.foldl_cons]
    by_cases unchanged : program.merge (s.read j) sent = s.read j
    · rw [ite_eq_left unchanged]
      have step : program.edge sent s j = s := by
        change (if program.merge (s.read j) sent = s.read j then s else _) = _
        rw [ite_eq_left unchanged]
      rw [step]
      exact ih s
    · have step : program.edge sent s j =
          ⟨s.table.setIfInBounds j (program.merge (s.read j) sent), j :: s.work⟩ := by
        change (if program.merge (s.read j) sent = s.read j then s else _) = _
        rw [ite_eq_right unchanged]
        rfl
      rw [ite_eq_right unchanged, applyWrites, ite_eq_left ⟨rfl, rfl⟩]
      have eq := congrArg State.table step
      change (program.edge sent s j).table = s.table.setIfInBounds j (program.merge (s.read j) sent) at eq
      rw [← eq]
      exact ih _

theorem applyWrites_loop {g : Graph} {s r : State} {order : List Nat}
    (run : Loop g s order r) :
    applyWrites s.table (expectedWrites g s order) = some r.table := by
  induction run with
  | done => rfl
  | @step a i xs order r tail ih =>
    change applyWrites a (edgeWrites i (a[i]?.getD none) ⟨a,xs⟩ (next g i) ++
      expectedWrites g (program.pop g a i xs) order) = some r.table
    rw [applyWrites_append, applyWrites_edges i (a[i]?.getD none) ⟨a,xs⟩ (next g i)]
    exact ih

/-- Accepted stores reconstruct the actual reported table from the
independently folded source demands, with each old cap checked in order.
The write-list check also locates each sender at its frozen worklist pop. -/
theorem actualStores_reconstruct (h : measureWrites d core actual = true) :
    applyWrites d.start.table actual = some d.after.toArray := by
  obtain ⟨matched, rfl⟩ := measuredWrites h
  exact applyWrites_loop matched.loop

end Yulang.UnifiedInference.SccProjection.Upper.Replay
