import Fresh.IntervalComponentSolver
import Fresh.IntervalMethodSchedule

/-!
A source for the component solver with ordinary tail calls and dots.
The two applications in a dot share one intermediate type. A declaration
owns its local bounds. Only its result heads cross the boundary during
discovery. Actual payload types cross via instantiation after selection.
-/
namespace Fresh.Interval.Scc
open Named (Term)
open Method (Site Member Block)

inductive Parameter where
  | plain (ty : Term)
  | method (owner key : String) (payload : Term)
  deriving Repr

def Parameter.ty : Parameter → Term
  | .plain a => a
  | .method k _ x => .app k x

def Parameter.member (i : Nat) : Parameter → Option Member
  | .plain _ => none
  | .method k key _ => some ⟨k,key,i⟩

structure Invoke where
  caller : Nat
  target : Nat
  arg : Term
  deriving Repr

structure Dot where
  site : Site
  arg : Term
  receiver : Term
  deriving Repr

structure Group where
  variance : Center.Declarations
  names : List Nat
  captured : List Nat
  param : Nat → Parameter
  bounds : Nat → Center.System
  calls : List Invoke
  dots : List Dot

abbrev Plan := List (Dot × Member)

namespace Group

def localBlock (g : Group) (i : Nat) : Block :=
  ⟨g.variance,g.bounds i,[],[],[],fun _ => .any⟩

def heads (g : Group) (i : Nat) : Center.System :=
  (g.localBlock i).discover.filterMap fun e =>
    match e with
    | (.field k _,.hole j) =>
      if j = i then some (.le (.app k .any) (.var i)) else none
    | _ => none

theorem heads_exact (g : Group) (i k) :
    Center.Clause.le (.app k .any) (.var i) ∈ g.heads i ↔ (g.localBlock i).Head i k := by
  rw [← Block.head_exact,heads,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b⟩,m,eq⟩
    cases a <;> cases b <;> simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,m⟩
  · rintro ⟨u,mem⟩
    exact ⟨(.field k u,.hole i),mem,by simp⟩

def registry (g : Group) := g.names.filterMap fun i => (g.param i).member i

theorem registered {g : Group} {m : Member} {k : String} (decl : m ∈ g.registry)
    (key : m.key = k) : ∃ x, g.param m.target = .method m.owner k x := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp decl
  cases e : g.param i with
  | plain => simp [e,Parameter.member] at eq
  | method owner name a =>
    simp [e,Parameter.member] at eq
    subst m
    exact ⟨a,by simpa [← key] using e⟩

def block (g : Group) : Block := {
  variance := g.variance
  base := g.names.flatMap g.heads
  copies := g.calls.map fun c => (c.caller,c.target)
  sites := g.dots.map Dot.site
  members := g.registry
  payload := fun _ => .any
}

/-- The full payload is present in the method's own signature. -/
def program (g : Group) (plan : Plan) : Program := {
  variance := g.variance
  names := g.names
  captured := g.captured
  arg := fun i => (g.param i).ty
  bounds := g.bounds
  calls := (g.calls.map fun c => ⟨c.caller,c.target,c.arg,.var c.caller⟩) ++
    (plan.flatMap fun (d,m) =>
      [⟨d.site.caller,d.site.recv,d.arg,d.receiver⟩,
       ⟨d.site.caller,m.target,d.receiver,.var d.site.caller⟩])
}

inductive Selected (g : Group) : List Dot → Plan → Prop where
  | nil : Selected g [] []
  | cons : g.block.Picks d.site m → Selected g ds rest →
      Selected g (d :: ds) ((d,m) :: rest)

def pickAll (g : Group) (ds : List Dot) : Option Plan :=
  ds.mapM fun d => (g.block.pick d.site).map (d,·)

theorem pickAll_exact (g : Group) (ds plan) :
    g.pickAll ds = some plan ↔ g.Selected ds plan := by
  induction ds generalizing plan with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    rw [pickAll,List.mapM_cons]
    change ((g.block.pick d.site).map (d,·)).bind
      (fun a => (g.pickAll ds).bind fun rest => some (a :: rest)) = some plan ↔ _
    constructor
    · intro h
      obtain ⟨_,h,tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m,pick,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rest,run,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact .cons ((Block.pick_exact _ _ _).mp pick) ((ih _).mp run)
    · intro h
      cases h with
      | cons pick tail =>
        rw [(Block.pick_exact _ _ _).mpr pick,(ih _).mpr tail]
        rfl

variable {g : Group} {ds : List Dot} {plan : Plan}

theorem Selected.sites (h : g.Selected ds plan) : plan.map Prod.fst = ds := by
  induction h <;> simp_all

theorem Selected.chosen (h : g.Selected ds plan) {d m} (mem : (d,m) ∈ plan) :
    g.block.Picks d.site m := by
  induction h with
  | nil => contradiction
  | cons pick _ ih =>
    rcases List.mem_cons.mp mem with eq | e
    · cases eq; exact pick
    · exact ih e

theorem Selected.ready (h : g.Selected g.dots plan) : g.block.Ready := by
  intro s mem
  change s ∈ g.dots.map Dot.site at mem
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp mem
  rw [← h.sites] at md
  obtain ⟨⟨a,m⟩,e,rfl⟩ := List.mem_map.mp md
  exact ⟨m,h.chosen e⟩

theorem Selected.owner (h : g.Selected ds plan) {d m} (mem : (d,m) ∈ plan) :
    ∃ x, g.param m.target = .method m.owner d.site.key x := by
  obtain ⟨⟨decl,key,_⟩,_⟩ := h.chosen mem
  exact registered decl key

end Group
end Fresh.Interval.Scc
