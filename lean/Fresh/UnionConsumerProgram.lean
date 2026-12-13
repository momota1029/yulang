import Fresh.UnionConsumerRun

/-! Public end-to-end contract for a reusable enum argument. The table
    is shared across instances. No inference state is consulted by run. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Heads (Source Least)

structure Instance where
  owner : Nat
  layout : Layout
  first : Array Nat
  inputs : Args
  kind : Kind
  outputs : Masks
  code : Table

def Instance.Offers (u : Instance) (k : Kind) (r : Row) := u.kind = k ∧ Contains u.outputs r

def Instance.run (u : Instance) (n : Nat) (v : Argument) : Option Result :=
  if v.fits u.owner u.layout u.inputs then
    some (dispatch (drive u.code n) u.owner u.first v.datum)
  else none

structure Linked where
  library : Library
  code : Table

def Library.link (l : Library) : Linked := ⟨l,load l.file⟩

def Linked.bind (l : Linked) (xs : Args) :=
  let p := l.library
  (p.infer xs).masks.map fun t =>
    Instance.mk p.owner p.layout p.first xs p.plan.kind t l.code

theorem Library.bind_exact (l : Library) (xs k r) :
    l.Offers xs k r ↔ ∃ u, l.link.bind xs = some u ∧ u.Offers k r := by
  simp only [Offers,link,Linked.bind,Option.map_eq_some_iff]
  constructor
  · rintro ⟨e,t,h,a⟩; exact ⟨_,⟨_,h,rfl⟩,e,a⟩
  · rintro ⟨_,⟨t,h,rfl⟩,e,a⟩; exact ⟨e,t,h,a⟩

namespace Definition
variable (d : Definition) (m : Source)

def bind (xs : Args) := (d.compile m).bind fun l => l.link.bind xs

theorem exact (xs k r) :
    d.Supports m xs k r ↔ ∃ u, d.bind m xs = some u ∧ u.Offers k r := by
  rw [principal,bind]
  simp only [Library.bind_exact,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨l,ok,u,hit,h⟩; exact ⟨u,⟨l,ok,hit⟩,h⟩
  · rintro ⟨u,⟨l,ok,hit⟩,h⟩; exact ⟨l,ok,u,hit,h⟩

theorem available (xs) :
    (∃ u, d.bind m xs = some u) ↔ ∃ k r, d.Supports m xs k r := by
  constructor
  · rintro ⟨u,ok⟩
    exact ⟨_,meaning u.outputs,(d.exact ..).mpr ⟨u,ok,rfl,fun _ _ => id⟩⟩
  · rintro ⟨k,r,h⟩
    obtain ⟨u,ok,_⟩ := (d.exact ..).mp h
    exact ⟨u,ok⟩

theorem run {xs u} (built : d.bind m xs = some u) (n : Nat) (v : Argument) :
    (u.run n v = none ↔ ¬v.Fits d.owner (m.catalog d.owner) xs) ∧
    (v.Fits d.owner (m.catalog d.owner) xs →
      u.run n v = some (d.eval m n v) ∧
      (d.eval m n v).Safe m.catalog u.kind (meaning u.outputs)) := by
  obtain ⟨l,ok,hit⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨t,call,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨d.rejects m ok xs n v,d.executes m ok call n v⟩

theorem stable (ns : List Nat) (same : ∀ i, i ∈ m.names ↔ i ∈ ns) (xs k r) :
    d.Supports m xs k r ↔ d.Supports {m with names := ns} xs k r := by
  have eq (s) : ({m with names := ns} : Source).lower s =
      {m.lower s with names := ns} := by
    unfold Heads.Source.lower
    congr 1
    funext i
    dsimp only
    rw [Heads.Raw.reorder m ns]
  have sol (s) (rel) : (m.lower s).Solution rel ↔ (({m with names := ns} : Source).lower s).Solution rel := by
    rw [eq]
    exact Module.solution_congr same _
  have cl (s) : (m.lower s).Closed ↔ (({m with names := ns} : Source).lower s).Closed := by
    rw [eq]
    unfold Module.Closed
    simp only [show (m.lower s).names = m.names from rfl,same]
  simp only [Supports,← Heads.Source.canonical,← m.reorder ns same,sol,cl,same]
  rfl

theorem cost {l} (ok : d.compile m = some l) (xs) :
    let run := l.infer xs
    run.visits ≤ d.rows.length * (ports m.catalog l.plan.kind).length ∧
    run.probes ≤ (l.plan.cells.map Cell.budget).sum := by
  have size := (d.image m ok).2.2.2.2.2
  unfold Library.infer
  split
  · have h := scan_bound xs l.plan.cells .empty
    exact ⟨Nat.le_trans h.1 size,h.2⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

structure Guarantees (out : Option Library) : Prop where
  compiled : ∀ l, out = some l → m.Guarantees (some l.file) ∧
    l.plan.cells.length ≤ d.rows.length * (ports m.catalog l.plan.kind).length
  bounded : ∀ l, out = some l → ∀ xs, let run := l.infer xs
    run.visits ≤ d.rows.length * (ports m.catalog l.plan.kind).length ∧
    run.probes ≤ (l.plan.cells.map Cell.budget).sum
  complete : ∀ xs, (∃ u, (out.bind fun l => l.link.bind xs) = some u) ↔
    ∃ k r, d.Supports m xs k r
  principal : ∀ xs k r, d.Supports m xs k r ↔
    ∃ u, (out.bind fun l => l.link.bind xs) = some u ∧ u.Offers k r
  execute : ∀ xs u, (out.bind fun l => l.link.bind xs) = some u → ∀ n v,
    (u.run n v = none ↔ ¬v.Fits d.owner (m.catalog d.owner) xs) ∧
    (v.Fits d.owner (m.catalog d.owner) xs →
      u.run n v = some (d.eval m n v) ∧
      (d.eval m n v).Safe m.catalog u.kind (meaning u.outputs))
  stable : ∀ ns, (∀ i, i ∈ m.names ↔ i ∈ ns) → ∀ xs k r,
    d.Supports m xs k r ↔ d.Supports {m with names := ns} xs k r

theorem end_to_end : d.Guarantees m (d.compile m) where
  compiled := by
    intro l ok
    have h := d.image m ok
    exact ⟨h.1 ▸ m.end_to_end,h.2.2.2.2.2⟩
  bounded := fun _ => d.cost m
  complete := d.available m
  principal := d.exact m
  execute := fun _ _ => d.run m
  stable := d.stable m

end Definition
end Fresh.Interval.UnionFlow.Returns.Consumer
