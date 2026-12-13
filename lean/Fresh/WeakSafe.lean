import Fresh.WeakRun

/-! Runtime assumptions are local to loads and ground cast bodies.
    The compiler itself establishes that every requested boundary is
    allowed and that every returned value belongs to its parameter. -/
namespace Fresh.Weak
open Yulang.LiteralCasts
open Fresh.Interval.UnionFlow.OpenFlow.Boundary (Ground)

def Member {V : Type} (has : V → Ground → Prop) (v : V) : ElementType → Prop
  | .expected t => has v t
  | .unionOf ts => ∃ t ∈ ts, has v t

variable {V X Y : Type}

theorem values {f : X → Except String Y} {xs ys} (h : sequence f xs = .ok ys)
    {P : Y → Prop} (step : ∀ x ∈ xs, ∀ y, f x = .ok y → P y) :
    ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [sequence] at h
    cases r : f x <;> simp only [r] at h
    · contradiction
    cases q : sequence f xs <;> simp only [q] at h
    · contradiction
    cases h
    exact List.forall_mem_cons.mpr ⟨step _ (.head _) _ r,
      ih q (fun x mem => step x (.tail _ mem))⟩

theorem position {f : X → Except String Y} {xs ys} (h : sequence f xs = .ok ys)
    {i} (lt : i < xs.length) :
    ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys i with
  | nil => simp at lt
  | cons x xs ih =>
    rw [sequence] at h
    cases r : f x <;> simp only [r] at h
    · contradiction
    cases q : sequence f xs <;> simp only [q] at h
    · contradiction
    cases h
    cases i with
    | zero => exact ⟨_,_,rfl,rfl,r⟩
    | succ i => exact ih q (Nat.lt_of_succ_lt_succ lt)

namespace Machine
variable {m : Machine V} {has : V → Ground → Prop}
variable {n : Nat} {fit : Yulang.Casts.Compatibility} {reg : Yulang.CastGraph.Registry n}

/-- Only actual source operands must be available. The same machine
    can therefore be indexed by call site and element site. -/
structure Sound (m : Machine V) (has : V → Ground → Prop) (fit : Yulang.Casts.Compatibility)
    (reg : Yulang.CastGraph.Registry n) (b : Bundle Build Ground) : Prop where
  load : ∀ job ∈ b.jobs, ∀ x ∈ job.2.literal.elements, has (m.load job.2.site x) x.source
  cast : ∀ a t, Yulang.Casts.Boundary fit.Rel reg.Explicit a t →
    ∀ v, has v a → ∀ w, m.convert a t v = .ok w → has w t

theorem typed {b} (ok : Sound m has fit reg b) {job} (mem : job ∈ b.jobs)
    {e p vs} (h : Checks fit reg e job p) (done : m.run p = .ok vs) :
    ∀ v ∈ vs, Member has v p.elementType := by
  unfold Checks at h
  generalize e job.1 = t at h
  cases h with
  | fallback =>
    refine values (P := fun v => Member has v _) done ?_
    intro instr hi v made
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    cases made
    exact ⟨x.source,List.mem_map.mpr ⟨x,hx,rfl⟩,ok.load job mem x hx⟩
  | target _ allowed =>
    refine values (P := fun v => Member has v _) done ?_
    intro instr hi v made
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact ok.cast _ _ (allowed x hx) _ (ok.load job mem x hx) v made

end Machine

theorem Each.position {r : X → Y → Prop} {xs ys} (h : Each r xs ys)
    {i : Nat} {y} (hit : ys[i]? = some y) : ∃ x ∈ xs, r x y := by
  induction h generalizing i with
  | nil => simp at hit
  | cons hp _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,.head _,hp⟩
    | succ i =>
      obtain ⟨x,m,hx⟩ := ih (i := i) hit
      exact ⟨_,.tail _ m,hx⟩

end Fresh.Weak
