import Fresh.IntervalIndexed

/-! Project a set of child nodes using the completed adjacency index.
    Read each selected row once. Canonical order is the graph's
    node order, independently of the order in which edges arrived. -/
namespace Fresh.Interval.Indexed.Projection
open Refine

variable {cs : Constraints} (c : Closed cs)

def keys (cs : Constraints) (xs : List I) :=
  (xs.filter fun x => decide (x ∈ nodes cs)).eraseDups

def entries (upper : Bool) (xs : List I) :=
  (keys cs xs).flatMap fun x => x :: (if upper then c.g.upper x else c.g.lower x)

def rigid (upper : Bool) (xs : List I) :=
  ((entries c upper xs).filter fun x => decide (tag x ≠ .any)).eraseDups

def ordered (upper : Bool) (xs : List I) :=
  let ys := rigid c upper xs
  (nodes cs).filter fun a => decide (a ∈ ys)

structure Request where
  lo : List I
  hi : List I

def seed (x : I) : Request := ⟨[x],[x]⟩

def follow (s : Span) (neg : Bool) : Request :=
  ⟨(if neg then s.hi else s.lo).map (child neg),
   (if neg then s.lo else s.hi).map (child neg)⟩

def Request.eval (q : Request) (c : Closed cs) : Span := ⟨ordered c false q.lo,ordered c true q.hi⟩

theorem keys_mem (cs xs x) : x ∈ keys cs xs ↔ x ∈ xs ∧ x ∈ nodes cs := by
  simp [keys]

theorem lower (xs a) :
    a ∈ entries c false xs ↔ ∃ x ∈ xs, (a,x) ∈ saturate cs := by
  simp only [entries,List.mem_flatMap,keys_mem,Bool.false_eq_true,↓reduceIte]
  constructor
  · rintro ⟨x,⟨m,n⟩,h⟩
    exact ⟨x,m,(c.lower _ _ n).mp h⟩
  · rintro ⟨x,m,h⟩
    have n := ((saturate_iff _ _ _).mp h).valid.2
    exact ⟨x,⟨m,n⟩,(c.lower _ _ n).mpr h⟩

theorem upper (xs b) :
    b ∈ entries c true xs ↔ ∃ x ∈ xs, (x,b) ∈ saturate cs := by
  simp only [entries,List.mem_flatMap,keys_mem,↓reduceIte]
  constructor
  · rintro ⟨x,⟨m,n⟩,h⟩
    exact ⟨x,m,(c.upper _ _ n).mp h⟩
  · rintro ⟨x,m,h⟩
    have n := ((saturate_iff _ _ _).mp h).valid.1
    exact ⟨x,⟨m,n⟩,(c.upper _ _ n).mpr h⟩

theorem root_eq (x) : (seed x).eval c = (graph cs).span x := by
  unfold Request.eval seed ordered Graph.span
  congr 1 <;> apply List.filter_congr <;> intro y _ <;> apply Bool.eq_iff_iff.mpr <;>
    simp [rigid,lower,upper,graph,and_comm]

theorem step_eq (s neg) : (follow s neg).eval c = (graph cs).step s neg := by
  unfold Request.eval follow ordered Graph.step
  dsimp only
  congr 1 <;> apply List.filter_congr <;> intro y _ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq,rigid,List.mem_eraseDups,List.mem_filter,lower,upper,
      Bool.and_eq_true,List.any_eq_true,graph] <;>
    rw [and_comm] <;> apply and_congr_right <;> intro _
  all_goals
    constructor
    · rintro ⟨x,m,e⟩
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
      exact ⟨a,h,decide_eq_true e⟩
    · rintro ⟨a,m,e⟩
      exact ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,of_decide_eq_true e⟩

end Fresh.Interval.Indexed.Projection
