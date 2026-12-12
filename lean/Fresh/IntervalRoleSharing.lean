import Fresh.IntervalQualifiedSafety

/-!
At a concrete use, output equalities are consequences of evidence,
even if the two input terms only become equal under that substitution.
At definition time we can materialize these equalities early for
syntactically equal inputs in a common SCC.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (eval)
open Result (assocSlot)

variable {v : Center.Declarations} {cat : Catalog} {σ : Named.Env} {r t : Guard}

/-- Two method names of the same role can mention the same output.
    Repeated imports may not change its value. -/
theorem Guard.coherent {i a b k} (left : r.Holds v cat σ) (right : t.Holds v cat σ)
    (x : r.action = .role i a) (y : t.action = .role i b)
    (same : eval σ r.dot.receiver = eval σ t.dot.receiver)
    (ha : k ∈ a.outputs) (hb : k ∈ b.outputs) :
    σ (assocSlot r.start k) = σ (assocSlot t.start k) := by
  obtain ⟨_,⟨j,only,eqs⟩,_⟩ := (Guard.role_exact x _ _ _).mp left
  obtain ⟨_,⟨l,other,out⟩,_⟩ := (Guard.role_exact y _ _ _).mp right
  rw [same] at only eqs
  obtain rfl := only.2 l other.1
  exact Option.some.inj ((eqs k ha).symm.trans (out k hb))

theorem Guard.links_sound (left : r.Holds v cat σ) (right : t.Holds v cat σ) :
    Center.Satisfies v (r.links t) σ := by
  intro c mem
  unfold Guard.links at mem
  cases x : r.action <;> cases y : t.action <;> simp only [x,y] at mem <;> try contradiction
  split at mem
  · rename_i h
    obtain ⟨rfl,eq,_⟩ := h
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ha,hb⟩ := List.mem_filter.mp m
    exact Guard.coherent left right x y (by rw [eq]) (List.mem_eraseDups.mp ha)
      (of_decide_eq_true hb)
  · contradiction

variable {g : Group} {s : Selection} {i j : Nat}

theorem links_sound (src : (s.raw g).Inside i j)
    (need : ∀ r ∈ s.guards, (s.raw g).Inside i r.dot.site.caller → r.Holds g.variance cat σ) :
    Center.Satisfies g.variance (links s.guards ((s.raw g).members j) j) σ := by
  intro c mem
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨mr,eq⟩ := List.mem_filter.mp hr
  obtain ⟨mt,inside⟩ := List.mem_filter.mp ht
  have same := Program.same_members ((Program.members_exact _ _ _).mpr src)
  have localR := need r mr (by rw [of_decide_eq_true eq]; exact src)
  have localT := need t mt (by
    rw [← Program.members_exact,← same]; exact of_decide_eq_true inside)
  exact Guard.links_sound localR localT c mem

theorem sharing_at (g : Group) (s : Selection) (cat : Catalog) (n) :
    At (s.program g) s.guards (some cat) n = At (s.raw g) s.guards (some cat) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext root ρ ty
    apply propext
    simp only [At,ih]
    apply and_congr_right
    intro _
    apply exists_congr
    intro τ
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨⟨bounds,calls⟩,need,eq⟩
      exact ⟨⟨fun j src c m => bounds j src c (List.mem_append_left _ m),calls⟩,need,eq⟩
    · rintro ⟨⟨bounds,calls⟩,need,eq⟩
      refine ⟨⟨?_,calls⟩,need,eq⟩
      intro j src c m
      rcases List.mem_append.mp m with old | link
      · exact bounds j src c old
      · exact links_sound (s := s) (g := g) (cat := cat) (σ := τ) (i := root) (j := j)
          src (fun r e h => need _ e h _ rfl) c link

theorem sharing_exact (g) (s : Selection) (cat i ρ t) :
    Instance (s.program g) s.guards (some cat) i ρ t ↔
      Instance (s.raw g) s.guards (some cat) i ρ t := by
  simp only [Instance,sharing_at]

theorem raw_exact {x sc} (run : infer g sc = some x) (i cat ρ t) :
    (x.get i).Offers x.variance (some cat) ρ t ↔
      Instance (x.selection.raw g) x.selection.guards (some cat) i ρ t := by
  rw [instance_exact run,sharing_exact]

end Fresh.Interval.Scc.Constrained
