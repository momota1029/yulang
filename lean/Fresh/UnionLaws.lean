import Fresh.UnionSchedule

/-! An order-free declaration rule. One relation describes the calls
    offered by all components simultaneously. Recursive calls use the
    shared local assignment. Only external calls consult the relation. -/
namespace Fresh.Interval.UnionFlow
open Scc (Cache fetch)

theorem append_groups (d u gs xs) :
    interface d u (gs ++ xs) = interface d (interface d u gs) xs ∧
    (Typable d u (gs ++ xs) ↔ Typable d u gs ∧ Typable d (interface d u gs) xs) := by
  induction gs generalizing u with
  | nil => simp [interface,Typable]
  | cons is rest ih =>
    simp only [List.cons_append,interface,Typable,(ih _).1,(ih _).2,and_assoc,and_self]

namespace Module
variable (m : Module)

/-- A declaration must type check even when no client uses it. Its
    offered pairs are exactly the instances of its whole component. -/
def Law (r : Accept) (i : Nat) :=
  let g := m.deps.members i
  (∃ s, GroupTyped m.defs g r s) ∧
  ∀ a b, r i a b ↔ ∃ s, GroupTyped m.defs g r s ∧
    Sub a (s (m.defs i).param) ∧ Sub (s (m.defs i).body.slot) b

def Solution (r : Accept) := ∀ i ∈ m.names, m.Law r i

def Supports (i : Nat) (a : Base) (r : Ty Base) :=
  m.Closed ∧ i ∈ m.names ∧ ∃ rel, m.Solution rel ∧ rel i (atom a) r

def known (cs : Cache) := interface m.defs (read empty) (ids cs).reverse
def validCache (cs : Cache) := Typable m.defs (read empty) (ids cs).reverse

theorem local_law {cs i} (ready : m.deps.Available cs i)
    {r : Accept} (agree : ∀ j, (fetch cs j).isSome = true → r j = m.known cs j)
    {j} (mem : j ∈ m.deps.members i) :
    m.Law r j ↔ (∃ s, GroupTyped m.defs (m.deps.members i) (m.known cs) s) ∧
      r j = extend m.defs (m.deps.members i) (m.known cs) j := by
  unfold Law
  rw [Scc.Program.same_members mem]
  simp only [m.group_uses ready agree]
  apply and_congr_right'
  constructor
  · intro h
    funext a b
    rw [extend,ite_eq_left mem]
    exact propext (h a b)
  · intro h a b
    rw [h,extend,ite_eq_left mem]

theorem fresh {cs i} (dec : i ∈ m.names) (built : m.deps.Built cs)
    (miss : fetch cs i = none) {j} (hit : (fetch cs j).isSome = true) :
    j ∉ m.deps.members i := by
  intro mem
  rw [← cached,List.any_eq_true] at hit
  obtain ⟨xs,h,t⟩ := hit
  obtain ⟨f,e,rfl⟩ := List.mem_map.mp h
  have k := (built.whole e (of_decide_eq_true t)).1
  have present : (fetch cs i).isSome = true := by
    rw [← cached,List.any_eq_true]
    refine ⟨f.ids,List.mem_map.mpr ⟨f,e,rfl⟩,decide_eq_true ?_⟩
    rw [k,Scc.Program.same_members mem]
    exact Scc.Program.self dec
  rw [miss] at present
  contradiction

theorem installed {cs} (built : m.deps.Built cs) (r : Accept) :
    (∀ j, (fetch cs j).isSome = true → m.Law r j) ↔
      m.validCache cs ∧ ∀ j, (fetch cs j).isSome = true → r j = m.known cs j := by
  induction built with
  | nil => simp [fetch,validCache,ids,Typable]
  | @push cs i built dec miss ready ih =>
    have atRoot := Scc.Program.self dec
    let g := m.deps.members i
    let next := m.deps.frame i cs :: cs
    have hits (j) : (fetch next j).isSome = true ↔
        j ∈ g ∨ (fetch cs j).isSome = true := by
      by_cases h : j ∈ m.deps.members i <;> simp [next,fetch,Scc.Program.frame,h,g]
    have eq : m.known next = extend m.defs g (m.known cs) := by
      unfold known
      rw [show ids next = g :: ids cs from rfl,List.reverse_cons,(append_groups ..).1]
      rfl
    have ok : m.validCache next ↔ m.validCache cs ∧
        ∃ s, GroupTyped m.defs g (m.known cs) s := by
      unfold validCache
      rw [show ids next = g :: ids cs from rfl,List.reverse_cons,(append_groups ..).2]
      simp only [Typable,and_true]; rfl
    have old (j) (h : (fetch cs j).isSome = true) : m.known next j = m.known cs j := by
      rw [eq]
      funext a b
      rw [extend,ite_eq_right (m.fresh dec built miss h)]
    constructor
    · intro laws
      obtain ⟨valid,agree⟩ := ih.mp fun j h => laws j ((hits j).mpr (.inr h))
      have step (j) (mem : j ∈ g) :=
        (m.local_law ready agree mem).mp (laws j ((hits j).mpr (.inl mem)))
      refine ⟨ok.mpr ⟨valid,(step i atRoot).1⟩,?_⟩
      intro j h
      rcases (hits j).mp h with mem|hit
      · rw [eq]; exact (step j mem).2
      · exact (agree j hit).trans (old j hit).symm
    · rintro ⟨valid,agree⟩ j h
      obtain ⟨before,group⟩ := ok.mp valid
      have same (k) (hit : (fetch cs k).isSome = true) :=
        (agree k ((hits k).mpr (.inr hit))).trans (old k hit)
      rcases (hits j).mp h with mem|hit
      · exact (m.local_law ready same mem).mpr ⟨group,
          (agree j h).trans (congrFun eq j)⟩
      · exact ih.mpr ⟨before,same⟩ j hit

theorem solution (ok : m.Closed) (r : Accept) :
    m.Solution r ↔ Typable m.defs (read empty) m.groups ∧
      ∀ i ∈ m.names, r i = interface m.defs (read empty) m.groups i := by
  obtain ⟨built,covered⟩ := Scc.Program.scheduled ((Scc.Program.closed_exact _).mp (m.closed.mpr ok))
  have declared (i) (hit : (fetch m.deps.schedule i).isSome = true) : i ∈ m.names := by
    rw [← cached,List.any_eq_true] at hit
    obtain ⟨xs,h,t⟩ := hit
    obtain ⟨f,e,rfl⟩ := List.mem_map.mp h
    exact (built.whole e (of_decide_eq_true t)).2
  rw [m.groups_eq]
  constructor
  · intro laws
    obtain ⟨valid,agree⟩ := (m.installed built r).mp fun i h => laws i (declared i h)
    exact ⟨valid,fun i mem => agree i (covered i mem)⟩
  · rintro ⟨valid,agree⟩ i mem
    exact (m.installed built r).mpr ⟨valid,fun j h => agree j (declared j h)⟩ i (covered i mem)

theorem unique (ok : m.Closed) {r t} (first : m.Solution r) (second : m.Solution t)
    {i} (mem : i ∈ m.names) : r i = t i :=
  ((m.solution ok r).mp first).2 i mem |>.trans (((m.solution ok t).mp second).2 i mem).symm

theorem supports_iff {i} (ok : m.Closed) (mem : i ∈ m.names) (a r) :
    m.Supports i a r ↔ Typable m.defs (read empty) m.groups ∧
      interface m.defs (read empty) m.groups i (atom a) r := by
  constructor
  · rintro ⟨_,_,rel,h,call⟩
    obtain ⟨valid,agree⟩ := (m.solution ok rel).mp h
    rw [agree i mem] at call
    exact ⟨valid,call⟩
  · rintro ⟨valid,call⟩
    exact ⟨ok,mem,_,(m.solution ok _).mpr ⟨valid,fun _ _ => rfl⟩,call⟩

end Module
end Fresh.Interval.UnionFlow
