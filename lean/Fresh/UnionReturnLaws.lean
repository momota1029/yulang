import Fresh.UnionReturnInfer

/-! Compute the SCCs from all calls, including every dispatch target.
    The specification quantifies over simultaneous solutions; the
    scheduler and the graph solver do not occur in the declaration law. -/
namespace Fresh.Interval.UnionFlow.Returns
open Scc (Cache fetch)

def Term.targets : Term → List Nat
  | .scalar e | .abort _ e | .make _ _ _ (some e) => e.targets
  | .read _ | .make _ _ _ none => []
  | .bind a b => a.targets ++ b.targets
  | .branch _ c a b => c.targets ++ a.targets ++ b.targets
  | .jump _ i e => i :: e.targets
  | .cases _ _ fs a _ => fs.toList ++ a.targets
  | .absurd _ a => a.targets

theorem Site.uses (z : Site) (ds s) {r t : Rel} (h : ∀ i ∈ z.arms.toList, r i = t i) :
    z.Check ds r s ↔ z.Check ds t s := by
  unfold Check Arm scalars
  apply and_congr_right'
  apply and_congr_right'
  refine forall_congr' fun tag => forall_congr' fun _ => exists_congr fun j =>
    exists_congr fun i => and_congr_right' (and_congr_right fun hit => ?_)
  rw [h i (List.mem_of_getElem? (i := tag) (by simpa using hit))]

theorem Term.uses {r t : Rel} (ds s ns) (e : Term)
    (agree : ∀ i ∈ e.targets, r i = t i) :
    e.Check ds r s ns ↔ e.Check ds t s ns := by
  have sub (ns) (a : Expr) (h : ∀ i ∈ a.targets, r i = t i) :=
    UnionFlow.uses (r := scalars r) (t := scalars t) s (names ns) a
      (fun i m => by funext x y; simp only [scalars,h i m])
  induction e generalizing ns with
  | scalar a | abort _ a => simp only [Check,sub ns a agree]
  | make _ _ _ a =>
    cases a with
    | none => rfl
    | some a => rw [Check,Check,sub ns a agree]
  | read => rfl
  | bind a b ia ib =>
    obtain ⟨l,h⟩ := List.forall_mem_append.mp agree
    exact and_congr (ia ns l) (ib (a.place::ns) h)
  | branch _ c _ _ ia ib =>
    obtain ⟨ca,h⟩ := List.forall_mem_append.mp agree
    obtain ⟨ct,l⟩ := List.forall_mem_append.mp ca
    exact and_congr (sub ns c ct) (and_congr_right' (and_congr (ia ns l) (and_congr (ib ns h) Iff.rfl)))
  | jump _ _ e =>
    obtain ⟨h,m⟩ := List.forall_mem_cons.mp agree
    rw [Check,Check,h,sub ns e m]
  | absurd _ _ ia => exact and_congr (ia ns agree) Iff.rfl
  | cases x o fs a dead ia =>
    obtain ⟨h,m⟩ := List.forall_mem_append.mp agree
    exact and_congr (ia ns m) ((Site.mk x o fs a.place dead).uses ds s (t := t) h)

structure Module where
  names : List Nat
  defs : Defs
  catalog : Catalog

namespace Module
variable (m : Module)

/-- Supply only the dependency information to the existing scheduler. -/
def deps : Scc.Program where
  names := m.names
  calls := m.names.flatMap fun i =>
    (m.defs i).body.targets.map fun j => ⟨i,j,.any,.any⟩
  variance := fun _ => .invariant
  captured := []
  arg := fun _ => .any
  bounds := fun _ => []

def Closed := ∀ i ∈ m.names, ∀ j ∈ (m.defs i).body.targets, j ∈ m.names

theorem closed : m.deps.closed = true ↔ m.Closed := by
  rw [Scc.Program.closed_exact]
  constructor
  · intro ok i mem j call
    exact (ok ⟨i,j,.any,.any⟩ (List.mem_flatMap.mpr ⟨i,mem,
      List.mem_map.mpr ⟨j,call,rfl⟩⟩)).2
  · intro ok c h
    obtain ⟨i,mem,cs⟩ := List.mem_flatMap.mp h
    obtain ⟨j,call,rfl⟩ := List.mem_map.mp cs
    exact ⟨mem,ok i mem j call⟩

def groups : Groups := (arrange m.deps m.deps.order []).reverse

theorem groups_eq : m.groups = (ids m.deps.schedule).reverse :=
  congrArg List.reverse (arrange_eq m.deps m.deps.order [])

theorem once (ok : m.Closed) {i} (mem : i ∈ m.names) :
    (m.groups.filter fun xs => decide (i ∈ xs)).length = 1 := by
  have h := m.deps.schedule_once ((Scc.Program.closed_exact _).mp (m.closed.mpr ok)) mem
  simpa [groups_eq,ids,List.filter_reverse,List.filter_map,Function.comp_def] using h

/-- During the push of an entire component, every external call in
    every member can only inspect a previously installed interface. -/
theorem group_uses {cs i} (ready : m.deps.Available cs i)
    {r t : Rel} (agree : ∀ j, (fetch cs j).isSome = true → r j = t j) (s) :
    GroupTyped m.catalog m.defs (m.deps.members i) r s ↔ GroupTyped m.catalog m.defs (m.deps.members i) t s := by
  apply and_congr_left'
  apply forall_congr'
  intro k
  apply forall_congr'
  intro mem
  apply Term.uses
  intro j call
  funext l a b
  unfold localUse
  by_cases localCall : j ∈ m.deps.members i
  · simp only [localCall,↓reduceIte]
  · have c : (⟨k,j,.any,.any⟩ : Scc.Call) ∈ m.deps.calls :=
      List.mem_flatMap.mpr ⟨k,((m.deps.members_exact i k).mp mem).1,
        List.mem_map.mpr ⟨j,call,rfl⟩⟩
    simp only [localCall,↓reduceIte,agree j (ready _ c mem localCall)]

end Module

theorem append_groups (ds d u gs xs) :
    interface ds d u (gs ++ xs) = interface ds d (interface ds d u gs) xs ∧
    (Typable ds d u (gs ++ xs) ↔ Typable ds d u gs ∧ Typable ds d (interface ds d u gs) xs) := by
  induction gs generalizing u with
  | nil => simp [interface,Typable]
  | cons is rest ih =>
    simp only [List.cons_append,interface,Typable,(ih _).1,(ih _).2,and_assoc,and_self]

namespace Module
variable (m : Module)

/-- A declaration must type check even when no client uses it. Its
    offered pairs are exactly the instances of its whole component. -/
def Law (r : Rel) (i : Nat) :=
  let g := m.deps.members i
  (∃ s, GroupTyped m.catalog m.defs g r s) ∧
  ∀ k a b, r i k a b ↔ ∃ s, GroupTyped m.catalog m.defs g r s ∧
    matchesAt m.catalog (m.defs i) s k a b

def Solution (r : Rel) := ∀ i ∈ m.names, m.Law r i

def Supports (i : Nat) (k : Kind) (a : Base) (r : Row) :=
  m.Closed ∧ i ∈ m.names ∧ ∃ rel, m.Solution rel ∧ rel i k (atom a) r

def known (cs : Cache) := interface m.catalog m.defs (view m.catalog empty) (ids cs).reverse
def validCache (cs : Cache) := Typable m.catalog m.defs (view m.catalog empty) (ids cs).reverse

theorem local_law {cs i} (ready : m.deps.Available cs i)
    {r : Rel} (agree : ∀ j, (fetch cs j).isSome = true → r j = m.known cs j)
    {j} (mem : j ∈ m.deps.members i) :
    m.Law r j ↔ (∃ s, GroupTyped m.catalog m.defs (m.deps.members i) (m.known cs) s) ∧
      r j = extend m.catalog m.defs (m.deps.members i) (m.known cs) j := by
  unfold Law
  rw [Scc.Program.same_members mem]
  simp only [m.group_uses ready agree]
  apply and_congr_right'
  constructor
  · intro h
    funext l a b
    rw [extend,ite_eq_left mem]
    exact propext (h l a b)
  · intro h l a b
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

theorem installed {cs} (built : m.deps.Built cs) (r : Rel) :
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
    have eq : m.known next = extend m.catalog m.defs g (m.known cs) := by
      unfold known
      rw [show ids next = g :: ids cs from rfl,List.reverse_cons,(append_groups ..).1]
      rfl
    have ok : m.validCache next ↔ m.validCache cs ∧
        ∃ s, GroupTyped m.catalog m.defs g (m.known cs) s := by
      unfold validCache
      rw [show ids next = g :: ids cs from rfl,List.reverse_cons,(append_groups ..).2]
      simp only [Typable,and_true]; rfl
    have old (j) (h : (fetch cs j).isSome = true) : m.known next j = m.known cs j := by
      rw [eq]
      funext l a b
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

theorem solution (ok : m.Closed) (r : Rel) :
    m.Solution r ↔ Typable m.catalog m.defs (view m.catalog empty) m.groups ∧
      ∀ i ∈ m.names, r i = interface m.catalog m.defs (view m.catalog empty) m.groups i := by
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

theorem supports_iff {i} (ok : m.Closed) (mem : i ∈ m.names) (k a r) :
    m.Supports i k a r ↔ Typable m.catalog m.defs (view m.catalog empty) m.groups ∧
      interface m.catalog m.defs (view m.catalog empty) m.groups i k (atom a) r := by
  constructor
  · rintro ⟨_,_,rel,h,call⟩
    obtain ⟨valid,agree⟩ := (m.solution ok rel).mp h
    rw [agree i mem] at call
    exact ⟨valid,call⟩
  · rintro ⟨valid,call⟩
    exact ⟨ok,mem,_,(m.solution ok _).mpr ⟨valid,fun _ _ => rfl⟩,call⟩


end Module
end Fresh.Interval.UnionFlow.Returns
