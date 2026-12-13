import Fresh.IntervalComponentOrder
import Fresh.UnionCode

/-! Recover the components from the calls of the resolved expressions.
    Reuse the component scheduler, erasing the formula payloads before
    running it. No union type is converted to a nominal type. -/
namespace Fresh.Interval.UnionFlow
open Scc (Cache fetch)

def Expr.targets : Expr → List Nat
  | .lit .. | .action .. | .read _ => []
  | .bind _ a b | .binary _ _ a b => a.targets ++ b.targets
  | .branch _ c a b => c.targets ++ a.targets ++ b.targets
  | .call _ f a => f :: a.targets
  | .cover _ us a => us.map ArmUse.target ++ a.targets
  | .index _ _ a | .ascribe _ _ a | .display _ a | .abort _ a => a.targets

theorem uses {r t : Accept} (s ns) (e : Expr)
    (agree : ∀ j ∈ e.targets, r j = t j) :
    Typed r s ns e ↔ Typed t s ns e := by
  induction e generalizing ns with
  | lit | action | read => rfl
  | call _ f a ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp agree
    rw [Typed,Typed,h,ih ns rest]
  | bind _ _ _ ia ib | binary _ _ _ _ ia ib =>
    obtain ⟨l,h⟩ := List.forall_mem_append.mp agree
    rw [Typed,Typed,ia _ l,ib _ h]
  | branch _ _ _ _ ic ia ib =>
    obtain ⟨ca,h⟩ := List.forall_mem_append.mp agree
    obtain ⟨c,l⟩ := List.forall_mem_append.mp ca
    rw [Typed,Typed,ic _ c,ia _ l,ib _ h]
  | cover x us a ih =>
    obtain ⟨h,m⟩ := List.forall_mem_append.mp agree
    rw [Typed,Typed,ih ns m]
    apply and_congr_right'
    apply and_congr_right'
    exact forall_congr' fun u => forall_congr' fun mem => by
      rw [ArmUse.Check,ArmUse.Check,h _ (List.mem_map_of_mem mem)]
  | index _ _ _ ih | ascribe _ _ _ ih | display _ _ ih | abort _ _ ih => rw [Typed,Typed,ih _ agree]

/-- Only the list of ids is needed to compute the next cache hit. -/
def arrange (p : Scc.Program) : List Nat → Groups → Groups
  | [], seen => seen
  | i :: rest, seen =>
    if seen.any (fun ids => decide (i ∈ ids)) then arrange p rest seen
    else arrange p rest (p.members i :: seen)

def ids (cs : Cache) := cs.map Scc.Frame.ids

theorem cached (cs : Cache) (i) :
    (ids cs).any (fun xs => decide (i ∈ xs)) = (fetch cs i).isSome := by
  induction cs with
  | nil => rfl
  | cons f rest ih =>
    by_cases h : i ∈ f.ids <;> simp [fetch,h,ids] at ih ⊢
    exact ih

theorem arrange_eq (p : Scc.Program) (xs cs) :
    arrange p xs (ids cs) = ids (p.run xs cs) := by
  induction xs generalizing cs with
  | nil => rfl
  | cons i rest ih =>
    rw [arrange,cached,Scc.Program.run]
    split
    · exact ih cs
    · exact ih (p.frame i cs :: cs)

structure Module where
  names : List Nat
  defs : Defs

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
    {r t : Accept} (agree : ∀ j, (fetch cs j).isSome = true → r j = t j) (s) :
    GroupTyped m.defs (m.deps.members i) r s ↔ GroupTyped m.defs (m.deps.members i) t s := by
  apply forall_congr'
  intro k
  apply forall_congr'
  intro mem
  apply uses
  intro j call
  unfold localUse
  by_cases localCall : j ∈ m.deps.members i
  · simp only [localCall,↓reduceIte]
  · have c : (⟨k,j,.any,.any⟩ : Scc.Call) ∈ m.deps.calls :=
      List.mem_flatMap.mpr ⟨k,((m.deps.members_exact i k).mp mem).1,
        List.mem_map.mpr ⟨j,call,rfl⟩⟩
    simp only [localCall,↓reduceIte,agree j (ready _ c mem localCall)]

end Module
end Fresh.Interval.UnionFlow
