import Fresh.UnionExpr

/-! Components are listed dependency first. The semantic interface
    quantifies over implementations of the source type rules, without
    mentioning generated edges, projected schemes or solver choices. -/
namespace Fresh.Interval.UnionFlow

structure Def where
  param : Nat
  body : Expr

abbrev Defs := Nat → Def
abbrev Bank := Nat → Option (Scheme Base)
abbrev Groups := List (List Nat)

def localUse (d : Defs) (ids : List Nat) (prev : Accept) (s : Env Base) : Accept :=
  fun f a b => if f ∈ ids then Sub a (s (d f).param) ∧ Sub (s (d f).body.slot) b else prev f a b

def GroupTyped (d : Defs) (ids : List Nat) (prev : Accept) (s : Env Base) :=
  ∀ i ∈ ids, Typed (localUse d ids prev s) s [(d i).param] (d i).body

def extend (d : Defs) (ids : List Nat) (prev : Accept) : Accept :=
  fun f a b => if f ∈ ids then ∃ s, GroupTyped d ids prev s ∧
    Sub a (s (d f).param) ∧ Sub (s (d f).body.slot) b else prev f a b

def Typable (d : Defs) (prev : Accept) : Groups → Prop
  | [] => True
  | ids :: rest => (∃ s, GroupTyped d ids prev s) ∧ Typable d (extend d ids prev) rest

def interface (d : Defs) (prev : Accept) : Groups → Accept
  | [] => prev
  | ids :: rest => interface d (extend d ids prev) rest

def read (prev : Bank) : Accept :=
  fun i a b => ∃ q, prev i = some q ∧ q.Offers a b

def resolve (d : Defs) (ids : List Nat) (prev : Bank) : Table :=
  fun i => if i ∈ ids then .localFn (d i).param (d i).body.slot
    else ((prev i).map Target.imported).getD .missing

def collect (d : Defs) (t : Table) : List Nat → Graph
  | [] => {}
  | i :: is => generate t [(d i).param] (d i).body (collect d t is)

def system (d ids prev) := collect d (resolve d ids prev) ids

def checkGroup (d : Defs) (prev : Bank) (ids : List Nat) : Option Bank × Nat :=
  let g := system d ids prev
  let b := batch atoms g (ids.map fun i => (d i).param)
  let result := if b.check g then
      some fun i => if i ∈ ids then some (b.scheme (d i).param (d i).body.slot) else prev i
    else none
  (result,b.pops)

def inferGroup (d : Defs) (prev : Bank) (ids : List Nat) : Option Bank :=
  (checkGroup d prev ids).1

def infer (d : Defs) (prev : Bank) : Groups → Option Bank
  | [] => some prev
  | ids :: rest => (inferGroup d prev ids).bind fun next => infer d next rest

theorem resolve_exact (d ids prev s) :
    accepts (resolve d ids prev) s = localUse d ids (read prev) s := by
  funext i a b
  apply propext
  unfold accepts resolve localUse read
  by_cases h : i ∈ ids
  · simp only [h,↓reduceIte]
  · cases prev i <;> simp [h]

theorem collect_exact (d t is s) :
    Models (collect d t is) s ↔
      ∀ i ∈ is, Typed (accepts t s) s [(d i).param] (d i).body := by
  induction is with
  | nil => simp [collect,models]
  | cons i is ih => rw [collect,generate_exact,ih,List.forall_mem_cons]

theorem group_exact (d ids prev s) :
    Models (system d ids prev) s ↔ GroupTyped d ids (read prev) s := by
  rw [system,collect_exact,resolve_exact]; rfl

theorem group_valid (d prev ids) :
    (∃ b, inferGroup d prev ids = some b) ↔ ∃ s, GroupTyped d ids (read prev) s := by
  simp only [inferGroup,checkGroup,check_exact all,← group_exact,← accepted]
  split
  next h => exact iff_of_true ⟨_,rfl⟩ h
  next h => exact iff_of_false (by rintro ⟨_,e⟩; contradiction) h

theorem projected {d prev ids b} (ok : inferGroup d prev ids = some b) :
    read b = extend d ids (read prev) := by
  simp only [inferGroup,checkGroup,check_exact all] at ok
  split at ok
  next valid =>
    cases ok
    funext i a out
    apply propext
    rw [extend]
    split
    next mem =>
      have h := scheme_exact all (system d ids prev) (ids.map fun j => (d j).param)
        (d i).param (d i).body.slot (List.mem_map.mpr ⟨i,mem,rfl⟩)
      simp only [read,ite_eq_left mem,h,Option.some.injEq,exists_eq_left',principal valid,
        Instance,group_exact]
    next miss => simp only [read,ite_eq_right miss]
  contradiction

theorem infer_exact (d prev groups) :
    (∃ b, infer d prev groups = some b) ↔ Typable d (read prev) groups := by
  induction groups generalizing prev with
  | nil => simp [infer,Typable]
  | cons ids rest ih =>
    rw [infer,Typable,← group_valid]
    cases h : inferGroup d prev ids with
    | none =>
      exact ⟨fun ⟨_,e⟩ => by contradiction,fun ⟨⟨_,e⟩,_⟩ => by contradiction⟩
    | some b =>
      rw [Option.bind_some,ih,projected h]
      exact ⟨fun x => ⟨⟨_,rfl⟩,x⟩,And.right⟩

theorem interface_exact {d prev groups b} (h : infer d prev groups = some b) :
    read b = interface d (read prev) groups := by
  induction groups generalizing prev with
  | nil => cases h; rfl
  | cons ids rest ih =>
    obtain ⟨x,ok,later⟩ := Option.bind_eq_some_iff.mp h
    rw [interface,ih later,projected ok]

def empty : Bank := fun _ => none

def enter (q : Scheme Base) (a : Base) : Option (Base → Bool) :=
  if q.upper a then some fun k => q.lower k || (q.copy && decide (k = a)) else none

def output (d : Defs) (gs : Groups) (i : Nat) (a : Base) : Option (Base → Bool) :=
  (infer d empty gs).bind fun b => (b i).bind fun q => enter q a

theorem entry_exact (q a r) :
    (∃ t, enter q a = some t ∧ ∀ k, t k = true → r k) ↔ q.Offers (atom a) r := by
  constructor
  · rintro ⟨t,e,h⟩
    unfold enter at e
    split at e
    next allowed =>
      cases e
      refine ⟨fun k m => ?_,fun k m => h k (by simp [m]),?_⟩
      · cases m; exact allowed
      · intro c k m
        cases m
        exact h a (by simp [c])
    contradiction
  · rintro ⟨hi,lo,copy⟩
    rw [enter,ite_eq_left (hi a rfl)]
    refine ⟨_,rfl,?_⟩
    intro k m
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at m
    rcases m with h | h
    · exact lo k h
    · exact copy h.1 k h.2

theorem result (d gs i a r) :
    (∃ t, output d gs i a = some t ∧ ∀ k, t k = true → r k) ↔
    Typable d (read empty) gs ∧ interface d (read empty) gs i (atom a) r := by
  rw [output,← infer_exact]
  cases h : infer d empty gs with
  | none =>
    exact ⟨fun ⟨_,e,_⟩ => by contradiction,fun ⟨⟨_,e⟩,_⟩ => by contradiction⟩
  | some b =>
    rw [← interface_exact h,Option.bind_some,and_iff_right (show ∃ c, some b = some c from ⟨_,rfl⟩)]
    unfold read
    cases e : b i with
    | none => exact ⟨fun ⟨_,bad,_⟩ => by contradiction,fun ⟨_,bad,_⟩ => by contradiction⟩
    | some q => rw [Option.bind_some,entry_exact]; simp only [Option.some.injEq,exists_eq_left']

theorem complete (d gs i a) :
    (∃ t, output d gs i a = some t) ↔
    Typable d (read empty) gs ∧ ∃ r, interface d (read empty) gs i (atom a) r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨ok,u⟩ := (result d gs i a (fun k => t k = true)).mp ⟨t,h,fun _ => id⟩
    exact ⟨ok,_,u⟩
  · rintro ⟨ok,r,h⟩
    obtain ⟨t,v,_⟩ := (result ..).mpr ⟨ok,h⟩
    exact ⟨t,v⟩

end Fresh.Interval.UnionFlow
