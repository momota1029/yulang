import Fresh.UnionReturnTerm
import Fresh.RoleDemandGraph

/-! One batch per recursive component. Generalization uses a single
    witness for the whole return type, including unused parameters. -/
namespace Fresh.Interval.UnionFlow.Returns

structure Def where
  param : Nat
  body : Term

structure Defs where
  get : Nat → Def
  demands : RoleDemand.Scope := {}

instance : CoeFun Defs (fun _ => Nat → Def) := ⟨Defs.get⟩

abbrev Bank := Nat → Option (Kind × (Nat → Scheme Base))

def matchesAt (ds : Catalog) (d : Def) (s : Env Base) (k : Kind) (a : Ty Base) (r : Row) :=
  d.body.place.kind = k ∧ Sub a (s d.param) ∧
  ∀ j ∈ ports ds k, Sub (d.body.place.row s j) (r j)

def localUse (ds : Catalog) (d : Defs) (ids : List Nat) (prev : Rel) (s : Env Base) : Rel :=
  fun i k a r => if i ∈ ids then matchesAt ds (d i) s k a r else prev i k a r

def GroupTyped (ds : Catalog) (d : Defs) (ids : List Nat) (prev : Rel) (s : Env Base) :=
  (∀ i ∈ ids, (d i).body.Check ds (localUse ds d ids prev s) s [.scalar (d i).param]) ∧
    d.demands.Holds ids s

def extend (ds : Catalog) (d : Defs) (ids : List Nat) (prev : Rel) : Rel :=
  fun i k a r => if i ∈ ids then
    ∃ s, GroupTyped ds d ids prev s ∧ matchesAt ds (d i) s k a r
  else prev i k a r

def Typable (ds : Catalog) (d : Defs) (prev : Rel) : Groups → Prop
  | [] => True
  | ids :: rest => (∃ s, GroupTyped ds d ids prev s) ∧ Typable ds d (extend ds d ids prev) rest

def interface (ds : Catalog) (d : Defs) (prev : Rel) : Groups → Rel
  | [] => prev
  | ids :: rest => interface ds d (extend ds d ids prev) rest

def view (ds : Catalog) (b : Bank) : Rel := fun i k a r =>
  ∃ qs, b i = some (k,qs) ∧ ∀ j ∈ ports ds k, (qs j).Offers a (r j)

def resolve (d : Defs) (ids : List Nat) (prev : Bank) : Tables :=
  fun k j i => if i ∈ ids then
    if (d i).body.place.kind = k then .localFn (d i).param ((d i).body.place.atPort j)
    else .missing
  else match prev i with
    | some (l,qs) => if l = k then .imported (qs j) else .missing
    | none => .missing

def collect (ds : Catalog) (d : Defs) (t : Tables) : List Nat → Graph
  | [] => {}
  | i :: is => (d i).body.gen ds t [.scalar (d i).param] (collect ds d t is)

def system (ds : Catalog) (d : Defs) (ids prev) :=
  d.demands.attach ids (collect ds d (resolve d ids prev) ids)

def checkGroup (ds : Catalog) (d : Defs) (prev : Bank) (ids : List Nat) : Option Bank × Nat :=
  let g := system ds d ids prev
  let b := batch atoms g (ids.map fun i => (d i).param)
  let result := if b.check g then
      some fun i => if i ∈ ids then some ((d i).body.place.kind,
        fun j => b.scheme (d i).param ((d i).body.place.atPort j)) else prev i
    else none
  (result,b.pops)

def inferGroup (ds d prev ids) := (checkGroup ds d prev ids).1

def infer (ds : Catalog) (d : Defs) (prev : Bank) : Groups → Option Bank
  | [] => some prev
  | ids :: rest => (inferGroup ds d prev ids).bind fun next => infer ds d next rest

theorem work (ds d prev ids) :
    let g := system ds d ids prev
    (checkGroup ds d prev ids).2 ≤
      atoms.length * (g.seeds.length + g.bans.length + 2 * g.edges.length) +
      ids.length * (1 + g.edges.length) := by
  have h := cost atoms (system ds d ids prev) (ids.map fun i => (d i).param)
  rw [List.length_map] at h
  exact h

/-- Account for the additional work of propagating all merged role
    equations, including inherited inputs. The original graph excludes
    those equations. The cost of finding the partition is separate. -/
theorem role_work (ds d prev ids) :
    let g := collect ds d (resolve d ids prev) ids
    let edges := g.edges.length + d.demands.size ids
    (checkGroup ds d prev ids).2 ≤
      atoms.length * (g.seeds.length + g.bans.length + 2 * edges) + ids.length * (1 + edges) := by
  refine Nat.le_trans (work ds d prev ids) ?_
  have limit := d.demands.graph_bound ids
  simp only [system,RoleDemand.Scope.attach,List.length_append]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  · apply Nat.mul_le_mul_left
    omega

theorem resolve_exact (ds d ids prev s) :
    call ds (hooks (resolve d ids prev) s) = localUse ds d ids (view ds prev) s := by
  funext i k a r
  apply propext
  have z := zero_mem ds k
  unfold call hooks accepts resolve localUse view matchesAt
  by_cases h : i ∈ ids
  · by_cases e : (d i).body.place.kind = k
    · simp only [h,e,↓reduceIte,true_and,Place.row]
      exact ⟨fun f => ⟨(f 0 z).1,fun j m => (f j m).2⟩,fun f j m => ⟨f.1,f.2 j m⟩⟩
    · simp only [h,e,↓reduceIte,false_and]
      exact ⟨fun f => f 0 z,False.elim⟩
  · cases prev i with
    | none =>
      simp only [h,↓reduceIte,reduceCtorEq,false_and,exists_false]
      exact ⟨fun f => f 0 z,False.elim⟩
    | some p =>
      obtain ⟨l,qs⟩ := p
      by_cases e : l = k
      · simp [h,e]
      · simp only [h,e,↓reduceIte,Option.some.injEq,Prod.mk.injEq,false_and,exists_false]
        exact ⟨fun f => f 0 z,False.elim⟩

theorem collect_exact (ds d t is s) :
    Models (collect ds d t is) s ↔
      ∀ i ∈ is, (d i).body.Check ds (call ds (hooks t s)) s [.scalar (d i).param] := by
  induction is with
  | nil => simp [collect,models]
  | cons i is ih => rw [collect,Term.gen_eq,ih,List.forall_mem_cons]

theorem group_exact (ds d ids prev s) :
    Models (system ds d ids prev) s ↔ GroupTyped ds d ids (view ds prev) s := by
  rw [system,RoleDemand.Scope.attach_exact,collect_exact,resolve_exact]; rfl

theorem group_valid (ds d prev ids) :
    (∃ b, inferGroup ds d prev ids = some b) ↔ ∃ s, GroupTyped ds d ids (view ds prev) s := by
  simp only [inferGroup,checkGroup,check_exact all,← group_exact,← accepted]
  split
  next h => exact iff_of_true ⟨_,rfl⟩ h
  next h => exact iff_of_false (by rintro ⟨_,e⟩; contradiction) h

theorem projected {ds d prev ids b} (ok : inferGroup ds d prev ids = some b) :
    view ds b = extend ds d ids (view ds prev) := by
  simp only [inferGroup,checkGroup,check_exact all] at ok
  split at ok
  next valid =>
    cases ok
    funext i k a r
    apply propext
    by_cases mem : i ∈ ids
    · have h (j) := scheme_exact all (system ds d ids prev) (ids.map fun n => (d n).param)
        (d i).param ((d i).body.place.atPort j) (List.mem_map.mpr ⟨i,mem,rfl⟩)
      by_cases eq : (d i).body.place.kind = k
      · simp only [extend,view,matchesAt,mem,↓reduceIte,Option.some.injEq,Prod.mk.injEq,
          eq,true_and,exists_eq_left',h,simultaneous valid _ (d i).body.place.atPort
            (zero_mem ds k),group_exact,Place.row]
      · rw [extend,ite_eq_left mem]
        constructor
        · rintro ⟨qs,h',_⟩
          simp only [ite_eq_left mem] at h'
          exact False.elim (eq (congrArg Prod.fst (Option.some.inj h')))
        · rintro ⟨_,_,bad,_⟩
          exact False.elim (eq bad)
    · simp only [extend,view,ite_eq_right mem]
  contradiction

theorem infer_exact (ds d prev groups) :
    (∃ b, infer ds d prev groups = some b) ↔ Typable ds d (view ds prev) groups := by
  induction groups generalizing prev with
  | nil => simp [infer,Typable]
  | cons ids rest ih =>
    rw [infer,Typable,← group_valid]
    cases h : inferGroup ds d prev ids with
    | none =>
      exact ⟨fun ⟨_,e⟩ => by contradiction,fun ⟨⟨_,e⟩,_⟩ => by contradiction⟩
    | some b =>
      rw [Option.bind_some,ih,projected h]
      exact ⟨fun x => ⟨⟨_,rfl⟩,x⟩,And.right⟩

theorem interface_exact {ds d prev groups b} (h : infer ds d prev groups = some b) :
    view ds b = interface ds d (view ds prev) groups := by
  induction groups generalizing prev with
  | nil => cases h; rfl
  | cons ids rest ih =>
    obtain ⟨x,ok,later⟩ := Option.bind_eq_some_iff.mp h
    rw [interface,ih later,projected ok]

def empty : Bank := fun _ => none

end Fresh.Interval.UnionFlow.Returns
