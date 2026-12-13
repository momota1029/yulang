import Fresh.UnionIndexBinding
import Fresh.WeakTargets

/-! §4.2, §4.7 and §6.5. After routing aliases, the actual argument of
    an invariant list is a single type. Resolve all point annotations
    before publishing any indexed results. This fragment has no implicit
    element conversions. The type of an element may itself be a union. -/
namespace Fresh.Interval.UnionFlow.ListSpan

variable {α T : Type}

/-- Each job denotes one computation, including a call returning [].
    A use of a generalized [] gets its own job. -/
def lower (r : ListSpan) (s : Env α) : Ty α := fun a => ∃ j ∈ r.slots, s j a

def publish (view : T → Ty α) (lo : Env α) (pins : Nat → Option T) : Env α :=
  fun i => ((pins i).map view).getD (lo i)

def Admits (view : T → Ty α) (lo : Env α) (ds : List (Nat × T))
    (reads : Nat → List (Ty α)) (s : Env α) :=
  (∀ i, Sub (lo i) (s i)) ∧
  (∀ i t, (i,t) ∈ ds → s i = view t) ∧
  ∀ i u, u ∈ reads i → Sub (s i) u

/-- When aliases agree, the table gives the least possible public
    types. Every other assignment contains them, including at jobs
    with no reads or with no elements. -/
theorem least {view : T → Ty α} {lo ds reads s pins}
    (ok : Fresh.Weak.Exact ds pins) (h : Admits view lo ds reads s) :
    ∀ i, Sub (publish view lo pins i) (s i) := by
  intro i
  unfold publish
  cases e : pins i with
  | none => exact h.1 i
  | some t => rw [h.2.1 i t ((ok i t).mp e)]; exact fun _ => id

private theorem table [DecidableEq T] {view : T → Ty α} (inj : Function.Injective view)
    {lo ds reads s} (h : Admits view lo ds reads s) :
    ∃ p, Fresh.Weak.targets ds = some p := by
  let first (i : Nat) := (ds.find? (fun d => decide (d.1 = i))).map Prod.snd
  have exactTable : Fresh.Weak.Exact ds first := by
    intro i t
    unfold first
    cases e : ds.find? (fun d => decide (d.1 = i)) with
    | none =>
      refine ⟨by intro v; contradiction, fun m => ?_⟩
      have := List.find?_eq_none.mp e (i,t) m
      simp at this
    | some p =>
      obtain ⟨j,v⟩ := p
      have eq := List.find?_some e
      change decide (j = i) = true at eq
      have eq := of_decide_eq_true eq
      subst j
      have mem := List.mem_of_find?_eq_some e
      simp only [Option.map_some,Option.some.injEq]
      exact ⟨fun eq => eq ▸ mem, fun m => inj ((h.2.1 i v mem).symm.trans (h.2.1 i t m))⟩
  obtain ⟨p,found,_⟩ := (Fresh.Weak.targets_exact ds first).mpr exactTable
  exact ⟨p,found⟩

/-- The check performed with the actual target solver. No solvability
    or agreement assumption on the demands, nor a finite alphabet. -/
theorem targets_iff [DecidableEq T] {view : T → Ty α} (inj : Function.Injective view)
    (lo ds reads) :
    (∃ p, Fresh.Weak.targets ds = some p ∧
      (∀ i, Sub (lo i) (publish view lo p.read i)) ∧
      ∀ i u, u ∈ reads i → Sub (publish view lo p.read i) u) ↔
    ∃ s, Admits view lo ds reads s := by
  constructor
  · rintro ⟨p,found,source,uses⟩
    have ok := (Fresh.Weak.targets_exact ds p.read).mp ⟨_,found,rfl⟩
    refine ⟨_,source,?_,uses⟩
    intro i t mem
    simp [publish,(ok i t).mpr mem]
  · rintro ⟨s,h⟩
    obtain ⟨p,found⟩ := table inj h
    have ok := (Fresh.Weak.targets_exact ds p.read).mp ⟨_,found,rfl⟩
    refine ⟨p,found,?_,fun i u m k b => h.2.2 i u m k (least ok h i k b)⟩
    intro i
    unfold publish
    cases e : p.read i with
    | none => exact fun _ => id
    | some t =>
      change Sub (lo i) (view t)
      rw [← h.2.1 i t ((ok i t).mp e)]
      exact h.1 i

def point (t : Option α) : Ty α := listed t.toList

theorem point_injective : Function.Injective (point (α := α)) := by
  intro x y eq
  have h (a) : a ∈ x.toList ↔ a ∈ y.toList := Iff.of_eq (congrFun eq a)
  cases x <;> cases y
  · rfl
  · rename_i b; have := h b; simp at this
  · rename_i a; have := h a; simp at this
  · rename_i a b; have := h a; simpa using this

/-- The local obligations after lowering. An annotated nonempty span
    publishes its element type at each binding. The empty case must
    publish at the read itself, since it has no bindings. -/
def Lowered (r : ListSpan) (s : Env α) (pin : Option (Ty α)) (us : List (Ty α)) :=
  match pin with
  | none => ∀ u ∈ us, ∀ j ∈ r.slots, Sub (s j) u
  | some t => ∃ v : Env α,
      (∀ j ∈ r.slots, Sub (s j) t ∧ Sub t (v j)) ∧
      ∀ u ∈ us, (∀ j ∈ r.slots, Sub (v j) u) ∧ (r.count = 0 → Sub t u)

theorem lowered_iff (r : ListSpan) (s : Env α) (p us) :
    r.Lowered s p us ↔
      Sub (r.lower s) (p.getD (r.lower s)) ∧ ∀ u ∈ us, Sub (p.getD (r.lower s)) u := by
  cases p with
  | none =>
    exact ⟨fun h => ⟨fun _ => id,fun u m k ⟨j,n,b⟩ => h u m j n k b⟩,
      fun h u m j n k b => h.2 u m k ⟨j,n,b⟩⟩
  | some t =>
    constructor
    · rintro ⟨v,binds,uses⟩
      refine ⟨fun k ⟨j,n,b⟩ => (binds j n).1 k b,?_⟩
      intro u m
      by_cases empty : r.count = 0
      · exact (uses u m).2 empty
      have mem : r.start ∈ r.slots := List.mem_range'_1.mpr ⟨Nat.le_refl _,by omega⟩
      exact fun k b => (uses u m).1 _ mem k ((binds _ mem).2 k b)
    · rintro ⟨lo,uses⟩
      exact ⟨fun _ => t,fun j m => ⟨fun k b => lo k ⟨j,m,b⟩,fun _ => id⟩,
        fun u m => ⟨fun _ _ => uses u m,fun _ => uses u m⟩⟩

def spanAt (b : Fresh.Weak.Bundle ListSpan T) (i : Nat) :=
  (b.jobs[i]?.map Prod.snd).getD ⟨0,0⟩

/-- A complete run over lexical aliases and demands. The element kinds
    of each construction are the types of its source slots before any
    annotation. Jobs without demands use the union of those types. -/
theorem file_iff [DecidableEq α] (f : Fresh.Weak.File ListSpan (Option α))
    (slots : Env α) (reads : Nat → List (Ty α)) :
    (∃ b p, f.resolve = some b ∧ Fresh.Weak.targets b.demands = some p ∧
      ∀ i, (spanAt b i).Lowered slots ((p.read i).map point) (reads i)) ↔
    ∃ b s, f.Routes b ∧
      Admits point (fun i => (spanAt b i).lower slots) b.demands reads s := by
  simp only [lowered_iff,forall_and]
  constructor
  · rintro ⟨b,p,hit,found,h⟩
    obtain ⟨s,ok⟩ := (targets_iff point_injective (fun i => (spanAt b i).lower slots)
      b.demands reads).mp ⟨p,found,h⟩
    exact ⟨b,s,(f.resolved b).mp hit,ok⟩
  · rintro ⟨b,s,routed,ok⟩
    obtain ⟨p,found,h⟩ := (targets_iff point_injective _ b.demands reads).mpr ⟨s,ok⟩
    exact ⟨b,p,(f.resolved b).mpr routed,found,h⟩

/-- Target propagation is independent of any particular shape of the
    slot expressions. Nonempty spans publish via their hidden bindings.
    An empty span has no such binding, so annotate its index instead. -/
def allocateAs (ks : List Base) (i : Nat) (body : Expr) : List Expr → Expr
  | [] => body
  | a::es => .bind i (.ascribe i ks a) (allocateAs ks (i+1) body es)

def indexedAs (ks : List Base) (i x y : Nat) (arg : Expr) (es : List Expr) : Expr :=
  let read := Expr.index x ⟨i,es.length⟩ arg
  allocateAs ks i (if es.isEmpty then .ascribe y ks read else read) es

def Checks (use : Accept) (s : Env Base) (ks : List Base) (body : Expr) :
    List Nat → Nat → List Expr → Prop
  | ns,_,[] => Typed use s ns body
  | ns,i,a::es => Typed use s ns a ∧ Sub (s a.slot) (admitted ks) ∧
    Sub (listed ks) (s i) ∧ Checks use s ks body (i::ns) (i+1) es

theorem allocation_iff (t s ks ns i es body g) :
    Models (generate t ns (allocateAs ks i body es) g) s ↔
      Checks (accepts t s) s ks body ns i es ∧ Models g s := by
  rw [generate_exact]
  apply and_congr_left'
  induction es generalizing ns i with
  | nil => rfl
  | cons a es ih =>
    simp only [allocateAs,Typed,Expr.slot,Checks,ih,and_assoc]
    simp [Sub]

def converted (ks : List Base) (i : Nat) : List Expr → List Expr
  | [] => []
  | a::es => .ascribe i ks a :: converted ks (i+1) es

theorem length_converted (ks i es) : (converted ks i es).length = es.length := by
  induction es generalizing i <;> simp [converted, *]

theorem allocation_cast (ks i es body) :
    allocateAs ks i body es = allocate i body (converted ks i es) := by
  induction es generalizing i <;> simp [allocateAs,allocate,converted, *]

theorem erased (ks i es body f s) (id : castTo ks = ⟨false,false⟩) :
    eval f s (allocateAs ks i body es) = eval f s (allocate i body es) := by
  induction es generalizing i s with
  | nil => rfl
  | cons a es ih =>
    simp only [allocateAs,allocate,eval,id,bind_assoc]
    apply congrArg (Outcome.bind _)
    funext v
    cases v <;> apply ih

theorem indexed_as_code (f s ks i es x y arg k stack) :
    exec f s (emit (indexedAs ks i x y arg es) k) stack =
      (materialize f s i (converted ks i es) fun m vs => (eval f m arg).bind (reference vs)).bind
        fun v => exec f s k (v::stack) := by
  rw [indexedAs,allocation_cast]
  cases es with
  | nil =>
    simp only [converted,List.isEmpty_nil,ite_true,allocate,materialize,emitted,eval,read_equiv]
    cases eval f s arg with
    | ok v =>
      cases v with
      | num n => cases n <;> rfl
      | _ => rfl
    | _ => rfl
  | cons a es =>
    have h := indexed_code f s i (converted ks i (a::es)) x arg k stack
    rw [length_converted] at h
    exact h

end Fresh.Interval.UnionFlow.ListSpan
