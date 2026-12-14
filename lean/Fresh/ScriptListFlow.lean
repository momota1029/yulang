import Fresh.ScriptCollect
import Fresh.ScriptClauseInference

/-! §4.7, §5.2 and §6.5. A list constructor supplies a shape witness.
    A recursive use or an unresolved addition can propagate such a
    witness, but does not produce one. List transfers and append share
    one invariant center. Individual elements contribute lower bounds. -/
namespace Fresh.Effect.ScriptRows.ListFlow
open Components Interval.UnionFlow
variable {α : Type} {n : Nat}

def links (g : Components.Graph) := g ++ reverse g

def heads (g : Components.Graph) (seeds : List Nat) := reach (links g) seeds

def Consistent (g : Components.Graph) (seeds : List Nat) (L : Nat → Prop) :=
  (∀ i ∈ seeds, L i) ∧ ∀ i j, (i,j) ∈ g → (L i ↔ L j)

theorem forced (g : Components.Graph) (seeds : List Nat) (i : Nat) :
    i ∈ heads g seeds ↔ ∀ L, Consistent g seeds L → L i := by
  constructor
  · intro h L ok
    obtain ⟨j,mem,r⟩ := (path ..).mp h
    clear h
    induction r with
    | refl => exact ok.1 j mem
    | next _ edge ih =>
      rcases List.mem_append.mp edge with e | e
      · exact (ok.2 _ _ e).mp ih
      obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp e
      cases eq
      exact (ok.2 a b m).mpr ih
  · intro all
    apply all (fun x => x ∈ heads g seeds)
    constructor
    · intro j m
      exact (path ..).mpr ⟨j,m,.refl⟩
    intro j k e
    have step {a b : Nat} (m : (a,b) ∈ links g) (h : a ∈ heads g seeds) :
        b ∈ heads g seeds := by
      obtain ⟨l,mem,r⟩ := (path ..).mp h
      exact (path ..).mpr ⟨l,mem,r.next m⟩
    exact ⟨step (List.mem_append_left _ e),
      step (List.mem_append_right _ (List.mem_map.mpr ⟨(j,k),e,rfl⟩))⟩

/-- Unifying the list skeleton does not turn each element into an
    equality. Only the centers are compared in both directions. -/
theorem invariant (g : Components.Graph) (c : Interval.UnionFlow.Env α) :
    (∀ e ∈ links g, Interval.UnionFlow.Sub (c e.1) (c e.2)) ↔
      ∀ e ∈ g, c e.1 = c e.2 := by
  constructor
  · intro h e m
    exact funext fun x => propext ⟨h _ (List.mem_append_left _ m) x,
      h _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,m,rfl⟩)) x⟩
  · intro h e m
    rcases List.mem_append.mp m with m | m
    · rw [h e m]
      exact fun _ => id
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
    change Interval.UnionFlow.Sub (c a.2) (c a.1)
    rw [h a mem]
    exact fun _ => id

variable (s : Collect.Ops)

/-- The normal and failure arms are list constructors. Both recursive
    operands read the function result. No caller supplies a type. -/
def equations : Components.Graph :=
  let t := Collect.table s
  t.join ++ [(t.result,2),(t.result,2)]

theorem append_forced : 2 ∈ heads (equations s) [1,3] := by
  apply (forced ..).mpr
  intro L h
  have v := h.1 1 (.head _)
  have out := (h.2 1 4 (by simp [equations,Collect.table,Clauses.Table.join])).mp v
  exact (h.2 4 2 (by simp [equations,Collect.table,Clauses.Table.join])).mp out

/-- Lower bounds alone are only half of the append constraints. -/
theorem append_bound (A B Q : α → Prop) :
    (Interval.UnionFlow.Sub A Q ∧ Interval.UnionFlow.Sub B Q) ↔
      Interval.UnionFlow.Sub (fun x => A x ∨ B x) Q := by
  exact ⟨fun h x m => m.elim (h.1 x) (h.2 x),
    fun h => ⟨fun x m => h x (.inl m),fun x m => h x (.inr m)⟩⟩

def Fits (lo hi c : α → Prop) :=
  Interval.UnionFlow.Sub lo c ∧ Interval.UnionFlow.Sub c hi

theorem append_interval (a b u v : α → Prop) :
    (∃ c, Fits a u c ∧ Fits b v c) ↔
      Interval.UnionFlow.Sub (fun x => a x ∨ b x) (fun x => u x ∧ v x) := by
  constructor
  · rintro ⟨c,⟨l,r⟩,⟨m,t⟩⟩ x hx
    have h := (append_bound ..).mp ⟨l,m⟩ x hx
    exact ⟨r x h,t x h⟩
  · intro h
    exact ⟨fun x => a x ∨ b x,⟨fun _ => Or.inl,fun x f => (h x f).1⟩,
      ⟨fun _ => Or.inr,fun x f => (h x f).2⟩⟩

theorem fixed_append (a b : α → Prop) :
    (∃ c, Fits a a c ∧ Fits b b c) ↔ a = b := by
  rw [append_interval]
  constructor
  · intro h
    exact funext fun x => propext ⟨fun f => (h x (.inl f)).2,fun f => (h x (.inr f)).1⟩
  · rintro rfl x h
    exact ⟨h.elim id id,h.elim id id⟩

def Elements (P Q : α → Prop) :=
  ∃ c : Interval.UnionFlow.Env α, Interval.UnionFlow.Sub P (c 1) ∧
    (∀ e ∈ links (equations s), Interval.UnionFlow.Sub (c e.1) (c e.2)) ∧ c 4 = Q

theorem projection (P Q : α → Prop) : Elements s P Q ↔ Interval.UnionFlow.Sub P Q := by
  constructor
  · rintro ⟨c,lower,flow,rfl⟩
    rw [← (invariant ..).mp flow (1,4) (by simp [equations,Collect.table,Clauses.Table.join])]
    exact lower
  · exact fun h => ⟨fun _ => Q,h,fun _ _ _ => id,rfl⟩

/-- Eliminate the recursive center equations together with the signed
    row constraints. The target is the chunk-based execution, including
    all responses to forwarded requests. -/
theorem execution (p : Permission) (input target : Row n)
    (P Q : α → Prop) (inhabited : ∃ a, P a) :
    ((∀ x, Collect.infer s p input x → target x) ∧ Elements s P Q) ↔
      ∀ t : Trace n α, t.Fits input P →
        (Collect.run s p t).Fits target (Collect.items Q) := by
  rw [projection,Collect.exact s p input P Q inhabited]
  rfl

/-- The input of [nd, 'r] need not use nd. The tail is uniquely
    determined by conservation outside the raw keys and their absence
    in the tail. Even another copy with the same key can be protected. -/
def Splits (input tail : Row n) : Prop :=
  (∀ x, tail x → input x) ∧
  (∀ x, input x → x = raw s.pick ∨ x = raw s.reject ∨ tail x) ∧
  ¬ tail (raw s.pick) ∧ ¬ tail (raw s.reject)

theorem unique_tail (same : s.reject.parent = s.pick.parent) (input tail : Row n) :
    Splits s input tail ↔ tail = Collect.infer s (.only [s.pick.parent]) input := by
  have filter (x : Mark n) : Collect.infer s (.only [s.pick.parent]) input x ↔
      input x ∧ x ≠ raw s.pick ∧ x ≠ raw s.reject := by
    simp [Collect.residual,Collect.passes,ne_eq,admit_raw,Permission.allows,same]
  constructor
  · rintro ⟨sub,cover,noPick,noReject⟩
    funext x
    apply propext
    rw [filter]
    constructor
    · exact fun h => ⟨sub x h,fun e => noPick (e ▸ h),fun e => noReject (e ▸ h)⟩
    · rintro ⟨h,a,b⟩
      exact ((cover x h).resolve_left a).resolve_left b
  · rintro rfl
    refine ⟨fun x h => ((filter x).mp h).1,?_,fun h => ((filter _).mp h).2.1 rfl,
      fun h => ((filter _).mp h).2.2 rfl⟩
    intro x h
    by_cases a : x = raw s.pick
    · exact .inl a
    by_cases b : x = raw s.reject
    · exact .inr (.inl b)
    exact .inr (.inr ((filter x).mpr ⟨h,a,b⟩))

theorem empty_tail (same : s.reject.parent = s.pick.parent) (input : Row n) :
    Collect.infer s (.only [s.pick.parent]) input = (fun _ => False) ↔
      ∀ x, input x → x = raw s.pick ∨ x = raw s.reject := by
  rw [eq_comm, ← unique_tail s same]
  simp [Splits]

end Fresh.Effect.ScriptRows.ListFlow
