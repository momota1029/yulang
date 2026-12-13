import Fresh.UnionOpenSpine
import Fresh.UnionFatal

/-! Discharge an invariant list center when all its uses are scalar
    Index reads. Keep all elements in evaluation order, including unused
    and repeated ones. Reads of an alias refer to the same locals. -/
namespace Fresh.Interval.UnionFlow.ListSpan
open OpenFlow.Builder

variable {α : Type}

def source (x : Ty α) : Element α → Ty α
  | .input _ => x
  | .fixed _ a => fun k => k = a

def Layout (t : Env α) (x : Ty α) : Nat → List (Element α) → Prop
  | _,[] => True
  | i,e::es => t i = source x e ∧ Layout t x (i+1) es

theorem layout_exact {t : Env α} {x i es} (built : Layout t x i es) (y : Ty α) :
    (∀ j ∈ (ListSpan.mk i es.length).slots, Sub (t j) y) ↔ Provides es x y := by
  induction es generalizing i with
  | nil => simp [slots,Provides]
  | cons e es ih =>
    obtain ⟨eq,rest⟩ := built
    have tail := ih rest
    simp only [slots] at tail
    simp only [slots,List.length_cons,List.range',List.forall_mem_cons,tail,eq]
    cases e <;> simp [source,Sub,Provides]

/-- All reads can be checked independently exactly when a *single*
    invariant element argument satisfies the complete list spine and
    every use. This projection is for reads without pending casts. -/
theorem shared_reads {t : Env α} {x i es} (built : Layout t x i es) (c ns) (us : List (Ty α)) :
    let r := ListSpan.mk i es.length
    r.slots ⊆ ns ∧ (∀ u ∈ us, r.Fits ns t u) ↔
      r.slots ⊆ ns ∧ ∃ s : Env α, Spine c s x es (s c) ∧ ∀ u ∈ us, Sub (s c) u := by
  dsimp only
  apply and_congr_right
  intro visible
  simp only [spine_exact,true_and,← OpenFlow.Builder.principal]
  constructor
  · intro h
    refine ⟨fun _ => (summarize es).lower x,fun _ => id,?_⟩
    intro u mem
    exact (OpenFlow.Builder.principal ..).mpr ((layout_exact built u).mp
      (fun j m => (h u mem j m).2))
  · rintro ⟨s,lo,uses⟩ u m j v
    have provides := (OpenFlow.Builder.principal ..).mp lo
    exact ⟨visible v,fun k h => uses u m k ((layout_exact built _).mpr provides j v k h)⟩

def allocate (i : Nat) (body : Expr) : List Expr → Expr
  | [] => body
  | e::es => .bind i e (allocate (i+1) body es)

/-- A reference interpreter retaining the whole list. New elements can
    read earlier slots. Failure bypasses the rest of the construction. -/
def materialize (f : Runner) (s : Store) (i : Nat) : List Expr →
    (Store → List Value → Outcome) → Outcome
  | [],k => k s []
  | e::es,k => (eval f s e).bind fun v =>
    materialize f (put s i v) (i+1) es fun m vs => k m (v::vs)

theorem allocation (f s i es body k)
    (finish : ∀ m : Store, (∀ j < i, m j = s j) →
      eval f m body = k m ((ListSpan.mk i es.length).slots.map m)) :
    eval f s (allocate i body es) = materialize f s i es k := by
  induction es generalizing i s k with
  | nil => exact finish s (fun _ _ => rfl)
  | cons e es ih =>
    rw [allocate,eval,materialize]
    apply congrArg (Outcome.bind _)
    funext v
    apply ih
    intro m old
    have kept : ∀ j < i, m j = s j := by
      intro j lt
      rw [old j (by omega)]
      simp [put,Nat.ne_of_lt lt]
    have head : m i = v := by rw [old i (by omega)]; simp [put]
    simp only [finish m kept,slots,List.length_cons,List.range',List.map_cons,head]

def reference (xs : List Value) : Value → Outcome
  | .num i => match Yulang.NominalListViews.integerIndex xs i with
    | some v => .ok v
    | none => .abort ("index " ++ toString i ++ " out of bounds for length " ++ toString xs.length)
  | _ => .stuck

theorem read_equiv (r : ListSpan) (s) : r.read s = reference (r.slots.map s) := by
  funext v
  cases v <;> simp [reference,read,get_exact,message,slots]
  rename_i i
  cases Yulang.NominalListViews.integerIndex (List.map s (List.range' r.start r.count)) i <;> rfl

theorem indexed_code (f s i es x arg k stack) :
    let r := ListSpan.mk i es.length
    exec f s (emit (allocate i (.index x r arg) es) k) stack =
      (materialize f s i es fun m vs => (eval f m arg).bind (reference vs)).bind
        fun v => exec f s k (v::stack) := by
  dsimp only
  rw [emitted]
  apply congrArg (fun z : Outcome => z.bind fun v => exec f s k (v::stack))
  apply allocation
  intro m _
  rw [eval,read_equiv]

theorem observed {n} (r : ListSpan) (s i) :
    observe (n := n) (r.read s (.num i)) =
      some (Fresh.Effect.Fatal.index (r.message i) (r.slots.map s) i) := by
  rw [read,get_exact,Fresh.Effect.Fatal.index]
  cases Yulang.NominalListViews.integerIndex (r.slots.map s) i <;> rfl

end Fresh.Interval.UnionFlow.ListSpan
