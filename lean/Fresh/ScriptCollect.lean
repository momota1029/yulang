import Fresh.ScriptRowClauses
import Fresh.ScriptList

/-! §5.2, §5.5, §5.8. The two resumptions in a depth-first collector
    are shallow. Each recursive call reinstalls the same handler.
    Keep the argument and result of this recursion at distinct ports. -/
namespace Fresh.Effect.ScriptRows.Collect
open Clauses
variable {n : Nat} {α : Type}

structure Ops where
  pick : Key
  reject : Key
  distinct : pick ≠ reject

variable (s : Ops) (p : Permission) (input : Row n)

/-- Ports 0 and 4 belong to the recursive function. Port 1 returns
    a singleton, 2 appends both results, and 3 returns the empty list.
    The raw continuations return at 5 and 6. -/
def table : Table :=
  ⟨0,1,[⟨s.pick,.total,none,2,[5,6]⟩,⟨s.reject,.total,none,3,[]⟩],4⟩

def graph : Filtered :=
  ⟨[(0,.formal 0)], (table s).compile ++ [⟨5,0,[]⟩,⟨6,0,[]⟩,⟨4,2,[]⟩]⟩

/-- Each use can supply a different, possibly infinite, signed row.
    The graph summary is finite and independent of this choice. -/
def infer : Row n := fun x =>
  ∃ pair ∈ (graph s).summary (fun _ => p) 4,
    input x ∧ ∀ k ∈ pair.2, x ≠ raw k

def passes (x : Mark n) :=
  admit p x ≠ raw s.pick ∧ admit p x ≠ raw s.reject

theorem residual (x : Mark n) : infer s p input x ↔ input x ∧ passes s p x := by
  unfold infer
  rw [(graph s).summary_exact (fun _ => p) (fun _ => input)]
  constructor
  · intro all
    let source : Row (n+1) := fun y => ∃ z, input z ∧ admit p z = y
    let kept : Row (n+1) := fun y => ∃ z, input z ∧ passes s p z ∧ admit p z = y
    let r : Nat → Row (n+1) := fun i =>
      if i = 0 ∨ i = 5 ∨ i = 6 then source else kept
    have model : (graph s).Admissible (fun _ => p) (fun _ => input) r := by
      constructor
      · intro i a m z h
        simp [graph] at m
        obtain ⟨rfl,rfl⟩ := m
        exact ⟨z,h,rfl⟩
      · change ∀ e ∈ (table s).compile ++ _, OpenRecord.Copies r e
        rw [List.forall_mem_append,compiled]
        simp [Table.Holds,table,Pass,Pattern.covers,OpenRecord.Copies,Edge.forwards,r]
        rintro _ ⟨z,h,rfl⟩ a b
        exact ⟨z,h,⟨a,b⟩,rfl⟩
    obtain ⟨_,⟨z,h,no,rfl⟩,eq⟩ := all r model
    rw [release_admit] at eq
    exact eq ▸ And.intro h no
  · rintro ⟨h,no⟩ r ⟨seed,edges⟩
    have valid : (table s).Holds r := (compiled ..).mp fun e m =>
      edges e (List.mem_append_left _ m)
    refine ⟨_,valid.1 _ (seed 0 (.formal 0) (.head _) x h) ?_,release_admit p x⟩
    simpa [table,Pass,Pattern.covers,passes] using no

theorem shielded (x : Mark n) (hidden : p.allows x.key = false) :
    infer s p input x ↔ input x := by
  have miss (k : Key) : admit p x ≠ raw k := by
    intro h
    obtain ⟨rfl,ok⟩ := (admit_raw ..).mp h
    simp [raw,origin,ok] at hidden
  rw [residual]
  exact ⟨And.left, fun h => ⟨h,miss _,miss _⟩⟩

def search (n : Nat) : Logic.Search n :=
  ⟨raw s.pick,raw s.reject, fun h => s.distinct (congrArg Mark.key h)⟩

def moveMarks {m : Nat} {β : Type} (f : Mark n → Mark m) : Trace n β → Trace m β
  | .ret v => .ret v
  | .ask o x k => .ask (f o) x (fun i => moveMarks f (k i))

/-- Evaluate with the chunked list implementation. Remove only the
    coordinate allocated at this boundary when forwarding a request. -/
def run (t : Trace n α) : Trace n (List α) :=
  moveMarks release ((ScriptList.collect (search s (n+1)) (moveMarks (admit p) t)).bind
    (fun b => .ret (ScriptList.read b)))

def items (P : α → Prop) (xs : List α) := ∀ v ∈ xs, P v

private theorem append {a b : Trace (n+1) (List α)} {row : Row n} {P : α → Prop}
    (ha : (moveMarks release a).Fits row (items P))
    (hb : (moveMarks release b).Fits row (items P)) :
    (moveMarks release (Logic.append a (fun _ => b))).Fits row (items P) := by
  induction a with
  | ret l =>
    induction b with
    | ret r =>
      change items P (l ++ r)
      exact List.forall_mem_append.mpr ⟨ha,hb⟩
    | ask o x k ih => exact ⟨hb.1,fun i => ih i (hb.2 i)⟩
  | ask o x k ih => exact ⟨ha.1,fun i => ih i (ha.2 i)⟩

/-- When the argument itself is a computation, a shallow resumption
    runs its remaining effects before the consumer. No assumption about
    the consumer's internal requests is needed. -/
theorem bind_exact {β : Type} (f : β → Trace n α) (P : β → Prop) (Q : α → Prop)
    (inhabited : ∃ b, P b) (target : Row n) :
    (∀ t : Trace n β, t.Fits input P → (run s p (t.bind f)).Fits target (items Q)) ↔
      (∀ x, infer s p input x → target x) ∧
      (∀ b, P b → (run s p (f b)).Fits target (items Q)) := by
  constructor
  · intro all
    refine ⟨?_,fun b hb => all (.ret b) hb⟩
    intro x hx
    obtain ⟨mem,miss,fail⟩ := (residual ..).mp hx
    obtain ⟨b,ok⟩ := inhabited
    have witness := all (.ask x 0 (fun _ => .ret b)) ⟨mem,fun _ => ok⟩
    simp only [Trace.bind,run,ScriptList.all_paths,moveMarks,Logic.collect,search,
      miss,fail,ite_false,release_admit,Trace.Fits] at witness
    exact witness.1
  · rintro ⟨row,leaf⟩ t typed
    simp only [run,ScriptList.all_paths] at leaf ⊢
    induction t with
    | ret b => exact leaf b typed
    | ask o x k ih =>
      rw [Trace.bind,moveMarks,Logic.collect]
      split
      · exact append (ih 0 (typed.2 0)) (ih 1 (typed.2 1))
      split
      · simp [moveMarks,Trace.Fits,items]
      · rename_i miss fail
        rw [moveMarks,release_admit]
        exact ⟨row _ ((residual ..).mpr ⟨typed.1,miss,fail⟩),fun i => ih i (typed.2 i)⟩

/-- The returned elements and the inferred residual are simultaneously
    sound. Both resumptions run under a fresh copy of the handler. -/
theorem sound {P : α → Prop} {t : Trace n α} (h : t.Fits input P) :
    (run s p t).Fits (infer s p input) (items P) := by
  rw [run,ScriptList.all_paths]
  induction t with
  | ret v => simpa [moveMarks,Logic.collect,Trace.Fits,items] using h
  | ask o x k ih =>
    rw [moveMarks,Logic.collect]
    split
    · exact append (ih 0 (h.2 0)) (ih 1 (h.2 1))
    split
    · simp [moveMarks,Trace.Fits,items]
    · rename_i miss fail
      rw [moveMarks,release_admit]
      exact ⟨(residual ..).mpr ⟨h.1,miss,fail⟩,fun i => ih i (h.2 i)⟩

/-- The least effect and element bounds are both necessary. A single
    ordinary return witnesses each allowed element, and a single
    forwarded request witnesses every mark in the inferred row. -/
theorem exact (P Q : α → Prop) (inhabited : ∃ a, P a) (target : Row n) :
    (∀ t : Trace n α, t.Fits input P → (run s p t).Fits target (items Q)) ↔
      (∀ x, infer s p input x → target x) ∧ (∀ a, P a → Q a) := by
  simpa [Trace.bind_ret,run,ScriptList.all_paths,moveMarks,Logic.collect,
    Trace.Fits,items] using bind_exact s p input Trace.ret P Q inhabited target

/-- For a two-operation act, instantiate the argument with both
    visible keys and an open tail. No disjointness premise is imposed
    on the tail. A protected copy of either key still belongs to it. -/
theorem open_tail (same : s.reject.parent = s.pick.parent) (tail : Row n) (x : Mark n) :
    infer s (.only [s.pick.parent])
      (join (fun y => y = raw s.pick ∨ y = raw s.reject) tail) x ↔
      tail x ∧ x ≠ raw s.pick ∧ x ≠ raw s.reject := by
  simp [residual,passes,ne_eq,admit_raw,join,Permission.allows,same]
  exact fun a b h => False.elim (h.elim a b)

end Fresh.Effect.ScriptRows.Collect
