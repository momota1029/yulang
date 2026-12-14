import Fresh.ScriptCollectorCheck

/-! §3c.1–3, §5.8. A lexical escape discards its continuation.
    Reaching the end of the block instead returns its ordinary value.
    The branch in the standard iterator is forwarded with this same
    handler around both resumptions. -/
namespace Fresh.Effect.ScriptRows.Each
open CollectorCheck
variable {n : Nat} (exit : Key)

def sub (t : Trace n Nat) : Trace n Nat :=
  t.handle (raw exit) (fun _ => true) Trace.ret (fun x _ => .ret x)

/-- Bound the values of the block, separating normal completion and
    the payload of a visible return. A protected return has no local
    payload obligation. A continuation at a caught exit cannot run. -/
def Body (row : Row n) (normal payload : Nat → Prop) : Trace n Nat → Prop
  | .ret a => normal a
  | .ask o x k => if o = raw exit then payload x
      else row o ∧ ∀ i, Body row normal payload (k i)

theorem exact (row target : Row n) (normal payload result : Nat → Prop)
    (witness : ∃ a, normal a ∨ payload a) :
    (∀ t, Body exit row normal payload t → (sub exit t).Fits target result) ↔
    (∀ x, row x → x ≠ raw exit → target x) ∧
    (∀ x, normal x ∨ payload x → result x) := by
  have ordinary (a : Nat) (h : normal a ∨ payload a) :
      ∃ t, Body exit row normal payload t ∧ sub exit t = .ret a := by
    cases h with
    | inl p => exact ⟨.ret a,p,rfl⟩
    | inr p =>
      exact ⟨.ask (raw exit) a (fun _ => .ret 0),by simp [Body,p],
        by simp [sub,Trace.handle]⟩
  constructor
  · intro sound
    constructor
    · intro x member miss
      obtain ⟨a,h⟩ := witness
      obtain ⟨t,ok,_⟩ := ordinary a h
      have test := sound (.ask x 0 fun _ => t) (by simp [Body,miss,member,ok])
      simp only [sub,Trace.handle,miss,false_and,ite_false,Trace.Fits] at test
      exact test.1
    · intro x h
      obtain ⟨t,ok,e⟩ := ordinary x h
      simpa [e,Trace.Fits] using sound t ok
  · rintro ⟨keep,bound⟩ t ok
    unfold sub
    induction t with
    | ret a => exact bound a (.inl ok)
    | ask x v k ih =>
      rw [Body] at ok
      by_cases h : x = raw exit
      · simp only [h,ite_true] at ok
        simpa [h,Trace.handle,Trace.Fits] using bound v (.inr ok)
      · simp only [h,ite_false] at ok
        simp only [Trace.handle,h,false_and,ite_false,Trace.Fits]
        exact ⟨keep _ ok.1 h,fun i => ih i (ok.2 i)⟩

variable (s : Collect.Ops)

def loop : List Nat → Trace n Nat
  | [] => .ask (raw s.reject) 0 (fun _ => .ret 0)
  | x :: xs => .ask (raw s.pick) 0 (fun i =>
      if i = 0 then .ask (raw exit) x (fun _ => .ret 0) else loop xs)

def choices : List Nat → Tree
  | [] => .reject
  | x :: xs => .branch (.value x) (choices xs)

theorem forwarded (pick : s.pick ≠ exit) (reject : s.reject ≠ exit) (xs : List Nat) :
    sub exit (loop exit s xs) = (choices xs).action (n := n) s := by
  have p : raw (n := n) s.pick ≠ raw exit := fun e => pick (congrArg Mark.key e)
  have r : raw (n := n) s.reject ≠ raw exit := fun e => reject (congrArg Mark.key e)
  unfold sub
  induction xs with
  | nil => simp [loop,Trace.handle,r,choices,Tree.action]
  | cons x xs ih =>
    simp only [loop,Trace.handle,p,false_and,ite_false,choices,Tree.action]
    congr 1
    funext i
    split <;> simp [Trace.handle,ih]

/-- No dependence on a particular list length or on distinct elements.
    Reject terminates the all-false path, including the empty input. -/
theorem run (r : Report) (ok : r.checksCollector s = true)
    (pick : s.pick ≠ exit) (reject : s.reject ≠ exit) (xs : List Nat) :
    Collect.run s r.mask (sub exit (loop (n := n) exit s xs)) = .ret xs := by
  rw [forwarded exit s pick reject,Tree.run r s ok]
  have h : (choices xs).answers = xs := by
    induction xs <;> simp_all [choices,Tree.answers]
  rw [h]

end Fresh.Effect.ScriptRows.Each
