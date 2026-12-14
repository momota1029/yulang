import Fresh.ConditionStack

/-! §3.6, §5.9. One optional result for an entire if/elsif chain.
    Each condition closes its own visible junctions. An arm and the
    following conditions run outside that handler. -/
namespace Fresh.Condition.Optional
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects
variable {E A : Type} {n : Nat} {ext : Signature E}

structure Arm (n : Nat) (E A : Type) where
  test : Effects n E
  body : Effects n E
  values : A → Prop

def Fits {B : Type} (row : Effects n E) (P : B → Prop) : Expr n ext B → Prop
  | .pure v => P v
  | .request o _ k => o ∈ row ∧ ∀ b, Fits row P (k b)

variable [DecidableEq E]

def step (r : Effects n E) (test : Expr n ext Bool) (body : Expr n ext A)
    (next : Expr n ext (Option A)) :=
  branch r test (fun _ => body.map some) (fun _ => next)

inductive Program : List (Arm n E A) → Expr n ext (Option A) → Prop where
  | nil : Program [] (.pure none)
  | arm {a : Arm n E A} {rest x} {test : Expr n ext Bool} {body : Expr n ext A}
      (cond : Tree.BoundedBy a.test test) (valid : Fits a.body a.values body)
      (tail : Program rest x) : Program (a::rest) (step a.test test body x)

def row : List (Arm n E A) → Effects n E
  | [] => []
  | a::rest => (residual handled a.test ++ a.body) ++ row rest

def result (ds : List (Arm n E A)) : Option A → Prop
  | none => True
  | some v => ∃ a ∈ ds, a.values v

theorem taken {r : Effects n E} {test : Expr n ext Bool} (typed : Tree.BoundedBy r test)
    {b : Bool} (path : Stack.Path (.eval test []) (.done b))
    (body : Expr n ext A) (next : Expr n ext (Option A)) :
    step r test body next = (if b then body.map some else next) :=
  branch_result typed (Stack.run_result path) (fun _ => body.map some) (fun _ => next)

theorem local_result {r : Effects n E} {test : Expr n ext Bool}
    (typed : Tree.BoundedBy r test) (closed : Stack.Local test)
    (body : Expr n ext A) (next : Expr n ext (Option A)) :
    ∃ b, Stack.Path (.eval test []) (.done b) ∧
      step r test body next = (if b then body.map some else next) := by
  obtain ⟨b,p⟩ := Stack.local_path closed []
  exact ⟨b,p,taken typed p body next⟩

omit [DecidableEq E] in
private theorem bind {B C : Type} (r : Effects n E) (P : C → Prop)
    (x : Expr n ext B) (k : B → Expr n ext C)
    (ok : Tree.BoundedBy r x) (valid : ∀ b, Fits r P (k b)) :
    Fits r P (x.bind k) := by
  induction x with
  | pure v => exact valid v
  | request _ _ _ ih => exact ⟨ok.1,fun b => ih b (ok.2 b)⟩

omit [DecidableEq E] in
private theorem present {r u : Effects n E} {P : A → Prop} {Q : Option A → Prop}
    (x : Expr n ext A) (ok : Fits r P x)
    (sub : r ⊆ u) (out : ∀ a, P a → Q (some a)) : Fits u Q (x.map some) := by
  induction x with
  | pure v => exact out _ ok
  | request _ _ _ ih => exact ⟨sub ok.1,fun b => ih b (ok.2 b)⟩

variable {ds : List (Arm n E A)} {x : Expr n ext (Option A)}

theorem sound (h : Program ds x) (u : Effects n E) (Q : Option A → Prop)
    (sub : row ds ⊆ u) (out : ∀ v, result ds v → Q v) : Fits u Q x := by
  induction h with
  | nil => exact out none trivial
  | @arm a rest x test body ok valid _ ih =>
    rw [step,branch]
    apply bind
    · exact Tree.allRequests_mono _ _ (fun _ m =>
        sub (List.mem_append_left _ (List.mem_append_left _ m))) _ (bounded ok)
    intro b
    cases b
    · apply ih (fun _ m => sub (List.mem_append_right _ m))
      rintro (_|v) h
      · exact out none trivial
      obtain ⟨y,m,r⟩ := h
      exact out (some v) ⟨y,List.mem_cons_of_mem _ m,r⟩
    · exact present body valid
        (fun _ m => sub (List.mem_append_left _ (List.mem_append_right _ m)))
        (fun v h => out (some v) ⟨a,.head _,h⟩)

/-- Exact for the family of implementations of the arm signatures.
    A witness provides a body for every arm, even one that never
    returns. No inhabitant of its value predicate is required. -/
theorem principal (payload : ∀ k, Nonempty ((signature ext).Payload k))
    (witness : Program ds x) (u : Effects n E) (Q : Option A → Prop) :
    (row ds ⊆ u ∧ ∀ v, result ds v → Q v) ↔
      ∀ y : Expr n ext (Option A), Program ds y → Fits u Q y := by
  refine ⟨fun h _ ok => sound ok u Q h.1 h.2,?_⟩
  induction witness with
  | nil =>
    intro all
    refine ⟨List.nil_subset _,?_⟩
    rintro (_|v) h
    · exact all _ .nil
    · obtain ⟨a,m,_⟩ := h
      cases m
  | @arm a rest x test body ok valid tail ih =>
    intro all
    have skip := ih fun y tail => by
      have h := all _ (.arm (test := .pure false) (by trivial) valid tail)
      rwa [step,branch,correct (x := .pure false) (by trivial),run_pure,Tree.bind_pure] at h
    have hit (b : Expr n ext A) (good : Fits a.body a.values b) : Fits u Q (b.map some) := by
      have h := all _ (.arm (test := .pure true) (by trivial) good tail)
      rwa [step,branch,correct (x := .pure true) (by trivial),run_pure,Tree.bind_pure] at h
    constructor
    · intro o mem
      obtain ⟨v⟩ := payload o.key
      rcases List.mem_append.mp mem with here|m
      · rcases List.mem_append.mp here with c|b
        · obtain ⟨m,miss⟩ := List.mem_filter.mp c
          have denied : ¬Capturable handled o := of_decide_eq_false (by simpa only [Bool.not_eq_true'] using miss)
          let ask : Expr n ext Bool := .request o v fun _ => .pure true
          have typed : Tree.BoundedBy a.test ask := ⟨m,fun _ => trivial⟩
          have h := all _ (.arm typed valid tail)
          rw [step,branch,correct typed] at h
          simp only [ask,run_forwarded _ _ _ _ denied,Tree.bind,Fits] at h
          exact h.1
        · exact (hit (.request o v fun _ => body) ⟨b,fun _ => valid⟩).1
      exact skip.1 m
    · rintro (_|v) h
      · exact skip.2 none trivial
      obtain ⟨z,m,q⟩ := h
      rcases List.mem_cons.mp m with rfl|m
      · exact hit (.pure v) q
      exact skip.2 (some v) ⟨z,m,q⟩

end Fresh.Condition.Optional
