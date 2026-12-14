import Fresh.ScriptQueue
import Fresh.ScriptIteration

/-! §5.2, §5.5, §5.8. A handler keeps one raw continuation per
    alternative. On failure it resumes the oldest one under the handler.
    Requests to the outside can be resumed any number of times. -/
namespace Fresh.Effect.ScriptRows.Once
open Fresh.ScriptQueue Logic CollectorCheck
variable {n : Nat} {α β : Type} (s : Collect.Ops) (p : Permission)

def start (t : Trace n α) :=
  run (Collect.search s (n+1)) (Collect.moveMarks (admit p) t) {}

/-- Depth counts interactions with the outside, never internal queue
    operations. Quantifying over every depth tests every finite path. -/
def Fits (row : Row n) (P : α → Prop) : Nat → Observation (n+1) α → Prop
  | 0, _ => True
  | _+1, .done none => True
  | _+1, .done (some x) => P x
  | d+1, .request o _ k rest => row (release o) ∧ ∀ i,
      Fits row P d (run (Collect.search s (n+1)) (k i) ⟨rest,[]⟩)

/-- An unhandled request must be forwarded with its original mark.
    Failure cannot return to its local continuation. -/
def Ready (row : Row n) (P : α → Prop) : Trace (n+1) α → Prop
  | .ret v => P v
  | .ask o _ k =>
    if o = raw s.pick then Ready row P (k 0) ∧ Ready row P (k 1)
    else if o = raw s.reject then True
    else row (release o) ∧ ∀ i, Ready row P (k i)

theorem safe (row : Row n) (P : α → Prop) (d : Nat) (t : Trace (n+1) α)
    (q : Waiting (n+1) α) (h : Ready s row P t)
    (waiting : ∀ a ∈ q.view, Ready s row P (a ())) :
    Fits s row P d (run (Collect.search s (n+1)) t q) := by
  induction d generalizing t q with
  | zero => trivial
  | succ d prev =>
    rw [Fresh.ScriptQueue.exact]
    generalize q.view = xs at *
    clear q
    induction t,xs using once.induct (Collect.search s (n+1)) with
    | case1 => rw [once]; exact h
    | case2 xs x k ih =>
      rw [once.eq_def]; simp only [ite_true]
      simp only [Ready,Collect.search,ite_true] at h
      apply ih h.1
      intro a m
      rcases List.mem_append.mp m with old | fresh
      · exact waiting a old
      · rw [List.mem_singleton.mp fresh]
        exact h.2
    | case3 x k miss => rw [once.eq_def]; simp only [miss,ite_false,ite_true]; trivial
    | case4 x k a r miss ih =>
      rw [once.eq_def]; simp only [miss,ite_false,ite_true]
      exact ih (waiting a (.head _)) (fun b m => waiting b (.tail _ m))
    | case5 xs o x k miss pass =>
      rw [once.eq_def]; simp only [miss,pass,ite_false]
      change o ≠ raw s.pick at miss
      change o ≠ raw s.reject at pass
      rw [Ready,ite_eq_right miss,ite_eq_right pass] at h
      exact ⟨h.1,fun i => prev _ _ (h.2 i) (by simpa [Queue.view] using waiting)⟩

variable (input target : Row n)

theorem bind (P : β → Prop) (Q : α → Prop) (f : β → Trace n α)
    (keep : ∀ o, Collect.infer s p input o → target o)
    (leaf : ∀ b, P b → Ready s target Q (Collect.moveMarks (admit p) (f b)))
    (t : Trace n β) (typed : t.Fits input P) (d : Nat) :
    Fits s target Q d (start s p (t.bind f)) := by
  apply safe _ _ _ _ _ _ _ (by simp [Queue.view])
  induction t with
  | ret b => exact leaf b typed
  | ask o x k ih =>
    rw [Trace.bind,Collect.moveMarks,Ready]
    split
    · exact ⟨ih 0 (typed.2 0),ih 1 (typed.2 1)⟩
    split
    · trivial
    · rename_i miss pass
      rw [release_admit]
      exact ⟨keep _ ((Collect.residual ..).mpr ⟨typed.1,miss,pass⟩),fun i => ih i (typed.2 i)⟩

theorem exact (P Q : α → Prop) (inhabited : ∃ a, P a) :
    (∀ t : Trace n α, t.Fits input P → ∀ d, Fits s target Q d (start s p t)) ↔
    (∀ o, Collect.infer s p input o → target o) ∧ (∀ a, P a → Q a) := by
  constructor
  · intro h
    constructor
    · intro o kept
      obtain ⟨v,ok⟩ := inhabited
      obtain ⟨mem,miss,pass⟩ := (Collect.residual ..).mp kept
      have probe := h (.ask o 0 fun _ => .ret v) ⟨mem,fun _ => ok⟩ 1
      rw [start,Collect.moveMarks,run.eq_def] at probe
      simp only [Collect.search,miss,pass,
        ite_false,Fits,release_admit] at probe
      exact probe.1
    · intro v ok
      simpa only [start,Collect.moveMarks,run.eq_def,Fits] using h (.ret v) ok 1
  · rintro ⟨keep,value⟩ t typed d
    simpa only [Trace.bind_ret] using
      bind s p input target P Q Trace.ret keep value t typed d

theorem execution (r : Report) (ok : r.checksCollector s = true)
    (P Q : α → Prop) (inhabited : ∃ a, P a) :
    ((∀ o, r.forced input o → target o) ∧ r.elements P Q) ↔
      ∀ t : Trace n α, t.Fits input P → ∀ d, Fits s target Q d (start s r.mask t) := by
  have split := r.collector s ok input
  simp only [Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [(ListFlow.unique_tail _ ok.1.2 ..).mp split, r.elements_exact ok.1.1.1,
    exact s r.mask input target P Q inhabited, Report.mask,ok.1.1.2]

variable (exit : Key) (r : Each.Iteration)

private theorem local_marks (ok : r.check s = true) :
    admit r.graph.mask (raw (n := n) s.pick) = raw s.pick ∧
    admit r.graph.mask (raw (n := n) s.reject) = raw s.reject ∧
    raw (n := n+1) s.reject ≠ raw s.pick := by
  simp only [Each.Iteration.check,Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨(admit_raw ..).mpr ⟨rfl,?_⟩,(admit_raw ..).mpr ⟨rfl,?_⟩,
    fun e => s.distinct (congrArg Mark.key e.symm)⟩ <;>
    simp [Report.mask,ok.1.1.1.1.2,Permission.allows,ok.1.1.1.2]

theorem first (ok : r.check s = true) (pick : s.pick ≠ exit) (reject : s.reject ≠ exit)
    (xs : List Nat) :
    start s r.graph.mask (Each.sub exit (Each.loop (n := n) exit s xs)) = .done xs.head? := by
  obtain ⟨a,b,c⟩ := local_marks (n := n) s r ok
  rw [Each.forwarded exit s pick reject,start]
  cases xs with
  | nil =>
    rw [Each.choices,Tree.action,Collect.moveMarks,b,run.eq_def]
    simp [Collect.search,c,Queue.pop]
  | cons x xs =>
    rw [Each.choices,Tree.action,Collect.moveMarks,a,run.eq_def]
    simp only [Collect.search,ite_true,Tree.action,Collect.moveMarks]
    rw [run.eq_def]
    rfl

/-- The argument can branch or fail before producing the iterable.
    A singleton tests every possible output. The empty input witnesses
    a forwarded request even when the element type is empty. -/
theorem iteration (ok : r.check s = true) (pick : s.pick ≠ exit) (reject : s.reject ≠ exit)
    (P Q : Nat → Prop) :
    ((∀ o, r.forced input o → target o) ∧ r.graph.elements P Q) ↔
      ∀ t : Trace n (List Nat), t.Fits input (Collect.items P) → ∀ d,
        Fits s target Q d (start s r.graph.mask
          (t.bind fun xs => Each.sub exit (Each.loop exit s xs))) := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have split := r.graph.collector s checked input
  simp only [Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at checked
  have row : r.forced input = Collect.infer s r.graph.mask input := by
    rw [r.residual s ok,Report.mask,checked.1.1.2]
    exact (ListFlow.unique_tail _ checked.1.2 ..).mp split
  rw [row,r.graph.elements_exact checked.1.1.1]
  symm; constructor
  · intro all
    constructor
    · intro o kept
      obtain ⟨mem,miss,pass⟩ := (Collect.residual ..).mp kept
      have probe := all (.ask o 0 fun _ => .ret [])
        ⟨mem,fun _ => by simp [Trace.Fits,Collect.items]⟩ 1
      rw [Trace.bind,start,Collect.moveMarks,run.eq_def] at probe
      simp only [Collect.search,miss,pass,ite_false,Fits,release_admit] at probe
      exact probe.1
    · intro x hx
      have one := all (.ret [x]) (by simp [Trace.Fits,Collect.items,hx]) 1
      rw [Trace.bind,first s exit r ok pick reject] at one
      exact one
  · rintro ⟨keep,values⟩ t typed d
    apply bind _ _ _ _ _ _ _ keep _ t typed d
    intro xs h
    rw [Each.forwarded exit s pick reject]
    obtain ⟨a,b,c⟩ := local_marks (n := n) s r ok
    induction xs with
    | nil => simp [Each.choices,Tree.action,Collect.moveMarks,Ready,b,c]
    | cons x xs ih =>
      rw [Each.choices,Tree.action,Collect.moveMarks,a,Ready]
      simp only [ite_true,ite_false,Nat.one_ne_zero]
      exact ⟨values x (h x (.head _)),ih (fun y m => h y (.tail _ m))⟩

end Fresh.Effect.ScriptRows.Once
