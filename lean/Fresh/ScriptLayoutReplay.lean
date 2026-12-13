import Fresh.ScriptLayoutRun
import Fresh.ScriptCall

/-! A suspended chain of recursive calls to one specialization.
    Each frame supplies the tests on its path through the return code.
    A reply is the result of the innermost call. All resumptions
    restore the same caller windows, threading the live shared cells. -/
namespace Fresh.ScriptLayout.Replay
open Run ScriptHandler

variable {α β γ : Type}

structure Window (β : Type) where
  owns : Nat → Bool
  caller : Cells β
  test : Job → Bool

abbrev Block (β : Type) := (Job → Bool) → Cells β → Option (Cells β)

def unwind (block : Block β) (src dst : Nat) :
    List (Window β) → Cells β → Option (Cells β)
  | [], live => some live
  | w::ws, live => do
    let start := ScriptCall.deliver w.owns w.caller live src dst
    let next ← block w.test start
    unwind block src dst ws next

def replay (block : Block β) (src dst : Nat) (ws : List (Window β)) :
    List β → Cells β → Option (List β × Cells β)
  | [], live => some ([],live)
  | x::xs, live => do
    let next ← unwind block src dst ws (put live src x)
    let (out,final) ← replay block src dst ws xs next
    return (next src :: out,final)

def path (jobs : List Job) (test : Job → Bool) : List Job :=
  jobs.map fun j => {j with guard := test j}

def spec (p : Prim α) (jobs : List Job) : Block (Flat α) :=
  fun test => run (fun j => reference p j.site.op j.guard) (path jobs test)

def machine (p : Prim α) (jobs : List Job) (image : List Code) : Block (Cell α) :=
  fun test => runImage p image (path jobs test)

def link (c : Constraints) (src dst : Nat) :=
  {c with same := (src,dst) :: c.same}

def compile (c : Constraints) (src dst : Nat) (jobs : List Job) :=
  specialize (Run.generate (link c src dst) jobs) (jobs.map Job.site)

theorem infer (c : Constraints) (src dst : Nat) (jobs : List Job) :
    (compile c src dst jobs).isSome = true ↔
      ∃ r, (Valid c r ∧ r src = r dst) ∧ ∀ j ∈ jobs, Fits r j := by
  rw [compile,Run.infer]
  simp [link,Valid,or_imp,forall_and,and_comm,and_left_comm]

/-- Branch outcomes are observations, not compilation keys. -/
theorem shared (c : Constraints) (jobs : List Job) (test : Job → Bool) :
    Run.generate c (path jobs test) = Run.generate c jobs ∧
    (path jobs test).map Job.site = jobs.map Job.site := by
  induction jobs with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    change add (Run.generate c (path js test)) _ = add (Run.generate c js) j ∧
      j.site :: (path js test).map Job.site = j.site :: js.map Job.site
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

inductive Matching (rel : β → γ → Prop) : List β → List γ → Prop
  | nil : Matching rel [] []
  | cons {x y xs ys} : rel x y → Matching rel xs ys → Matching rel (x::xs) (y::ys)

inductive Pair (r : Nat → Bool) : Window (Flat α) → Window (Cell α) → Prop
  | mk (owns : Nat → Bool) (test : Job → Bool) {f m} (ok : agrees r f m) :
      Pair r ⟨owns,f,test⟩ ⟨owns,m,test⟩

def Correct (r : Nat → Bool) (a : Block (Flat α)) (b : Block (Cell α)) :=
  ∀ test f m, agrees r f m → ∃ g n, a test f = some g ∧ b test m = some n ∧ agrees r g n

theorem build (p : Prim α) (c : Constraints) (src dst : Nat) (jobs : List Job)
    (image : List Code) (ok : compile c src dst jobs = some image) :
    let r := mark (Run.generate (link c src dst) jobs)
    r src = r dst ∧ Correct r (spec p jobs) (machine p jobs image) := by
  obtain ⟨valid,_⟩ := (ScriptLayout.exact ..).mp ok
  refine ⟨((generated ..).mp valid).1.2.2 src dst (by simp [link]),?_⟩
  intro test f m start
  obtain ⟨shape,sites⟩ := shared (link c src dst) jobs test
  obtain ⟨g,n,left,right,final⟩ := Run.compiled p (link c src dst) (path jobs test) image
    (by rw [shape,sites]; exact ok) (f := f) (m := m) (by rw [shape]; exact start)
  rw [shape] at final
  exact ⟨g,n,left,right,final⟩

variable {r : Nat → Bool} {a : Block (Flat α)} {b : Block (Cell α)}
  {src dst : Nat} {ws : List (Window (Flat α))} {vs : List (Window (Cell α))}
  {f : Cells (Flat α)} {m : Cells (Cell α)}

theorem returns (same : r src = r dst) (step : Correct r a b)
    (stack : Matching (Pair r) ws vs) (live : agrees r f m) :
    ∃ g n, unwind a src dst ws f = some g ∧ unwind b src dst vs m = some n ∧ agrees r g n := by
  induction stack generalizing f m with
  | nil => exact ⟨_,_,rfl,rfl,live⟩
  | cons w _ ih =>
    cases w with
    | @mk owns test ff mm paired =>
      have start : agrees r (ScriptCall.deliver owns ff f src dst)
          (ScriptCall.deliver owns mm m src dst) := by
        intro i
        by_cases hit : i = dst
        · subst i
          simpa only [ScriptCall.deliver,restart,ite_true,← same] using live src
        · cases h : owns i
          · simpa [ScriptCall.deliver,restart,hit,h] using live i
          · simpa [ScriptCall.deliver,restart,hit,h] using paired i
      obtain ⟨g,n,fa,mb,rel⟩ := step test _ _ start
      obtain ⟨x,y,left,right,done⟩ := ih rel
      exact ⟨x,y,by simp [unwind,fa,left],by simp [unwind,mb,right],done⟩

theorem many (same : r src = r dst) (step : Correct r a b)
    (stack : Matching (Pair r) ws vs) {xs ys}
    (seeds : Matching (Represents (r src)) xs ys) (live : agrees r f m) :
    ∃ us vs' g n, replay a src dst ws xs f = some (us,g) ∧
      replay b src dst vs ys m = some (vs',n) ∧
      Matching (Represents (r src)) us vs' ∧ agrees r g n := by
  induction seeds generalizing f m with
  | nil => exact ⟨_,_,_,_,rfl,rfl,.nil,live⟩
  | @cons x y xs ys first _ ih =>
    have beginStep : agrees r (put f src x) (put m src y) := by
      intro i
      by_cases h : i = src
      · subst i; simpa [put] using first
      · simpa [put,h] using live i
    obtain ⟨g,n,left,right,next⟩ := returns same step stack beginStep
    obtain ⟨us,ts,h,k,la,rb,rel,last⟩ := ih next
    exact ⟨_,_,_,_,by simp [replay,left,la],by simp [replay,right,rb],
      .cons (next src) rel,last⟩

/-- One compilation handles any finite depth and any finite list of
    resumes, with the same private snapshots on every traversal. -/
theorem compiled (p : Prim α) (c : Constraints) (jobs : List Job)
    (image : List Code) (ok : compile c src dst jobs = some image) :
    let layout := mark (Run.generate (link c src dst) jobs)
    ∀ {xs ys}, Matching (Pair layout) ws vs →
      Matching (Represents (layout src)) xs ys → agrees layout f m →
      ∃ us ts g n, replay (spec p jobs) src dst ws xs f = some (us,g) ∧
        replay (machine p jobs image) src dst vs ys m = some (ts,n) ∧
        Matching (Represents (layout src)) us ts ∧ agrees layout g n := by
  obtain ⟨same,correct⟩ := build p c src dst jobs image ok
  exact fun stack seeds live => many same correct stack seeds live

open Components Interval.UnionFlow

theorem budget (c : Constraints) (src dst : Nat) (jobs : List Job)
    (image : List Code) (ok : compile c src dst jobs = some image) :
    let d := Run.generate (link c src dst) jobs
    image.length = jobs.length ∧
    (walk (graph d) [] d.lists).pops + d.scalars.length + image.length ≤
      c.lists.length + 2*c.same.length + c.scalars.length + 5*jobs.length + 2 := by
  obtain ⟨_,rfl⟩ := (ScriptLayout.exact ..).mp ok
  refine ⟨by simp,?_⟩
  apply Nat.le_trans (ScriptLayout.bound _ (jobs.map Job.site))
  rw [List.length_map]
  apply Nat.le_trans (Run.cost (link c src dst) jobs)
  simp only [link,List.length_cons]
  omega

end Fresh.ScriptLayout.Replay
