import Fresh.ScriptReentry

/-! Strict unary calls of functions returned by a reinstallation.
    A recursive call changes both the saved function and the argument.
    A finite unfolding records the work after each call separately. -/
namespace Fresh.ScriptEscape.CapturedCall
open Effect ScriptHandler ScriptCall Reentry

variable {α X Y V : Type} {n : Nat}

structure Window (V : Type) where
  first : Nat
  owns : Nat → Bool
  blank : V
  target : owns first = true
  argument : owns (first+1) = true

variable (w : Window V)

def localCells (c : Cells V) (f x : Nat) : Cells V := fun i =>
  if i = w.first then c f else if i = w.first+1 then c x
  else if w.owns i then w.blank else c i

def staged (c : Cells V) (f x : Nat) :=
  ScriptCall.invoke w.owns w.blank c [(w.first,f),(w.first+1,x)]

theorem inputs : staged w = localCells w := by
  funext c f x i
  have h := enter w.owns w.blank c [(w.first,f),(w.first+1,x)] (by
      apply List.Pairwise.cons
      · intro j hj
        cases hj with
        | head => exact Nat.ne_of_lt (Nat.lt_succ_self _)
        | tail _ m => cases m
      · exact .cons (fun _ h => nomatch h) .nil)
    (by
      intro j hj
      cases hj with
      | head => exact w.target
      | tail _ m =>
        cases m with
        | head => exact w.argument
        | tail _ n => cases n)
  unfold staged localCells
  by_cases nf : i = w.first
  · rw [ite_eq_left nf,nf]
    exact h.1 _ _ (.head _)
  rw [ite_eq_right nf]
  by_cases nx : i = w.first+1
  · rw [ite_eq_left nx,nx]
    exact h.1 _ _ (.tail _ (.head _))
  rw [ite_eq_right nx]
  cases hi : w.owns i with
  | true => exact h.2.1 _ (fun m => by
      rcases List.mem_cons.mp m with r|m
      · exact nf r
      exact nx (List.mem_singleton.mp m)) hi
  | false => exact h.2.2 _ hi

inductive Body (n : Nat) (V : Type) where
  | done
  | write (i : Nat) (value : Cells V → V) (next : Body n V)
  | select (test : Cells V → Bool) (yes no : Body n V)
  | request (o : Mark n) (v : Cells V → Nat) (k : Nat → Body n V)
  | call (f x src dst : Nat) (callee next : Body n V)

def Body.valid (q : Row n) : Body n V → Prop
  | .done => True
  | .write _ _ k => k.valid q
  | .select _ y z => y.valid q ∧ z.valid q
  | .request o _ k => q o ∧ ∀ x, (k x).valid q
  | .call _ _ _ _ b k => b.valid q ∧ k.valid q

abbrev Entry (V : Type) := Cells V → Nat → Nat → Cells V

def run (setup : Entry V) : Body n V → Cells V → Trace n (Cells V)
  | .done, c => .ret c
  | .write i value k, c => run setup k (fun j => if j = i then value c else c j)
  | .select test y z, c => if test c then run setup y c else run setup z c
  | .request o v k, c => .ask o (v c) fun x => run setup (k x) c
  | .call f x src dst b k, c =>
    (run setup b (setup c f x)).bind fun r => run setup k (deliver w.owns c r src dst)

theorem bound (q : Row n) (b : Body n V) (valid : b.valid q) (c : Cells V) :
    (run w (staged w) b c).Fits q (fun _ => True) := by
  induction b generalizing c with
  | done => trivial
  | write i v k ih => exact ih valid _
  | select t y z iy iz =>
    rw [run]; split
    · exact iy valid.1 c
    · exact iz valid.2 c
  | request o v k ih => exact ⟨valid.1,fun i => ih i (valid.2 i) c⟩
  | call f x src dst b k ib ik =>
    rw [run]
    exact ((ib valid.1 _).bind (f := fun r =>
      run w (staged w) k (deliver w.owns c r src dst)) (fun r _ => ik valid.2 _)).mono
      (fun _ e => e.elim id id) (fun _ => id)

structure Function (n : Nat) (α X Y V : Type) where
  body : Nat → Body n V
  start : Nat → List (Field α) → X → Cells V
  result : Cells V → Y

def Function.code (f : Function n α X Y V) (setup : Entry V) : Code n α X Y :=
  fun tag fields x => (run w setup (f.body tag) (f.start tag fields x)).bind
    fun c => .ret (f.result c)

/-- This discharges the latent-row premise of Reentry.execution for
    every finite body in the table. All responses are quantified. -/
theorem contract (r : Contract n) (f : Function n α X Y V)
    (ok : ∀ tag ∈ r.table.complete, (f.body tag).valid r.latent) :
    f.code w (staged w) = f.code w (localCells w) ∧
    r.respects (f.code w (staged w)) := by
  refine ⟨by rw [inputs],?_⟩
  intro c hc x
  have h := bound w _ _ (ok c.tag hc) (f.start c.tag c.fields x)
  exact (h.bind (b := r.latent) (Q := fun _ => True) (f := fun a => .ret (f.result a))
    (fun _ _ => trivial)).mono (fun _ e => e.elim id id) (fun _ => id)

end Fresh.ScriptEscape.CapturedCall
