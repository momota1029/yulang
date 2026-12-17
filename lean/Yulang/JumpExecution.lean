import Yulang.JumpBody

/-!
# Execution across a scalar image

A live state comprises the current frame, every suspended caller, and
a shared operand stack. Cells are immutable during one evaluation.
The two machines fetch their own instructions by their own PCs.
The only execution precondition is alignment of the initial PCs:
entry points, both branch successors, and saved return addresses
satisfy it by construction.

The unit of comparison is command dispatch. One packed command covers
one or three source instructions. Iteration leaves a halted machine
unchanged, so a read failure may stop before consuming the full three.
-/

namespace Yulang.Jump.VM
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (Word pack)

structure Image where
  body : Nat → Body
  resolve : Resolver
  cells : Array Value

structure Plan where
  body : Nat → Array (Command Word)
  resolve : Resolver
  cells : Array Word

def Image.prepare (g : Image) : Plan :=
  ⟨fun i => (g.body i).prepare,g.resolve,g.cells.map pack⟩

def Image.good (g : Image) : Prop := ∀ j, (g.body j).Good
def Image.labels (g : Image) : Aligned := fun j => (g.body j).aligned
def Image.ρ (g : Image) : Renaming := fun j => (g.body j).addr

def original (g : Image) : Status Value → Status Value
  | .done out => .done out
  | .live s =>
    let a := g.body s.top.body
    finish plain g.resolve s
      (execute plain g.cells s.stack s.top.base (s.top.pc+1) (a.raw s.top.pc))

def prepared (t : Plan) : Status Word → Status Word
  | .done out => .done out
  | .live s =>
    match (t.body s.top.body)[s.top.pc]? with
    | none => .done .stuck
    | some cmd => finish words t.resolve s
        (execute words t.cells s.stack s.top.base (s.top.pc+1) cmd)

/-- Proof intermediate. The operands are still unpacked and addresses
are still absolute source indices, but the groups have been chosen. -/
def grouped (g : Image) (s : State Value) : Status Value :=
  let a := g.body s.top.body
  finish plain g.resolve s
    (execute plain g.cells s.stack s.top.base (a.afterPC s.top.pc) (a.group s.top.pc))

def width (g : Image) (s : State Value) :=
  if (g.body s.top.body).combine s.top.pc then 3 else 1

def steps {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => steps f n (f a)

theorem steps_add {α : Type} (f : α → α) (n m : Nat) (s : α) :
    steps f (n+m) s = steps f m (steps f n s) := by
  induction n generalizing s with
  | zero => simp [steps]
  | succ n ih => rw [Nat.succ_add,steps,steps,ih]

variable {g : Image} {s : State Value}

theorem grouped_ready (ok : g.good) (hs : s.Ready g.labels) :
    (grouped g s).Ready g.labels :=
  finish_ready (fun i => (ok i).start.1) hs
    (execute_ready _ _ _ _ _ (Body.command_ready (ok _) hs.1)) _ _

private theorem group_operand {a : Body} (ok : a.Good) {p : Nat} (hp : a.aligned p)
    (cells vs : Array Value) (base : Nat) :
    execute words (cells.map pack) (vs.map pack) base (a.addr p+1)
        ((a.group p).translate a.addr) =
      (execute plain cells vs base (a.afterPC p) (a.group p)).packAt a.addr := by
  rw [← execute_eq]
  by_cases e : a.code[p]? = some .ret
  · have hr : a[p]? = some .ret := by
      simp only [Body.code,Array.getElem?_map] at e
      obtain ⟨op,h,hc⟩ := Option.map_eq_some_iff.mp e
      cases op <;> simp [Instr.control] at hc
      exact h
    have hf : a.combine p = false := by simp [Body.combine,fused,e]
    simp [Body.group,Body.bundle,hf,hr,Instr.single,Command.translate,execute]
  rw [(Body.sequential ok hp e).2]

theorem grouped_eq (ok : g.good) (hs : s.Ready g.labels) :
    prepared g.prepare (.live (s.translate g.ρ)) = (grouped g s).translate g.ρ := by
  have h := Body.fetch (ok s.top.body) hs.1
  unfold grouped
  simp only [prepared,Image.prepare,State.translate,Frame.rename,Image.ρ,h]
  rw [group_operand (ok _) hs.1]
  exact finish_eq (ρ := g.ρ) (fun i => (ok i).start.2) ..

def push (s : State Value) (x : Value) : State Value :=
  {s with top.pc := s.top.pc + 1, stack := s.stack.push x}

private theorem original_get (x : Source Value)
    (e : (g.body s.top.body)[s.top.pc]? = some (.get x)) :
    original g (.live s) =
      match read g.cells s.stack s.top.base x with
      | none => .done .stuck
      | some v => .live (push s v) := by
  rw [original]
  simp only [Body.raw,e,Option.getD_some,Instr.single,execute]
  cases read g.cells s.stack s.top.base x <;> rfl

private theorem original_binary (op : Binary)
    (e : (g.body s.top.body)[s.top.pc]? = some (.binary op)) :
    original g (.live s) =
      finish plain g.resolve s
        (execute plain g.cells s.stack s.top.base (s.top.pc+1) (.binary op)) := by
  simp only [original,Body.raw,e,Option.getD_some,Instr.single]

/-- The intermediate states of a fusion are real states at PC+1
and PC+2, retaining the exact values, including a read of the first
temporary by the second operand. -/
theorem interior (ok : g.good) (f : (g.body s.top.body).combine s.top.pc = true)
    {x y : Value}
    (hx : read g.cells s.stack s.top.base ((g.body s.top.body).operand s.top.pc) = some x)
    (hy : after g.cells s.stack s.top.base x
      ((g.body s.top.body).operand (s.top.pc+1)) = some y) :
    original g (.live s) = .live (push s x) ∧
    original g (.live (push s x)) = .live (push (push s x) y) := by
  obtain ⟨a,b,_⟩ := Body.fusion (ok _) f
  rw [after_eq] at hy
  constructor
  · rw [original_get _ a,hx]
  · rw [original_get (s := push s x) _ b]
    simp only [push,hy]

private theorem apply_binary (s : State Value) (x y : Value) (op : Binary) (g : Image) :
    finish plain g.resolve (push (push s x) y)
        (execute plain g.cells (s.stack.push x |>.push y) s.top.base (s.top.pc+3) (.binary op)) =
      finish plain g.resolve s (slow (s.top.pc+3) s.stack op x y) := by
  simp only [execute,Array.back?_push,Array.pop_push]
  change finish plain g.resolve _ (slow _ _ _ _ _) = _
  unfold slow
  cases op.eval x y <;> rfl

theorem expand (ok : g.good) (s : State Value) :
    steps (original g) (width g s) (.live s) = grouped g s := by
  by_cases f : (g.body s.top.body).combine s.top.pc = true
  · obtain ⟨a,b,c⟩ := Body.fusion (ok _) f
    have n : (g.body s.top.body).afterPC s.top.pc = s.top.pc + 3 :=
      ite_eq_left f
    simp only [width,f,↓reduceIte,steps,grouped,n,Body.group,Body.bundle,execute,pair,
      original_get _ a]
    cases hx : read g.cells s.stack s.top.base ((g.body s.top.body).operand s.top.pc) with
    | none => rfl
    | some x =>
      rw [original_get (s := push s x) _ b]
      simp only [Option.bind_eq_bind,Option.bind_some,after_eq]
      cases hy : read g.cells (s.stack.push x) s.top.base
          ((g.body s.top.body).operand (s.top.pc+1)) with
      | none =>
        simp only [push,hy]
        rfl
      | some y =>
        have hh : read g.cells (push s x).stack (push s x).top.base
            ((g.body s.top.body).operand (s.top.pc+1)) = some y := hy
        rw [hh,original_binary (s := push (push s x) y) _ c]
        exact apply_binary s x y _ g
  · have n : (g.body s.top.body).afterPC s.top.pc = s.top.pc + 1 :=
      ite_eq_right f
    simp [width,f,↓reduceIte,steps,grouped,n,Body.group,Body.bundle,original,Body.raw]


def span (g : Image) : Status Value → Nat
  | .done _ => 1
  | .live s => width g s

theorem span_bound (g : Image) (x : Status Value) :
    1 ≤ span g x ∧ span g x ≤ 3 := by
  cases x <;> simp [span,width]
  split <;> omega

/-- The optimized step does not call the original machine. Its actual
result is the translation of the full raw segment including the entire
stack, all suspended frames, or the terminal value or fault. -/
theorem segment {x : Status Value} (ok : g.good) (ready : x.Ready g.labels) :
    (steps (original g) (span g x) x).Ready g.labels ∧
    prepared g.prepare (x.translate g.ρ) =
      (steps (original g) (span g x) x).translate g.ρ := by
  cases x with
  | done => exact ⟨trivial,rfl⟩
  | live s =>
    rw [span,expand ok]
    exact ⟨grouped_ready ok ready,grouped_eq ok ready⟩

/-- Related even when the slower machine is part way through a
pair. Any such intermediate state is reached using the actual raw
instructions; no operand or prior stack is guessed by a callee. -/
def Related (g : Image) (x : Status Value) (y : Status Word) : Prop :=
  ∃ a n, a.Ready g.labels ∧ n < span g a ∧
    x = steps (original g) n a ∧ y = a.translate g.ρ

variable {x : Status Value} {y : Status Word}

theorem aligned (r : x.Ready g.labels) : Related g x (x.translate g.ρ) :=
  ⟨x,0,r,(span_bound g x).1,rfl,rfl⟩

/-- One raw step crosses at most one command boundary. -/
theorem Related.original (h : Related g x y) (ok : g.good) :
    Related g (VM.original g x) y ∨ Related g (VM.original g x) (prepared g.prepare y) := by
  obtain ⟨a,n,r,hn,rfl,rfl⟩ := h
  have succ : VM.original g (steps (VM.original g) n a) = steps (VM.original g) (n+1) a :=
    (steps_add (VM.original g) n 1 a).symm
  rw [succ]
  by_cases lt : n+1 < span g a
  · exact .inl ⟨a,n+1,r,lt,rfl,rfl⟩
  obtain ⟨r',eq⟩ := segment ok r
  rw [show n+1 = span g a by omega,eq]
  exact .inr (aligned r')

/-- A command boundary is at most three original dispatches away. -/
theorem Related.prepared (h : Related g x y) (ok : g.good) :
    ∃ m, 1 ≤ m ∧ m ≤ 3 ∧ Related g (steps (VM.original g) m x) (VM.prepared g.prepare y) := by
  obtain ⟨a,n,r,hn,rfl,rfl⟩ := h
  obtain ⟨r',eq⟩ := segment ok r
  have := span_bound g a
  refine ⟨span g a - n,by omega,by omega,?_⟩
  rw [← steps_add,show n + (span g a - n) = span g a by omega,eq]
  exact aligned r'

/-- Exact synchronization after any finite number of prepared
dispatches, including all recursive and non-tail calls. -/
theorem synchronize (ok : g.good) (r : x.Ready g.labels) (n : Nat) :
    ∃ m, n ≤ m ∧ m ≤ 3*n ∧
      (steps (original g) m x).Ready g.labels ∧
      steps (prepared g.prepare) n (x.translate g.ρ) =
        (steps (original g) m x).translate g.ρ := by
  induction n generalizing x with
  | zero => exact ⟨0,by omega,by omega,r,rfl⟩
  | succ n ih =>
    obtain ⟨r',e⟩ := segment ok r
    obtain ⟨m,le,ub,rm,em⟩ := ih r'
    have := span_bound g x
    refine ⟨span g x+m,by omega,by omega,?_,?_⟩
    · rw [steps_add]; exact rm
    · rw [steps,e,steps_add]; exact em

theorem stable {α : Type} (f : Status α → Status α)
    (hf : ∀ out, f (.done out) = .done out) {s : Status α} {n m : Nat} {result : Outcome}
    (h : steps f n s = .done result) (le : n ≤ m) : steps f m s = .done result := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [steps_add,h]
  clear h le
  induction k with
  | zero => rfl
  | succ k ih => rw [steps,hf,ih]

theorem original_to_prepared (ok : g.good) (r : x.Ready g.labels) {n : Nat} {out : Outcome}
    (h : steps (original g) n x = .done out) :
    steps (prepared g.prepare) n (x.translate g.ρ) = .done out := by
  obtain ⟨m,le,_,_,e⟩ := synchronize ok r n
  rw [e,stable _ (fun _ => rfl) h le]
  rfl

theorem prepared_to_original (ok : g.good) (r : x.Ready g.labels) {n : Nat} {out : Outcome}
    (h : steps (prepared g.prepare) n (x.translate g.ρ) = .done out) :
    steps (original g) (3*n) x = .done out := by
  obtain ⟨m,_,le,_,e⟩ := synchronize ok r n
  have hm : steps (original g) m x = .done out := by
    rw [e] at h
    cases he : steps (original g) m x <;> simp [he,Status.translate] at h ⊢
    exact h
  exact stable _ (fun _ => rfl) hm le

theorem equivalent (ok : g.good) (r : x.Ready g.labels) (out : Outcome) :
    (∃ n, steps (original g) n x = .done out) ↔
    ∃ n, steps (prepared g.prepare) n (x.translate g.ρ) = .done out := by
  constructor
  · rintro ⟨n,h⟩; exact ⟨n,original_to_prepared ok r h⟩
  · rintro ⟨n,h⟩; exact ⟨3*n,prepared_to_original ok r h⟩

/-- Fresh entry requires no alignment hypothesis. Both inputs carry
the same argument, logical depth (budget+1) and no pending frames. -/
def start {α : Type} (body budget : Nat) (v : α) : Status α :=
  .live ⟨⟨body,0,0,budget⟩,#[v],[]⟩

theorem entry_iff (ok : g.good) (i budget : Nat) (v : Value) (out : Outcome) :
    (∃ n, steps (original g) n (start i budget v) = .done out) ↔
    ∃ n, steps (prepared g.prepare) n (start i budget (pack v)) = .done out := by
  have r : (start i budget v).Ready g.labels := ⟨(ok i).start.1,by simp⟩
  have eq : (start i budget v).translate g.ρ = start i budget (pack v) := by
    simp [start,Status.translate,State.translate,Frame.rename,Image.ρ,(ok i).start.2]
  rw [← eq]
  exact equivalent ok r out

end Yulang.Jump.VM
