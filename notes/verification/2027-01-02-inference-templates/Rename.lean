import Std

/-!
A single pair of bijections covers all external and fresh identifiers
throughout one trace. Tags contain no identifiers that need renaming.
The state must include everything read by a step, including allocation
and rollback state. The caller supplies the maps on states and reports
and proves the single-step law. Trace equality alone does not establish
that law or justify reusing an inference result.
-/
namespace Yuami.Templates

structure Bijection (α : Type) where
  forward : α → α
  back : α → α
  left : ∀ x, back (forward x) = x
  right : ∀ x, forward (back x) = x

structure Rename (P R : Type) where
  ports : Bijection P
  rows : Bijection R

inductive Operand (P R : Type) where
  | port (i : P)
  | row (i : R)

variable {P R Tag State Report : Type}

def Rename.operand (ρ : Rename P R) : Operand P R → Operand P R
  | .port i => .port (ρ.ports.forward i)
  | .row i => .row (ρ.rows.forward i)

theorem alias_iff (ρ : Rename P R) (x y : Operand P R) :
    ρ.operand x = ρ.operand y ↔ x = y := by
  let undo : Operand P R → Operand P R
    | .port i => .port (ρ.ports.back i)
    | .row i => .row (ρ.rows.back i)
  have cancel (z) : undo (ρ.operand z) = z := by
    cases z with
    | port i => exact congrArg Operand.port (ρ.ports.left i)
    | row i => exact congrArg Operand.row (ρ.rows.left i)
  exact ⟨fun h => (cancel x).symm.trans ((congrArg undo h).trans (cancel y)),
    congrArg ρ.operand⟩

structure Op (P R Tag : Type) where
  tag : Tag
  args : List (Operand P R)

def Rename.op (ρ : Rename P R) (op : Op P R Tag) : Op P R Tag :=
  ⟨op.tag, op.args.map ρ.operand⟩

inductive Result (State Report : Type) where
  | next (s : State)
  | stop (s : State) (reason : Report)
  | fail (s : State) (error : Report)

def Result.map (state : State → State) (report : Report → Report) :
    Result State Report → Result State Report
  | .next s => .next (state s)
  | .stop s r => .stop (state s) (report r)
  | .fail s r => .fail (state s) (report r)

variable (step : State → Op P R Tag → Result State Report)

def run (s : State) : List (Op P R Tag) → Result State Report
  | [] => .next s
  | op :: rest =>
    match step s op with
    | .next t => run t rest
    | .stop t r => .stop t r
    | .fail t r => .fail t r

/-- Each step sees the same renamed prefix. A stop or failure preserves
its state and report under the maps and leaves the suffix unexecuted. -/
theorem replay (ρ : Rename P R) (state : State → State) (report : Report → Report)
    (law : ∀ s op, step (state s) (ρ.op op) = (step s op).map state report)
    (s : State) (ops : List (Op P R Tag)) :
    run step (state s) (ops.map ρ.op) = (run step s ops).map state report := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [List.map_cons, run, law, run]
    cases step s op with
    | next t => exact ih t
    | stop | fail => rfl

/-- Recording only operand kinds identifies x+x with x+y even though
no single renaming can split the first trace's two uses of x. -/
theorem erased_alias :
    let kind : Operand Nat Nat → Bool := fun x => match x with
      | .port _ => false
      | .row _ => true
    let xx : List (Operand Nat Nat) := [.port 0, .port 0]
    let xy : List (Operand Nat Nat) := [.port 0, .port 1]
    xx.map kind = xy.map kind ∧ ¬ ∃ ρ : Rename Nat Nat, xx.map ρ.operand = xy := by
  refine ⟨rfl, ?_⟩
  rintro ⟨ρ, h⟩
  obtain ⟨h₀, h₁, _⟩ := List.cons.inj h |>.imp_right List.cons.inj
  cases h₀.symm.trans h₁

#print axioms alias_iff
#print axioms replay
#print axioms erased_alias
end Yuami.Templates
