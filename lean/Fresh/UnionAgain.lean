import Fresh.UnionPacked
import Fresh.UnionTailFrame

/-! §3.7, §3c.5. A resolved arm collection is one unary declaration.
    A pattern test reads the already bound argument. On a mismatch its
    guard is skipped. On a false guard the remaining rows are tried.
    An again expression uses the collection's own binder, including
    when there is computation left in the arm after the call. -/
namespace Fresh.Interval.UnionFlow.Again

inductive Test where
  | plain (pattern : Expr)
  | guarded (out miss : Nat) (pattern guard : Expr)
  deriving Repr

def Test.lower : Test → Expr
  | .plain p => p
  | .guarded x y p g => .branch x p g (.lit y (.bit false))

def Test.slot : Test → Nat
  | .plain p => p.slot
  | .guarded x .. => x

def Test.targets : Test → List Nat
  | .plain p => p.targets
  | .guarded _ _ p g => p.targets ++ g.targets

theorem Test.calls (t : Test) : t.lower.targets = t.targets := by
  cases t <;> simp [lower,targets,Expr.targets]

def Test.Check (use : Accept) (s : Env Base) (ns : List Nat) : Test → Prop
  | .plain p => Typed use s ns p
  | .guarded x y p g =>
    Typed use s ns p ∧ Sub (s p.slot) (atom .bool) ∧
    Typed use s ns g ∧ s y .bool ∧ Sub (join (s g.slot) (s y)) (s x)

def Test.evaluate (f : Runner) (s : Store) : Test → Outcome
  | .plain p => eval f s p
  | .guarded _ _ p g => (eval f s p).bind fun v =>
      choose v (fun _ => eval f s g) (fun _ => .ok (.bit false))

theorem Test.check (p : Test) (use s ns) : Typed use s ns p.lower ↔ p.Check use s ns := by
  cases p <;> rfl

theorem Test.result (p : Test) (f s) : eval f s p.lower = p.evaluate f s := by
  cases p <;> rfl

theorem Test.miss {f s p} (h : eval f s p = .ok (.bit false)) (x y g) :
    evaluate f s (.guarded x y p g) = .ok (.bit false) := by
  rw [evaluate,h]
  rfl

inductive Tree where
  | term (e : Expr)
  | again (out : Nat) (arg : Tree)
  | bind (x : Nat) (value body : Tree)
  | binary (out : Nat) (op : Op) (left right : Tree)
  | arm (out : Nat) (test : Test) (body rest : Tree)
  deriving Repr

namespace Tree

def lower (owner : Nat) : Tree → Expr
  | .term e => e
  | .again x a => .call x owner (a.lower owner)
  | .bind x a b => .bind x (a.lower owner) (b.lower owner)
  | .binary x op a b => .binary x op (a.lower owner) (b.lower owner)
  | .arm x t a b => .branch x t.lower (a.lower owner) (b.lower owner)

def slot : Tree → Nat
  | .term e => e.slot
  | .again x _ | .binary x .. | .arm x .. => x
  | .bind _ _ b => b.slot

def Check (owner : Nat) (use : Accept) (s : Env Base) : List Nat → Tree → Prop
  | ns, .term e => Typed use s ns e
  | ns, .again x a => a.Check owner use s ns ∧ use owner (s a.slot) (s x)
  | ns, .bind i a b =>
    a.Check owner use s ns ∧ Sub (s a.slot) (s i) ∧ b.Check owner use s (i::ns)
  | ns, .binary x op a b =>
    a.Check owner use s ns ∧ b.Check owner use s ns ∧
    Sub (s a.slot) (fun k => k.below op.input) ∧ Sub (s b.slot) (fun k => k.below op.input) ∧
    s x op.output
  | ns, .arm x t a b =>
    t.Check use s ns ∧ Sub (s t.slot) (atom .bool) ∧
    a.Check owner use s ns ∧ b.Check owner use s ns ∧ Sub (join (s a.slot) (s b.slot)) (s x)

def evaluate (owner : Nat) (f : Runner) (s : Store) : Tree → Outcome
  | .term e => eval f s e
  | .again _ a => (a.evaluate owner f s).bind (f owner)
  | .bind x a b => (a.evaluate owner f s).bind fun v => b.evaluate owner f (put s x v)
  | .binary _ op a b => (a.evaluate owner f s).bind fun v =>
    (b.evaluate owner f s).bind (UnionFlow.binary op v)
  | .arm _ t a b => (t.evaluate f s).bind fun v =>
    choose v (fun _ => a.evaluate owner f s) (fun _ => b.evaluate owner f s)

def targets (owner : Nat) : Tree → List Nat
  | .term e => e.targets
  | .again _ a => owner :: a.targets owner
  | .bind _ a b | .binary _ _ a b => a.targets owner ++ b.targets owner
  | .arm _ t a b => t.targets ++ a.targets owner ++ b.targets owner

def nodes : Tree → Nat
  | .term e => e.nodes
  | .again _ a => a.nodes + 1
  | .bind _ a b | .binary _ _ a b => a.nodes + b.nodes + 1
  | .arm _ (.plain p) a b => p.nodes + a.nodes + b.nodes + 1
  | .arm _ (.guarded _ _ p g) a b => p.nodes + g.nodes + a.nodes + b.nodes + 3

theorem size (t : Tree) (i) : (t.lower i).nodes = t.nodes := by
  induction t with
  | arm _ p a b ia ib => cases p <;> simp only [lower,Expr.nodes,nodes,Test.lower,ia,ib] <;> omega
  | _ => simp only [lower,Expr.nodes,nodes, *]

theorem calls (t : Tree) (i) : (t.lower i).targets = t.targets i := by
  induction t <;> simp only [lower,targets,Expr.targets,Test.calls, *]

theorem slot_eq (t : Tree) (i) : (t.lower i).slot = t.slot := by
  induction t <;> simp only [lower,slot,Expr.slot, *]

theorem check (t : Tree) (i use s ns) :
    Typed use s ns (t.lower i) ↔ t.Check i use s ns := by
  have test (p : Test) : p.lower.slot = p.slot := by cases p <;> rfl
  induction t generalizing ns <;> simp only [lower,Typed,Check,slot_eq,Test.check, *]

theorem result (t : Tree) (i f s) : eval f s (t.lower i) = t.evaluate i f s := by
  induction t generalizing s <;> simp only [lower,eval,evaluate,Test.result, *]

end Tree
structure Decl where
  param : Nat
  body : Tree

structure Source where
  names : List Nat
  decl : Nat → Decl

namespace Source
variable (p : Source)

def lower : Module where
  names := p.names
  defs := fun i => ⟨(p.decl i).param,(p.decl i).body.lower i⟩

def deps : Scc.Program where
  names := p.names
  calls := p.names.flatMap fun i =>
    ((p.decl i).body.targets i).map fun j => ⟨i,j,.any,.any⟩
  variance := fun _ => .invariant
  captured := []
  arg := fun _ => .any
  bounds := fun _ => []

def Closed := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).body.targets i, j ∈ p.names

def localCalls (ids : List Nat) (prev : Accept) (s : Env Base) : Accept :=
  fun f a b => if f ∈ ids then Sub a (s (p.decl f).param) ∧ Sub (s (p.decl f).body.slot) b
    else prev f a b

def Group (ids : List Nat) (prev : Accept) (s : Env Base) :=
  ∀ i ∈ ids, (p.decl i).body.Check i (p.localCalls ids prev s) s [(p.decl i).param]

def Solution (r : Accept) := ∀ i ∈ p.names,
  let ids := p.deps.members i
  (∃ s, p.Group ids r s) ∧
  ∀ a b, r i a b ↔ ∃ s, p.Group ids r s ∧
    Sub a (s (p.decl i).param) ∧ Sub (s (p.decl i).body.slot) b

def Supports (i : Nat) (a : Base) (r : Ty Base) :=
  p.Closed ∧ i ∈ p.names ∧ ∃ rel, p.Solution rel ∧ rel i (atom a) r

def execute : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v => (p.decl i).body.evaluate i (execute n) (fun _ => v)

theorem run_eq (n) : run p.lower.defs n = p.execute n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,execute,ih]
    funext i v
    exact Tree.result ..

theorem deps_eq : p.lower.deps = p.deps := by
  simp only [lower,Module.deps,deps,Tree.calls]

theorem closed : p.lower.Closed ↔ p.Closed := by
  simp only [Closed,Module.Closed,lower,Tree.calls]

theorem group_iff (ids r s) : GroupTyped p.lower.defs ids r s ↔ p.Group ids r s := by
  have h : localUse p.lower.defs ids r s = p.localCalls ids r s := by
    funext i a b
    simp only [localUse,lower,Tree.slot_eq,localCalls]
  rw [GroupTyped,h]
  simp only [lower,Tree.check,Group]

theorem solution (r) : p.lower.Solution r ↔ p.Solution r := by
  simp only [Module.Solution,Module.Law,deps_eq,group_iff,Solution]
  simp only [lower,Tree.slot_eq]

theorem supports (i a r) : p.lower.Supports i a r ↔ p.Supports i a r := by
  simp only [Module.Supports,Supports,closed,solution]
  rfl

def size (ids : List Nat) := (ids.map fun i => (p.decl i).body.nodes).sum

theorem volume_eq (ids) : volume p.lower.defs ids = p.size ids := by
  simp only [size,volume,lower,Tree.size]

def groups := (arrange p.deps p.deps.order []).reverse

def work := (p.groups.map fun ids =>
  60 * p.size ids + ids.length * (1 + 6 * p.size ids)).sum

theorem work_eq : budget p.lower.defs p.lower.groups = p.work := by
  have cost : allowance p.lower.defs = fun ids =>
      60 * p.size ids + ids.length * (1 + 6 * p.size ids) := by
    funext ids
    rw [allowance,p.volume_eq]
  simp only [budget,Module.groups,deps_eq,work,groups,cost]

open Specialize (produce Report key load)
def compile := produce p.lower

/-- All arm groups, even unused ones, must type check. Only successful
    images have execution guarantees. Propagation is bounded on failures too. -/
structure Guarantees (out : Report) : Prop where
  success : (∃ file, out.packed = some file) ↔ p.Closed ∧ ∃ r, p.Solution r
  complete : ∀ i a, (∃ e, out.entry i a = some e) ↔ ∃ r, p.Supports i a r
  principal : ∀ i a e, out.entry i a = some e → ∀ r,
    p.Supports i a r ↔ ∀ k ∈ e.returns, r k
  pops : out.pops ≤ p.work
  code : ∀ file, out.packed = some file →
    file.bodies.map Prod.fst = p.names.eraseDups ∧
    file.instructions ≤ 3 * p.size p.names + p.names.length ∧
    file.operands ≤ atoms.length * p.deps.calls.length
  run : ∀ image, out.image = some image → ∀ i a e,
    (load image).read (key i a) = some e → ∀ depth (v : Value), v.kind = a →
      Specialize.Frame.runImage (load image) depth (key i a) v = p.execute depth i v ∧
      (Specialize.Frame.runImage (load image) depth (key i a) v).Safe (fun k => k ∈ e.returns)

theorem end_to_end : p.Guarantees p.compile := by
  have h := Specialize.end_to_end p.lower
  unfold compile
  constructor
  · simp only [h.success,p.closed,p.solution]
  · intro i a
    rw [← show (∃ r, p.lower.Supports i a r) ↔ ∃ r, p.Supports i a r from
      exists_congr fun _ => p.supports ..,← h.verified.allInputs]
    simp only [Report.entry,Option.bind_eq_some_iff]
    exact ⟨fun ⟨e,file,h,k⟩ => ⟨file,e,h,k⟩,fun ⟨file,e,h,k⟩ => ⟨e,file,h,k⟩⟩
  · intro i a e hit r
    obtain ⟨file,made,here⟩ := Option.bind_eq_some_iff.mp hit
    rw [← p.supports,h.verified.result file made i a e here]
  · rw [← p.work_eq]
    exact h.propagation
  · intro file made
    obtain ⟨eq,_,sz,calls⟩ := h.storage file made
    rw [p.deps_eq] at calls
    rw [p.volume_eq] at sz
    exact ⟨eq,sz,calls⟩
  · intro image made i a e here depth v arg
    rw [Specialize.Frame.same,← p.run_eq]
    exact h.verified.execution image made i a e here depth v arg

end Source
end Fresh.Interval.UnionFlow.Again
