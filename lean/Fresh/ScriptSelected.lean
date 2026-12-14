import Fresh.ScriptApplication

/-! §§5.2–5.5. Source handlers selected by a previous application.
    Check the entire joined graph, including the operations emitted by
    the handler arms. Each actual declaration keeps its own mask. -/
namespace Fresh.Effect.ScriptRows.Selected
open CollectorCheck StateRows ScriptHandlerState
variable {n : Nat}

/-- Unguarded operations with unit payload, integer replies, implicit
    identity value arm. The arm expressions are shared with stateful
    handlers, using a single unused state cell. -/
structure Decl where
  allowed : List Nat
  arms : List (Pair × StateRows.Source.Expr)

namespace Decl
variable (d : Decl)

def lookup (k : Key) := d.arms.find? fun a => decide (key a.1 = k)

def body (k : Key) : StateRows.Source.Expr :=
  ((d.lookup k).map Prod.snd).getD (.pure (.lit 0))

def check (r : StateRows.Report) :=
  decide (r.allowed = d.allowed) &&
  (r.excluded.map key).all (fun k => (d.lookup k).isSome) &&
  d.arms.all (fun a => (Permission.only d.allowed).allows (key a.1) && a.2.check r)

def program : Program 1 Nat Nat Nat where
  matchesOp k _ _ := (d.lookup k).isSome
  value v _ := v
  arm op _ s := (d.body op).lower (s 0) .done

theorem valid (r : StateRows.Report) (ok : d.check r = true) :
    d.program.Valid r := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨fun k hk _ _ => ok.1.2 _ hk,?_⟩
  intro k _ s hit
  change (d.lookup k).isSome = true at hit
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hit
  have mem : a ∈ d.arms := List.mem_of_find?_eq_some ha
  change ((d.body k).lower (s 0) .done).valid r
  simp only [body,ha,Option.map_some,Option.getD_some]
  exact StateRows.Source.Expr.checked _ _ _ (ok.2 a mem).2 _ fun _ => True.intro

def handler (m : Nat) : Handler m 1 Nat Nat Nat where
  accepts op _ _ := decide (op = raw op.key) && (d.lookup op.key).isSome
  value v _ := .ret v
  arm op _ s k install := (d.body op.key).eval (s 0) k install

/-- Source evaluation uses no inferred operation list or graph. -/
def interpret (t : Trace n Nat) :=
  Collect.moveMarks release (run (d.handler (n+1))
    (Collect.moveMarks (admit (.only d.allowed)) t) (fun _ => 0))

theorem compile (r : StateRows.Report) (ok : d.check r = true) (t : Trace n Nat) :
    d.program.execute r 0 (fun _ => 0) t = d.interpret t := by
  have mask : r.mask = .only d.allowed :=
    congrArg Permission.only (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).1)
  have same : d.program.handler (n+1) = d.handler (n+1) := by
    simp only [Program.handler,program,handler,StateRows.Source.Expr.correct,Code.eval,Trace.bind_ret]
  rw [Program.execute,ScriptHandlerState.compile,same,mask]
  rfl

end Decl

structure Family where
  paths : Shared.Branches
  selector : Nat
  starts : List (Nat × Pair)
  emitted : List Pair

namespace Family
variable (g : Family)

def inputs := g.paths.first :: g.paths.rest

def report (i : Shared.Input) : StateRows.Report :=
  { g.paths.report i with earlier := [g.selector], starts := g.starts, emitted := g.emitted }

def check := g.inputs.all fun i => (g.report i).check

def accepts (d : Decl) := g.inputs.any fun i => d.check (g.report i)

def output (input : Row n) : Row n := fun x =>
  (input x ∧ g.paths.activate x) ∨ ∃ k ∈ g.emitted.map key, x = raw k

/-- The value choosing the callee is independent of requests from the
    later computation, including all the requests in the arms. -/
theorem earlier (ok : g.check = true) (input : Row n) (i : Shared.Input)
    (hi : i ∈ g.inputs) (x : Mark n) : ¬(g.report i).forced g.selector input x :=
  StateRows.Report.partial_empty _ (List.all_eq_true.mp ok i hi) _ (.head _) input x

/-- Exact row projection for all models of each checked alternative. -/
theorem principal (ok : g.check = true) (input : Row n) (x : Mark n) :
    g.output input x ↔ ∃ i ∈ g.inputs, (g.report i).forced g.paths.result input x := by
  have eq (i : Shared.Input) (hi : i ∈ g.inputs) :=
    StateRows.Report.exact _ (List.all_eq_true.mp ok i hi) input
  constructor
  · rintro (⟨hx,i,hi,pass⟩ | localOp)
    · exact ⟨i,hi,by rw [show g.paths.result = (g.report i).result from rfl,eq i hi]
                     exact .inl ⟨hx,pass⟩⟩
    · refine ⟨g.paths.first,.head _,?_⟩
      have h := eq g.paths.first (.head _)
      exact (congrFun h x).mpr (.inr localOp)
  · rintro ⟨i,hi,h⟩
    rcases (congrFun (eq i hi) x).mp h with ⟨hx,pass⟩ | localOp
    · exact .inl ⟨hx,i,hi,pass⟩
    · exact .inr localOp

theorem execution (ok : g.check = true) (d : Decl) (source : g.accepts d = true)
    (input : Row n) (t : Trace n Nat) (ht : safe input t) :
    safe (g.output input) (d.interpret t) := by
  obtain ⟨i,hi,arm⟩ := List.any_eq_true.mp source
  rw [← d.compile _ arm]
  have run := d.program.execution _ (List.all_eq_true.mp ok i hi)
    (d.valid _ arm) input 0 (fun _ => 0) t ht
  exact Trace.Fits.mono run (fun x hx => (g.principal ok input x).mpr ⟨i,hi,hx⟩) (fun _ => id)

/-- The selector itself may suspend. Each resumption uses the declaration
    actually returned on that path and can send or reinstall independently. -/
theorem dispatch (ok : g.check = true) (input pre : Row n) (select : Trace n Decl)
    (hs : select.Fits pre fun d => g.accepts d = true)
    (t : Trace n Nat) (ht : safe input t) :
    safe (join (g.output input) pre) (select.bind fun d => d.interpret t) :=
  hs.bind fun d hd => g.execution ok d hd input t ht

end Family

def sends : StateRows.Source.Expr → List Key
  | .send k => [key k]
  | .add a b => sends a ++ sends b
  | _ => []

/-- The two declarations come from the resolved arms of a Boolean
    conditional. Source order and graph allocation order may differ. -/
structure Choice where
  family : Family
  yes : Decl
  no : Decl

namespace Choice
variable (c : Choice)

def check := c.family.check && c.family.accepts c.yes && c.family.accepts c.no &&
  CollectorCheck.Report.agrees (c.family.emitted.map key)
    ((c.yes.arms ++ c.no.arms).flatMap fun a => sends a.2)

def select (v : Bool) := if v then c.yes else c.no

theorem execution (ok : c.check = true) (input pre : Row n)
    (test : Trace n Bool) (htest : safe pre test) (t : Trace n Nat) (ht : safe input t) :
    safe (join (c.family.output input) pre)
      (test.bind fun v => (c.select v).interpret t) := by
  simp only [check,Bool.and_eq_true] at ok
  apply Trace.Fits.bind htest
  intro v _
  exact c.family.execution ok.1.1.1 _ (by cases v; exact ok.1.2; exact ok.1.1.2) input t ht

theorem projected (ok : c.check = true) (input : Row n) (x : Mark n) :
    c.family.output input x ↔
      (∃ i ∈ c.family.inputs, (c.family.report i).forced c.family.paths.result input x) := by
  simp only [check,Bool.and_eq_true] at ok
  exact c.family.principal ok.1.1.1 input x

end Choice

/-- With no clauses a computation is a strict identity after releasing
    its fresh coordinate, including any previously protected events. -/
theorem identity (perms : List Nat) (t : Trace n Nat) :
    (Decl.mk perms []).interpret t = t := by
  induction t with
  | ret => rfl
  | ask op v k ih =>
    rw [Decl.interpret,Collect.moveMarks,ScriptHandlerState.run]
    have miss (x : Mark (n+1)) (s : Args 1 Nat) :
        ((Decl.mk perms []).handler (n+1)).accepts x v s ≠ true := by
      simp [Decl.handler,Decl.lookup]
    rw [ite_eq_right (miss _ _),Collect.moveMarks,release_admit]
    exact congrArg (Trace.ask op v) (funext ih)

end Fresh.Effect.ScriptRows.Selected
