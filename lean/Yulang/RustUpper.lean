import Yulang.UpperJudgment

/-!
# Shared upper-bound program for Lean and Rust

`program` supplies the ordered implications for numeric masks, the
intersection on flags and the guarded destination updates. The stack has
its top at the end in Rust. Each pop scans a borrowed adjacency by index
to allow mutation of arbitrary ports, including the source. The printer,
Rust primitives, compiler and storage remain trusted. UpperReplay checks
the cold order and values. Upper.Delta.resume covers a second entry to
the same loop with a smaller initial stack. The Rust caller is responsible
for recording every new demand or edge that can still send a cap.
UpperSinks accounts for discarding initial senders with no outgoing edge.
Cold trace collection retains these no-op visits in their original order.
BoundSupport.senders supplies the cold filter. Recording a newly capped
port extends the support for later passes without changing the stack.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.Rust

open Region (Lower)
open Bits (Mask)

/-- First matching bit wins. -/
structure Rule where
  bit : Fin 8
  add : Mask

def implied (x : Mask) : List Rule → Mask
  | [] => 0
  | r::rs => if x.getLsbD r.bit then r.add else implied x rs

inductive MaskExpr where
  | left | right
  | down (x : MaskExpr)
  | both (x y : MaskExpr)
  | normal (x : MaskExpr)

def MaskExpr.eval (rs : List Rule) (x y : Mask) : MaskExpr → Mask
  | .left => x
  | .right => y
  | .down a => let v := a.eval rs x y; v ||| implied v rs
  | .both a b => a.eval rs x y &&& b.eval rs x y
  | .normal a => let v := a.eval rs x y; v &&& ~~~(implied v rs)

inductive Flag where
  | unit | range

def Flag.get (x : Lower) : Flag → Bool
  | .unit => x.unit
  | .range => x.range

inductive Update where
  | store | push
  | thenDo (first second : Update)
  | changed (body : Update)

structure Program where
  rules : List Rule
  scalars : MaskExpr
  unit : Flag
  range : Flag
  update : Update

def program : Program :=
  ⟨[⟨4,9⟩,⟨3,1⟩], .normal (.both (.down .left) (.down .right)),
    .unit, .range, .changed (.thenDo .store .push)⟩

def Program.lower (p : Program) (x y : Lower) : Lower :=
  ⟨p.scalars.eval p.rules x.scalars y.scalars,
    p.unit.get x && p.unit.get y, p.range.get x && p.range.get y⟩

def Program.merge (p : Program) : Cap → Cap → Cap
  | some x, some y => some (p.lower x y)
  | a,b => a.or b

def Program.pass (p : Program) (lo : Lower) (c : Cap) :=
  match c with
  | none => true
  | some u => decide (p.lower lo u = lo)

def Update.eval (j : Nat) (old merged : Cap) : Update → State → State
  | .store,s => {s with table := s.table.setIfInBounds j merged}
  | .push,s => {s with work := j :: s.work}
  | .thenDo a b,s => b.eval j old merged (a.eval j old merged s)
  | .changed body,s => if merged = old then s else body.eval j old merged s

def Program.edge (p : Program) (sent : Cap) (s : State) (j : Nat) :=
  let old := s.read j
  p.update.eval j old (p.merge old sent) s

def Program.pop (p : Program) (g : Graph) (table : Array Cap) (i : Nat) (xs : List Nat) :=
  (next g i).foldl (p.edge (table[i]?.getD none)) ⟨table,xs⟩

theorem lower_eq : program.lower = meetLower := rfl
theorem pass_eq : program.pass = Upper.pass := rfl
theorem merge_eq : program.merge = meet := rfl
theorem edge_eq : program.edge = send := rfl
theorem pop_eq : program.pop = Upper.pop := rfl

theorem push_order (j : Nat) (xs : List Nat) : (xs.reverse ++ [j]).reverse = j :: xs := by
  simp

/-- Loop with the actual guard, no artificial fuel. -/
inductive Loop (g : Graph) : State → List Nat → State → Prop where
  | done {a : Array Cap} : Loop g ⟨a,[]⟩ [] ⟨a,[]⟩
  | step {a : Array Cap} {i : Nat} {xs order : List Nat} {r : State} :
      Loop g (program.pop g a i xs) order r → Loop g ⟨a,i::xs⟩ (i::order) r

def reads (g : Graph) (order : List Nat) := (order.map fun i => (next g i).length).sum

variable {g : Graph} {s r : State} {order : List Nat} {ds : Demands}

theorem Loop.run (h : Loop g s order r) : Run g s order.length (reads g order) r := by
  induction h with
  | done => exact .done
  | step _ ih =>
    simp only [reads,List.map_cons,List.sum_cons] at *
    exact .step ih

theorem Loop.unique (h : Loop g s order r) {order' : List Nat} {r' : State}
    (other : Loop g s order' r') : order = order' ∧ r = r' := by
  induction h generalizing order' r' with
  | done => cases other; exact ⟨rfl,rfl⟩
  | step _ ih =>
    cases other with
    | step rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem loop_iff (p e : Nat) :
    Run g s p e r ↔ ∃ order, Loop g s order r ∧ p = order.length ∧ e = reads g order := by
  constructor
  · intro run
    induction run with
    | done => exact ⟨[],.done,rfl,rfl⟩
    | step _ ih =>
      obtain ⟨order,loop,rfl,rfl⟩ := ih
      exact ⟨_::order,.step loop,rfl,by simp [reads]⟩
  · rintro ⟨_,h,rfl,rfl⟩; exact h.run

theorem Loop.result (ok : Bounded g) {seed : Nat → Cap}
    (h : Loop g (initial g seed) order r) : r = solve g seed := by
  have run := h.run
  have cap := all_low g seed
  have init := start g seed
  have cost := (run.cost ok init (start_cheap cap)).1
  have bound := initial_credit cap (fun _ => 1)
  have ones (ids : List Nat) : (ids.map (fun _ => 1)).sum = ids.length := by
    induction ids <;> simp_all [Nat.add_comm]
  rw [ones,List.length_range] at bound
  exact ((run.exact ok init).2.2 _ (Nat.le_trans cost bound)).symm

theorem run_spec (ok : Bounded g) (ds : Demands) :
    (∃ order r, Loop g (initial g (combine ∘ ds)) order r ∧
       order.length ≤ 12 * g.size ∧ reads g order ≤ 12 * Local.arcCount g) ∧
    (∀ order r, Loop g (initial g (combine ∘ ds)) order r →
      ∀ j t, Allows (r.read j) t ↔ ∀ a, Uses g ds j a → Allows (some a) t) := by
  obtain ⟨p,e,h,pops,edges⟩ := linear ok (all_low g (combine ∘ ds))
  obtain ⟨order,loop,rfl,rfl⟩ := (loop_iff p e).mp h
  refine ⟨⟨order,_,loop,pops,edges⟩,fun xs s run j t => ?_⟩
  rw [run.result ok]
  exact bound_iff ok ds j t

private def implications : List Rule → String
  | [] => "0"
  | r::rs =>
    "if x & " ++ toString (2 ^ r.bit.val) ++ " != 0 {\n        " ++
      toString r.add.toNat ++ "\n    } else " ++
      if rs.isEmpty then "{\n        0\n    }" else implications rs

private def MaskExpr.rust : MaskExpr → String
  | .left => "self.0"
  | .right => "other.0"
  | .down a => "down(" ++ a.rust ++ ")"
  | .both a b => a.rust ++ " & " ++ b.rust
  | .normal a => "canonical(" ++ a.rust ++ ")"

private def Flag.rust : Flag → String
  | .unit => "unit"
  | .range => "range"

private def Flag.both (f : Flag) := "self." ++ f.rust ++ " && other." ++ f.rust

private def Update.rust (pad : String) : Update → String
  | .store => pad ++ "if old.is_none() {\n" ++
    pad ++ "    self.bound_support.cap(j);\n" ++
    pad ++ "}\n" ++
    pad ++ "self.ports[j].upper = merged;\n" ++
    pad ++ "changed(j, old);\n" ++
    pad ++ "#[cfg(test)]\n" ++
    pad ++ "if let Some(t) = &mut trace {\n" ++
    pad ++ "    t.writes.push((i, j, old, sent, self.ports[j].upper));\n" ++
    pad ++ "}\n"
  | .push => pad ++ "work.push(j);\n"
  | .thenDo a b => a.rust pad ++ b.rust pad
  | .changed body => pad ++ "if merged != old {\n" ++ body.rust (pad ++ "    ") ++ pad ++ "}\n"

private def header := "// Generated by lean/RunRustUpper.lean. See Upper.Rust.run_spec.\n"

def maskSource : String :=
  header ++ "use super::{Base, Union};\n\n" ++
  "const _: () = assert!(Base::Bool as u8 == 1 && Base::Str as u8 == 2);\n" ++
  "const _: () = assert!(Base::Float as u8 == 4 && Base::Rat as u8 == 3 && Base::Int as u8 == 0);\n\n" ++
  "fn implied(x: u8) -> u8 {\n    " ++ implications program.rules ++ "\n}\n\n" ++
  "fn down(x: u8) -> u8 {\n    x | implied(x)\n}\n\n" ++
  "fn canonical(x: u8) -> u8 {\n    x & !implied(x)\n}\n\n" ++
  "impl Union {\n" ++
  "    pub fn meet(self, other: Self) -> Self {\n" ++
  "        Self(" ++ program.scalars.rust ++ ")\n    }\n}\n"

def source : String :=
  header ++ "use super::*;\n\n" ++
  "impl Bound {\n" ++
  "    pub(in super::super) fn meet(self, other: Self) -> Self {\n" ++
  "        Self {\n" ++
  "            scalars: self.scalars.meet(other.scalars),\n" ++
  "            unit: " ++ program.unit.both ++ ",\n" ++
  "            range: " ++ program.range.both ++ ",\n" ++
  "        }\n    }\n}\n\n" ++
  "impl Port {\n" ++
  "    // None permits even non-scalar types.\n" ++
  "    pub(super) fn meet(a: Option<Bound>, b: Option<Bound>) -> Option<Bound> {\n" ++
  "        match (a, b) {\n" ++
  "            (Some(x), Some(y)) => Some(x.meet(y)),\n" ++
  "            _ => a.or(b),\n" ++
  "        }\n    }\n\n" ++
  "    pub(super) fn accepts_lower(&self) -> bool {\n" ++
  "        self.upper.is_none_or(|u| self.lower.meet(u) == self.lower)\n" ++
  "    }\n}\n\n" ++
  "impl Graph {\n" ++
  "    // Send every demand to all suppliers, including unexported ports.\n" ++
  "    #[cfg(test)]\n" ++
  "    pub(super) fn propagate_upper_bounds(&mut self) {\n" ++
  "        self.start_upper::<false>();\n" ++
  "    }\n\n" ++
  "    #[cfg(test)]\n" ++
  "    pub(super) fn start_upper<const RESUME: bool>(&mut self) -> UpperDelta {\n" ++
  "        self.start_upper_with::<RESUME>(|_, _| {})\n" ++
  "    }\n\n" ++
  "    pub(super) fn start_upper_with<const RESUME: bool>(\n" ++
  "        &mut self,\n" ++
  "        changed: impl FnMut(Id, Option<Bound>),\n" ++
  "    ) -> UpperDelta {\n" ++
  "        #[cfg(test)]\n" ++
  "        let trace = upper_probe::begin(self);\n" ++
  "        #[cfg(test)]\n" ++
  "        let replay = trace.is_some();\n" ++
  "        #[cfg(not(test))]\n" ++
  "        let replay = false;\n" ++
  "        let mut work = Vec::new();\n" ++
  "        let mut canonical = RESUME;\n" ++
  "        #[cfg(test)]\n" ++
  "        self.assert_support();\n" ++
  "        for (i, port) in self.capped_ports() {\n" ++
  "            if let Some(cap) = port.upper {\n" ++
  "                canonical = canonical && cap.scalars == cap.scalars.canonical();\n" ++
  "                if replay || !self.before[i].is_empty() {\n" ++
  "                    work.push(i);\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n" ++
  "        let work = self.send_upper(\n" ++
  "            work,\n" ++
  "            changed,\n" ++
  "            #[cfg(test)]\n" ++
  "            trace,\n" ++
  "        );\n" ++
  "        UpperDelta(canonical.then_some(work))\n" ++
  "    }\n" ++
  "\n" ++
  "    pub(super) fn send_upper(\n" ++
  "        &mut self,\n" ++
  "        mut work: Vec<Id>,\n" ++
  "        mut changed: impl FnMut(Id, Option<Bound>),\n" ++
  "        #[cfg(test)] mut trace: Option<upper_probe::Sample>,\n" ++
  "    ) -> Vec<Id> {\n" ++
  "        while let Some(i) = work.pop() {\n" ++
  "            #[cfg(test)]\n" ++
  "            if let Some(t) = &mut trace {\n" ++
  "                t.order.push(i);\n" ++
  "            }\n" ++
  "            let sent = self.ports[i].upper;\n" ++
  "            for &j in &self.before[i] {\n" ++
  "                let old = self.ports[j].upper;\n" ++
  "                let merged = Port::meet(old, sent);\n" ++
  program.update.rust "                " ++
  "            }\n" ++
  "        }\n" ++
  "        #[cfg(test)]\n" ++
  "        if let Some(t) = trace {\n" ++
  "            t.finish(self);\n" ++
  "        }\n" ++
  "        work\n" ++
  "    }\n}\n"

end Yulang.UnifiedInference.SccProjection.Upper.Rust
