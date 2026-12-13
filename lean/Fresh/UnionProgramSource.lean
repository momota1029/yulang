import Fresh.UnionReturnStartup

/-! A single group of declarations can contain callers returning tagged
    values and producers forwarding computations. Only producer links
    participate in gathering the unhandled exits. All ordinary calls,
    including calls in payloads and case arms, participate in SCC typing. -/
namespace Fresh.Interval.UnionFlow.Returns
open Fresh.Effect.Branch.Method (Step)
open Tail (Choices Frames Roles)
variable {n : Nat}

inductive Body (n : Nat) where
  | value (x : Heads.Raw)
  | tail (part : Tail.Part n)

structure Decl (n : Nat) where
  param : Nat
  body : Body n

/-- A single set of same-input prerequisites is shared by the effect
    method selector and the component interval solver. -/
structure Occurrences where
  sites : Nat → List Nat
  table : RoleDemand.Table

structure Program (n : Nat) where
  names : List Nat
  decl : Nat → Decl n
  catalog : Catalog
  steps : Nat → List (Step n)
  fuel : Nat
  frames : Frames n := fun _ => .zero
  roles : Roles n := {}
  occurrences : Option Occurrences := none

/-- Project the forwarding graph. An ordinary function is an isolated
    vertex here. Its actual calls are checked separately below. -/
def Decl.vertex (d : Decl n) : Tail.UnitDef n :=
  ⟨d.param,match d.body with
    | .value _ => .scalar (.read d.param)
    | .tail t => t⟩

def Body.lower (fuel : Nat) (c : Choices n) (fs : Frames n) : Body n → Heads.Raw
  | .value x => x
  | .tail t => .scalar (t.lower fuel c fs)

def Heads.Raw.targets : Heads.Raw → List Nat
  | .scalar e | .abort _ e | .make _ _ _ (some e) => e.targets
  | .read _ | .make _ _ _ none => []
  | .bind a b => a.targets ++ b.targets
  | .branch _ c a b => c.targets ++ a.targets ++ b.targets
  | .jump _ i e => i :: e.targets
  | .cases _ _ fs a => fs.toList ++ a.targets

theorem Heads.Raw.targets_eq (a : Heads.Raw) (m s) :
    (a.lower m s).targets = a.targets := by
  induction a with
  | make _ _ _ arg => cases arg <;> rfl
  | _ => simp only [lower,Term.targets,targets,adapt_targets, *]

def Body.clients : Body n → List Nat
  | .value x => x.targets
  | .tail _ => [] -- Part.clients is already checked by the tail scope check.

namespace Program
variable (p : Program n)

def demands : RoleDemand.Scope :=
  match p.occurrences with
  | none => {}
  | some w => ⟨w.sites,w.table,p.roles.needs⟩

def routes : Tail.Package n :=
  ⟨p.names,fun i => (p.decl i).vertex,p.steps,p.fuel,p.frames,p.roles⟩

def Accessible := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).body.clients, p.routes.Entry j

def ready := p.names.all fun i =>
  (p.decl i).body.clients.all fun j => decide ((p.routes.decl j).part.root.getD j = j)

theorem ready_iff : p.ready = true ↔ p.Accessible := by
  simp only [ready,List.all_eq_true,decide_eq_true_eq,Accessible,Tail.Package.Entry]

def resolve := if p.ready then p.routes.resolve else none

def Selected (c : Choices n) := p.Accessible ∧ p.routes.Selected c

theorem resolved (c) : p.resolve = some c ↔ p.Selected c := by
  simp only [Selected,resolve,← ready_iff,← Tail.Package.resolved]
  split <;> simp_all

theorem unique {c d} (hc : p.Selected c) (hd : p.Selected d) : c = d :=
  Option.some.inj (((p.resolved c).mpr hc).symm.trans ((p.resolved d).mpr hd))

def lower (c : Choices n) : Heads.Source where
  names := p.names
  defs i := ⟨(p.decl i).param,(p.decl i).body.lower p.fuel c p.frames⟩
  catalog := p.catalog
  demands := p.demands

def compile := p.resolve.bind fun c => (p.lower c).compile
def boot (jobs : List Nat) := p.resolve.bind fun c => Cells.compile (p.lower c) jobs

theorem built (file) : p.compile = some file ↔
    ∃ c, p.Selected c ∧ (p.lower c).compile = some file := by
  simp only [compile,Option.bind_eq_some_iff,resolved]

theorem started (jobs file) : p.boot jobs = some file ↔
    ∃ c, p.Selected c ∧ Cells.compile (p.lower c) jobs = some file := by
  simp only [boot,Option.bind_eq_some_iff,resolved]

end Program
end Fresh.Interval.UnionFlow.Returns
