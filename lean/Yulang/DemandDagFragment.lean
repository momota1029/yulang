import Yulang.DemandDagPrincipal

/-!
# A syntactic fragment with total graph construction

A variable is either a readable value or a callable resumption. The
distinction survives intervening lets, beta reductions and other handlers.
The grammar does not inspect types, guards, the arena or the builder.
Pair projections in this fragment have an explicit pair as their operand.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {Op K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "E" => Expr Op K (Fin d)
local notation "D" => Table (Fin k ⊕ Nat) d K
local notation "L" => Local (Fin k ⊕ Nat) d K

namespace Fragment

inductive Role where
  | data
  | resume

abbrev Scope := Nat → Option Role

def bind (r : Role) (env : Scope) : Scope
  | 0 => some r
  | i + 1 => env i

inductive Scoped : Scope → E → Prop where
  | var {env : Scope} {i} : env i = some .data → Scoped env (.var i)
  | lit {env b} : Scoped env (.lit b)
  | emptyRecord {env} : Scoped env .emptyRecord
  | pair {env x y} : Scoped env x → Scoped env y → Scoped env (.pair x y)
  | fst {env x y} : Scoped env x → Scoped env y → Scoped env (.fst (.pair x y))
  | snd {env x y} : Scoped env x → Scoped env y → Scoped env (.snd (.pair x y))
  | variant {env l x} : Scoped env x → Scoped env (.variant l x)
  | request {env op x} : Scoped env x → Scoped env (.request op x)
  | boundary {env b x} : Scoped env x → Scoped env (.boundary b x)
  | branch {env g x y} : Scoped env g → Scoped env x → Scoped env y →
      Scoped env (.branch g x y)
  | letE {env x y} : Scoped env x → Scoped (bind .data env) y → Scoped env (.letE x y)
  | beta {env x y} : Scoped env x → Scoped (bind .data env) y → Scoped env (.app (.lam y) x)
  | resume {env : Scope} {i x} : env i = some .resume → Scoped env x →
      Scoped env (.app (.var i) x)
  | handler {env op g x y} : Scoped env g → Scoped (bind .data env) x →
      Scoped (bind .data (bind .resume env)) y → Scoped env (.handler op g x y)

def parameters (n : Nat) : Scope := fun i => if i < n then some .data else none

private def role : L → Role
  | .data _ => .data
  | .resume _ _ => .resume

private def Realizes (env : Scope) (tbl : D) : Prop :=
  ∀ i r, env i = some r → ∃ l, tbl.get i = some l ∧ role l = r

private theorem Realizes.push {env : Scope} {tbl : D} (h : Realizes env tbl) (l : L) :
    Realizes (bind (role l) env) (tbl.push (some l)) := by
  rintro (_ | i) r hit
  · exact ⟨l, by simp [Table.get, Table.push], Option.some.inj hit⟩
  · obtain ⟨w, get, eq⟩ := h i r hit
    exact ⟨w, by rw [Table.get_push, get], eq⟩

private theorem initial (ctx : Locals C) : Realizes (parameters k) (start k ctx) := by
  intro i r hit
  by_cases lt : i < k
  · simp [parameters, lt] at hit
    subst r
    simp [Table.get, start, lt, role]
  · simp [parameters, lt] at hit

end Fragment

abbrev Fragment (n : Nat) (x : E) := Fragment.Scoped (Fragment.parameters n) x

variable [DecidableEq K] {x : Expr Op K (Fin d)}

namespace Fragment

private theorem builds (s : Op → Signature M K) {env : Scope} {tbl : D}
    (h : Scoped env x) (ok : Realizes env tbl) (a : Arena k d K) :
    ∃ b p, build s tbl a x = some (b, p) := by
  induction h generalizing tbl a with
  | var hit =>
    obtain ⟨l, get, eq⟩ := ok _ _ hit
    cases l with
    | data =>
      rw [build, Table.load, get]
      exact ⟨_, _, rfl⟩
    | resume => contradiction
  | lit | emptyRecord => exact ⟨_, _, rfl⟩
  | pair _ _ l r | fst _ _ l r | snd _ _ l r =>
    obtain ⟨b, p, hp⟩ := l ok a
    obtain ⟨c, q, hq⟩ := r ok b
    rw [build, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq]
    exact ⟨_, _, rfl⟩
  | variant _ ih | request _ ih | boundary _ ih =>
    obtain ⟨b, p, hp⟩ := ih ok a
    rw [build, hp]
    exact ⟨_, _, rfl⟩
  | branch _ _ _ g l r =>
    obtain ⟨b, p, hp⟩ := g ok a
    obtain ⟨c, q, hq⟩ := l ok b
    obtain ⟨u, t, ht⟩ := r ok c
    rw [build, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq, ht]
    exact ⟨_, _, rfl⟩
  | letE _ _ l r =>
    obtain ⟨b, p, hp⟩ := l ok a
    obtain ⟨c, q, hq⟩ := r (ok.push (.data p.port.clean)) b
    rw [build, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq]
    exact ⟨_, _, rfl⟩
  | beta _ _ l r =>
    obtain ⟨b, p, hp⟩ := l ok a
    obtain ⟨c, q, hq⟩ := r (ok.push (.data p.port)) b
    rw [build, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq]
    exact ⟨_, _, rfl⟩
  | resume hit _ ih =>
    obtain ⟨l, get, eq⟩ := ok _ _ hit
    cases l with
    | data => contradiction
    | resume =>
      obtain ⟨b, p, hp⟩ := ih ok a
      rw [build, get]
      simp only [Option.bind_eq_bind, Option.bind_some, hp, Local.call]
      exact ⟨_, _, rfl⟩
  | @handler env op _ _ _ _ _ _ g l r =>
    obtain ⟨b, p, hp⟩ := g ok a
    obtain ⟨c, q, hq⟩ := l (ok.push (.data p.port.clean)) b
    have res := ok.push (.resume (Comp.pure M (s op).output) p.port)
    obtain ⟨u, t, ht⟩ := r (res.push (.data (.constant (Comp.pure M (s op).input)))) c
    rw [build, hp]
    simp only [Option.bind_eq_bind, Option.bind_some, hq, arm, ht]
    exact ⟨_, _, rfl⟩

theorem build_total (h : Fragment k x) (s : Op → Signature M K) (ctx : Locals C) :
    ∃ a p, build s (start k ctx) .empty x = some (a, p) :=
  builds s h (initial ctx) .empty

/-- Known outer computations are also readable. Missing entries stay
unavailable and do not change the indices of later captures. -/
def captures (k : Nat) (ctx : Locals C) : Scope := fun i =>
  if i < k then some .data else ctx[i - k]?.join.map fun _ => .data

theorem build_with_captures {ctx : Locals C} (h : Scoped (captures k ctx) x)
    (s : Op → Signature M K) : ∃ a p, build s (start k ctx) .empty x = some (a, p) := by
  refine builds s h ?_ .empty
  intro i r hit
  by_cases lt : i < k
  · exact initial ctx i r (by simpa [parameters, captures, lt] using hit)
  · simp only [captures, ite_eq_right lt] at hit
    obtain ⟨c, get, eq⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨.data (.constant c), by simp [Table.get, start, lt, get], eq⟩

end Fragment

end Yulang.Demand.Interface.Dag
