import Yulang.SymbolicJudgement

/-!
# A finite signature for direct calls

There is one slot per formal input. A repeated input has one reachability
bit and a single cap, the meet of all its requirements. Each application
gets its own valuation. Only checks against ground caps and residuals with
a fixed truth value are projected here.
-/
namespace Yulang.DirectSignature

open SymbolicJudgement

local infix:50 " ⊑ " => Domain.le

class Algebra (T : Type) [Domain T] where
  bot : T
  top : T
  meet : T → T → T
  test : T → T → Bool
  bot_le : ∀ t, bot ⊑ t
  le_top : ∀ t, t ⊑ top
  le_meet : ∀ t a b, t ⊑ meet a b ↔ t ⊑ a ∧ t ⊑ b
  test_iff : ∀ a b, test a b = true ↔ a ⊑ b

open Algebra

structure Output (n : Nat) (T : Type) where
  base : T
  reach : Vector Bool n

structure Needs (n : Nat) (T : Type) where
  valid : Bool
  caps : Vector T n

structure Sig (n : Nat) (T : Type) where
  out : Output n T
  needs : Needs n T

variable {m n : Nat} {T R : Type} [Domain T]
local notation "V" => Value (Fin n) T

private def ground : V → Option T
  | .port _ => none
  | .lit t => some t
  | .join a b => (ground a).bind fun x => (ground b).map (Domain.join x)

private theorem ground_eq (ρ : Fin n → T) (x : V) {t} (h : ground x = some t) :
    x.read ρ = t := by
  induction x generalizing t with
  | port => contradiction
  | lit => exact Option.some.inj h
  | join a b left right =>
    simp only [ground, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h
    rw [Value.read, left ha, right hb]

def Output.fixed (t : T) : Output n T := ⟨t, Vector.replicate n false⟩

def Output.merge (p q : Output n T) : Output n T :=
  ⟨Domain.join p.base q.base, Vector.ofFn fun i => p.reach[i.val] || q.reach[i.val]⟩

def Output.read (ρ : Fin n → T) (p : Output n T) : T :=
  (List.finRange n).foldr
    (fun i t => if p.reach[i.val] then Domain.join (ρ i) t else t) p.base

theorem Output.read_le (ρ : Fin n → T) (p : Output n T) (z : T) :
    p.read ρ ⊑ z ↔ p.base ⊑ z ∧ ∀ i : Fin n, p.reach[i.val] = true → ρ i ⊑ z := by
  let f (i : Fin n) (t : T) := if p.reach[i.val] then Domain.join (ρ i) t else t
  have aux (xs : List (Fin n)) : xs.foldr f p.base ⊑ z ↔
      p.base ⊑ z ∧ ∀ i ∈ xs, p.reach[i.val] = true → ρ i ⊑ z := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldr_cons, List.forall_mem_cons]
      cases h : p.reach[i.val] <;> simp [f, h, Domain.join_le, ih, and_left_comm]
  simpa only [List.mem_finRange, true_implies, f, read] using aux (List.finRange n)

theorem Output.merge_le (ρ : Fin n → T) (p q : Output n T) (z : T) :
    (p.merge q).read ρ ⊑ z ↔ p.read ρ ⊑ z ∧ q.read ρ ⊑ z := by
  simp only [read_le, merge, Vector.getElem_ofFn, Domain.join_le, Bool.or_eq_true,
    or_imp, forall_and]
  exact and_and_and_comm

def Needs.Holds (ρ : Fin n → T) (p : Needs n T) : Prop :=
  p.valid = true ∧ ∀ i, ρ i ⊑ p.caps[i.val]

variable [Algebra T]

def output : V → Output n T
  | .port i => ⟨bot, Vector.ofFn fun j => decide (j = i)⟩
  | .lit t => .fixed t
  | .join a b => (output a).merge (output b)

theorem output_le (ρ : Fin n → T) (x : V) (z : T) :
    (output x).read ρ ⊑ z ↔ x.read ρ ⊑ z := by
  induction x with
  | port i => simp [output, Output.read_le, bot_le, Value.read]
  | lit t => simp [output, Output.read_le, Output.fixed, Value.read]
  | join a b ha hb => rw [output, Output.merge_le, ha, hb, Value.read, Domain.join_le]

def Needs.fixed (b : Bool) : Needs n T := ⟨b, Vector.replicate n top⟩

def Needs.check (p : Output n T) (t : T) : Needs n T :=
  ⟨test p.base t, Vector.ofFn fun i => if p.reach[i.val] then t else top⟩

def Needs.both (p q : Needs n T) : Needs n T :=
  ⟨p.valid && q.valid, Vector.ofFn fun i => meet p.caps[i.val] q.caps[i.val]⟩

theorem Needs.fixed_iff (ρ : Fin n → T) (b : Bool) :
    (fixed b).Holds ρ ↔ b = true := by simp [fixed, Holds, le_top]

theorem Needs.check_iff (ρ : Fin n → T) (p : Output n T) (t : T) :
    (check p t).Holds ρ ↔ p.read ρ ⊑ t := by
  simp only [Holds, check, Output.read_le, test_iff, Vector.getElem_ofFn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  cases p.reach[i.val] <;> simp [le_top]

theorem Needs.both_iff (ρ : Fin n → T) (p q : Needs n T) :
    (p.both q).Holds ρ ↔ p.Holds ρ ∧ q.Holds ρ := by
  simp only [Holds, both, Bool.and_eq_true, Vector.getElem_ofFn, le_meet, forall_and]
  exact and_and_and_comm

def projectGuard (fixed : R → Bool) : Guard (Fin n) T R → Option (Needs n T)
  | .yes => some (.fixed true)
  | .residual r => some (.fixed (fixed r))
  | .check a cap => (ground cap).map (Needs.check (output a))
  | .both a b => (projectGuard fixed a).bind fun p => (projectGuard fixed b).map p.both

theorem guard_iff (fixed : R → Bool) (ρ : Fin n → T) (g : Guard (Fin n) T R)
    {p} (h : projectGuard fixed g = some p) :
    p.Holds ρ ↔ g.Holds ρ (fun r _ => fixed r = true) := by
  induction g generalizing p with
  | yes | residual =>
    simp only [projectGuard, Option.some.injEq] at h
    subst p
    simp [Needs.fixed_iff, Guard.Holds]
  | check a cap =>
    simp only [projectGuard, Option.map_eq_some_iff] at h
    obtain ⟨_, hc, rfl⟩ := h
    rw [Needs.check_iff, output_le, Guard.Holds, ground_eq ρ cap hc]
  | both a b ha hb =>
    simp only [projectGuard, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    rw [Needs.both_iff, ha h₁, hb h₂, Guard.Holds]

def Sig.accepts (s : Sig n T) (ρ : Fin n → T) (z : T) : Bool :=
  s.needs.valid && (List.finRange n).all (fun i => test (ρ i) s.needs.caps[i.val]) &&
    test (s.out.read ρ) z

theorem Sig.accepts_iff (s : Sig n T) (ρ : Fin n → T) (z : T) :
    s.accepts ρ z = true ↔ s.needs.Holds ρ ∧ s.out.read ρ ⊑ z := by
  simp [accepts, Needs.Holds, List.all_eq_true, test_iff]

def project (fixed : R → Bool) (env : Nat → V) (e : Expr (Fin n) T R) : Option (Sig n T) :=
  let code := compile env e
  (projectGuard fixed code.guard).map fun p => ⟨output code.out, p⟩

theorem project_iff {fixed : R → Bool} {env : Nat → V} {e : Expr (Fin n) T R}
    {s : Sig n T} (h : project fixed env e = some s) (ρ : Fin n → T) (z : T) :
    s.accepts ρ z = true ↔
      Fresh ρ (fun r _ => fixed r = true) (readEnv ρ env) e z := by
  obtain ⟨p, ok, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Sig.accepts_iff, compile_iff, guard_iff fixed ρ _ ok, output_le]

/-- Pull a result cap back to all inputs before their values are known. -/
def Sig.require (s : Sig n T) (z : T) : Needs n T :=
  s.needs.both (.check s.out z)

theorem Sig.require_iff (s : Sig n T) (z : T) (ρ : Fin n → T) :
    (s.require z).Holds ρ ↔ s.accepts ρ z = true := by
  rw [require, Needs.both_iff, Needs.check_iff, accepts_iff]

def Sig.choose (x y : Sig n T) : Sig n T :=
  ⟨x.out.merge y.out, x.needs.both y.needs⟩

theorem Sig.choose_iff (x y : Sig n T) (ρ : Fin n → T) (z : T) :
    (x.choose y).accepts ρ z = true ↔ x.accepts ρ z = true ∧ y.accepts ρ z = true := by
  simp only [choose, accepts_iff, Needs.both_iff, Output.merge_le]
  exact and_and_and_comm

namespace Sig

variable (f : Sig m T) (args : Fin m → Sig n T)

/-- A formal absent from the result still requires checking the argument
and enforcing its cap. Only the contribution to the result is conditional. -/
private def attach (i : Fin m) (rest : Sig n T) : Sig n T :=
  let a := args i
  ⟨if f.out.reach[i.val] then a.out.merge rest.out else rest.out,
   (a.needs.both (.check a.out f.needs.caps[i.val])).both rest.needs⟩

def call : Sig n T :=
  (List.finRange m).foldr (attach f args) ⟨.fixed f.out.base, .fixed f.needs.valid⟩

private theorem attach_iff (i : Fin m) (rest : Sig n T) (ρ : Fin n → T) (z : T) :
    (attach f args i rest).accepts ρ z = true ↔
      ((args i).accepts ρ f.needs.caps[i.val] = true ∧
        (f.out.reach[i.val] = true → (args i).out.read ρ ⊑ z)) ∧
      rest.accepts ρ z = true := by
  cases h : f.out.reach[i.val] <;>
    simp [attach, h, accepts_iff, Needs.both_iff, Needs.check_iff, Output.merge_le,
      and_assoc, and_left_comm, and_comm]

theorem call_checks (ρ : Fin n → T) (z : T) :
    (f.call args).accepts ρ z = true ↔ f.needs.valid = true ∧ f.out.base ⊑ z ∧
      ∀ i, (args i).accepts ρ f.needs.caps[i.val] = true ∧
        (f.out.reach[i.val] = true → (args i).out.read ρ ⊑ z) := by
  have aux (xs : List (Fin m)) :
      (xs.foldr (attach f args) ⟨.fixed f.out.base, .fixed f.needs.valid⟩).accepts ρ z = true ↔
        f.needs.valid = true ∧ f.out.base ⊑ z ∧
        ∀ i ∈ xs, (args i).accepts ρ f.needs.caps[i.val] = true ∧
          (f.out.reach[i.val] = true → (args i).out.read ρ ⊑ z) := by
    induction xs with
    | nil => simp [accepts_iff, Needs.fixed_iff, Output.read_le, Output.fixed]
    | cons i xs ih =>
      rw [List.foldr_cons, attach_iff, ih, List.forall_mem_cons]
      simp only [and_assoc, and_left_comm]
  simpa only [call, List.mem_finRange, true_implies] using aux (List.finRange m)

/-- One value per argument suffices for all uses of a formal.
Each call quantifies its own assignment. -/
theorem call_iff (ρ : Fin n → T) (z : T) :
    (f.call args).accepts ρ z = true ↔
      ∃ σ : Fin m → T, (∀ i, (args i).accepts ρ (σ i) = true) ∧ f.accepts σ z = true := by
  rw [call_checks]
  simp only [accepts_iff, Needs.Holds, fun σ => Output.read_le σ f.out z]
  constructor
  · rintro ⟨valid, base, all⟩
    exact ⟨fun i => (args i).out.read ρ, fun i => ⟨(all i).1.1, Domain.refl _⟩,
      ⟨valid, fun i => (all i).1.2⟩, base, fun i => (all i).2⟩
  · rintro ⟨σ, actual, ⟨valid, caps⟩, base, reached⟩
    refine ⟨valid, base, fun i => ?_⟩
    exact ⟨⟨(actual i).1, Domain.trans (actual i).2 (caps i)⟩,
      fun h => Domain.trans (actual i).2 (reached i h)⟩

end Sig

theorem direct_iff {fixed : R → Bool} {params : Nat → Value (Fin m) T}
    {body : Expr (Fin m) T R} {env : Nat → V} {xs : Fin m → Expr (Fin n) T R}
    {f : Sig m T} {args : Fin m → Sig n T}
    (head : project fixed params body = some f)
    (actual : ∀ i, project fixed env (xs i) = some (args i)) (ρ : Fin n → T) (z : T) :
    (f.call args).accepts ρ z = true ↔ ∃ σ : Fin m → T,
      (∀ i, Fresh ρ (fun r _ => fixed r = true) (readEnv ρ env) (xs i) (σ i)) ∧
      Fresh σ (fun r _ => fixed r = true) (readEnv σ params) body z := by
  simp only [Sig.call_iff, project_iff head, fun i => project_iff (actual i)]

end Yulang.DirectSignature
