import Fresh.NominalLayout
import Fresh.UnionPacked

/-! Fuse the consumer of a named enum with its construction. The tag is
    known at each leaf, not necessarily at the root. All rows, including
    shadowed ones, constrain the common return type. Only the chosen row
    runs. Each row body is a unary definition in the same recursive module. -/
namespace Fresh.Interval.UnionFlow.Cases
open Fresh.Effect.Branch.Nominal (Decl Key Arm select Covers covers covers_exact)
abbrev Row := Arm Nat

inductive Input where
  | make (k : Key) (arg : Option Expr)
  | branch (test : Expr) (yes no : Input)

structure Site where
  decl : Decl
  rows : List Row
  input : Input
  first : Nat
  out : Nat

def Input.Fits (d : Decl) : Input → Prop
  | .make k a => ∃ p, d.field k = some p ∧ p.isSome = a.isSome
  | .branch _ l r => l.Fits d ∧ r.Fits d

def Input.fits (d : Decl) : Input → Bool
  | .make k a => (d.field k).any fun p => p.isSome == a.isSome
  | .branch _ l r => l.fits d && r.fits d

theorem Input.fits_iff (d t) : fits d t = true ↔ Fits d t := by
  induction t with
  | make k a => cases h : d.field k <;> simp [Fits,fits,h]
  | branch => simp only [Fits,fits,Bool.and_eq_true, *]

namespace Site
variable (s : Site)

def Valid := s.decl.Valid ∧ Covers s.decl s.rows ∧
  (∀ r ∈ s.rows, ∃ p, s.decl.field r.key = some p) ∧ s.input.Fits s.decl

def valid := s.decl.valid && covers s.decl s.rows &&
  s.rows.all (fun r => (s.decl.field r.key).isSome) && s.input.fits s.decl

theorem valid_iff : s.valid = true ↔ s.Valid := by
  simp only [valid,Valid,Bool.and_eq_true,Decl.valid_exact,covers_exact,
    List.all_eq_true,Option.isSome_iff_exists,Input.fits_iff,and_assoc]

/-- A fresh interval per declaration parameter at each use. Nullary
    constructors share a separate bit, inaccessible to the arm source. -/
def center (p : Option Nat) := s.first + p.getD s.decl.arity

def param (k : Key) := (s.decl.field k).join

def request (r : Row) : ArmUse :=
  ⟨r.body,s.center (s.param r.key),(s.param r.key).isNone⟩

def Arms (use : Accept) (t : Env Base) :=
  ∀ r ∈ s.rows, ∀ p, s.decl.field r.key = some p →
    (p = none → t (s.center p) .bool) ∧ use r.body (t (s.center p)) (t s.out)

theorem all_arms (ok : s.Valid) (use t) :
    (∀ u ∈ s.rows.map s.request, u.Check use t s.out) ↔ s.Arms use t := by
  simp only [List.forall_mem_map,Arms]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro m
  obtain ⟨p,h⟩ := ok.2.2.1 r m
  simp [request,param,h,ArmUse.Check]

def target (k : Key) := ((select s.rows k).map Arm.body).getD 0

theorem selected {k p} (ok : s.Valid) (field : s.decl.field k = some p)
    {use t} (arms : s.Arms use t) :
    (p = none → t (s.center p) .bool) ∧ use (s.target k) (t (s.center p)) (t s.out) := by
  obtain ⟨r,m,h,eq⟩ := ok.2.1.lookup field
  simp only [target,h,Option.map_some,Option.getD_some]
  exact arms r m p (eq.symm ▸ field)

def InputTyped (use : Accept) (t : Env Base) (ns : List Nat) : Input → Prop
  | .make _ none => True
  | .make k (some a) => Typed use t ns a ∧ Sub (t a.slot) (t (s.center (s.param k)))
  | .branch c l r => Typed use t ns c ∧ Sub (t c.slot) (atom .bool) ∧
      InputTyped use t ns l ∧ InputTyped use t ns r

def Check (use t ns) := s.Arms use t ∧ s.InputTyped use t ns s.input

def tree : Input → Expr
  | .make k a =>
    let i := s.center (s.param k)
    .call s.out (s.target k) (match a with
      | some x => .cover i [] x
      | none => .lit i (.bit false))
  | .branch c a b => .branch s.out c (tree a) (tree b)

def lower := Expr.cover s.out (s.rows.map s.request) (s.tree s.input)

theorem slot (a) : (s.tree a).slot = s.out := by cases a <;> rfl

theorem tree_typed (ok : s.Valid) (use t ns) (arms : s.Arms use t)
    {a} (fits : Input.Fits s.decl a) :
    Typed use t ns (s.tree a) ↔ s.InputTyped use t ns a := by
  induction a with
  | branch c a b ia ib =>
    simp only [tree,Typed,InputTyped,ia fits.1,ib fits.2,slot,join_eq]
    simp [Sub]
  | make k a =>
    obtain ⟨p,h,eq⟩ := fits
    obtain ⟨unit,call⟩ := s.selected ok h arms
    cases a with
    | none =>
      cases p with
      | none => simp [tree,Typed,InputTyped,param,h,unit rfl,call,Value.kind,Expr.slot]
      | some => contradiction
    | some a => simp [tree,Typed,InputTyped,param,h,call,Expr.slot]

theorem check_iff (ok : s.Valid) (use t ns) :
    Typed use t ns s.lower ↔ s.Check use t ns := by
  rw [lower,Typed,s.all_arms ok,slot,Check]
  exact ⟨fun ⟨h,_,arms⟩ => ⟨arms,(s.tree_typed ok _ _ _ arms ok.2.2.2).mp h⟩,
    fun ⟨arms,h⟩ => ⟨(s.tree_typed ok _ _ _ arms ok.2.2.2).mpr h,fun _ => id,arms⟩⟩

/-- Reference semantics builds the constructor, looks up the first arm
    by its nominal key and supplies the payload exactly once. -/
def dispatch (f : Runner) (k : Key) (v : Option Value) : Outcome :=
  match select s.rows k with
  | some r => f r.body (v.getD (.bit false))
  | none => .stuck

def run (f : Runner) (store : Store) : Input → Outcome
  | .make k none => s.dispatch f k none
  | .make k (some e) => (eval f store e).bind fun v => s.dispatch f k (some v)
  | .branch c a b => (eval f store c).bind fun v =>
      choose v (fun _ => run f store a) (fun _ => run f store b)

theorem tree_eval (ok : s.Valid) (f store) {a} (fits : Input.Fits s.decl a) :
    eval f store (s.tree a) = s.run f store a := by
  induction a with
  | branch _ _ _ ia ib => simp only [tree,run,eval,ia fits.1,ib fits.2]
  | make k a =>
    obtain ⟨p,h,_⟩ := fits
    obtain ⟨_,_,hit,_⟩ := ok.2.1.lookup h
    cases a <;> simp only [tree,run,eval,dispatch,target,hit] <;> rfl

theorem evaluation (ok : s.Valid) (f store) :
    eval f store s.lower = s.run f store s.input := s.tree_eval ok f store ok.2.2.2

end Site

/-- Weight includes the expressions in tests and payloads. The case
    contributes two units per row even if a row is shadowed. -/
def Input.weight : Input → Nat
  | .make _ none => 2
  | .make _ (some e) => e.nodes + 2
  | .branch c a b => c.nodes + a.weight + b.weight + 1

theorem Site.tree_nodes (s : Site) (a) : (s.tree a).nodes = a.weight := by
  induction a with
  | make _ a => cases a <;> rfl
  | branch => simp only [tree,Expr.nodes,Input.weight, *]

theorem Site.nodes (s : Site) :
    s.lower.nodes = s.input.weight + 2 * s.rows.length + 1 := by
  simp only [lower,Expr.nodes,tree_nodes,List.length_map]

def Site.validate (s : Site) : Option { c : Site // c.Valid } :=
  if h : s.valid then some ⟨s,s.valid_iff.mp h⟩ else none

theorem Site.validate_iff (s : Site) : s.validate.isSome = true ↔ s.Valid := by
  unfold validate
  rw [← s.valid_iff]
  split <;> simp_all

end Fresh.Interval.UnionFlow.Cases
