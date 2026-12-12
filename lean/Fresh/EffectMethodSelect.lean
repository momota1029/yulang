import Fresh.EffectMethodRow
import Yulang.MethodResolution

/-! One dot at SCC finalization. The first tier contains matches already
    established from the receiver. None means its type is still unknown.
    Two distinct hits in any tier must not fall through to another tier. -/
namespace Fresh.Effect.Dot
open Yulang.Methods (select)
open Yulang.MethodResolution (Scope Candidate NoRole candidates mem_candidates)

inductive Direct where
  | field
  | member (owner decl : Nat)
  deriving Repr, DecidableEq

inductive Target where
  | direct (hit : Direct)
  | role (owner decl : Nat)
  | effect (parent decl : Nat)
  | requireField
  deriving Repr, DecidableEq

structure Site where
  name : Nat
  receiver : Option (List Direct)
  roles : Scope
  methods : Nat → Nat → Option Nat

namespace Site
variable (s : Site)

def acts (ps : List Nat) : Scope := ⟨ps,s.methods⟩

/-- Independent reading of the priority rules of §5.8a and §6.4. -/
def Eligible (has : Nat → Prop) : Target → Prop
  | .direct hit => hit ∈ s.receiver.getD []
  | .role r d => s.receiver.getD [] = [] ∧ Candidate s.roles s.name r d
  | .effect p d => s.receiver.getD [] = [] ∧ NoRole s.roles s.name ∧
      has p ∧ s.methods p s.name = some d
  | .requireField => s.receiver = none ∧ NoRole s.roles s.name ∧
      ∀ p, has p → s.methods p s.name = none

def lastTier (ps : List Nat) : List Target :=
  let hits := candidates (s.acts ps) s.name
  if hits = [] then
    if s.receiver.isNone then [.requireField] else []
  else hits.map fun (p,d) => .effect p d

def choices (ps : List Nat) : List Target :=
  let hits := s.receiver.getD []
  if hits = [] then
    let rs := candidates s.roles s.name
    if rs = [] then s.lastTier ps
    else rs.map fun (r,d) => .role r d
  else hits.map .direct

def resolve (ps : List Nat) := select (s.choices ps)

private theorem no_hits (t : Scope) (name) :
    candidates t name = [] ↔ NoRole t name := by
  rw [← Yulang.MethodResolution.missing_candidates]
  cases candidates t name <;> simp [select]
  split <;> simp

private theorem none_visible (ps : List Nat) :
    NoRole (s.acts ps) s.name ↔ ∀ p ∈ ps, s.methods p s.name = none := by
  simp only [NoRole,Candidate,acts]
  constructor
  · intro h p m
    cases eq : s.methods p s.name with
    | none => rfl
    | some d => exact False.elim (h p d ⟨m,eq⟩)
  · rintro h p d ⟨m,e⟩
    rw [h _ m] at e
    contradiction

theorem choices_exact (ps : List Nat) (t : Target) :
    t ∈ s.choices ps ↔ s.Eligible (· ∈ ps) t := by
  simp only [choices,lastTier]
  split
  next nil =>
    split
    next no =>
      have nr := (no_hits ..).mp no
      split
      next empty =>
        have noAct := (s.none_visible ps).mp ((no_hits ..).mp empty)
        cases t with
        | direct => simp [Eligible,nil]
        | role r d => simp [Eligible,nr r d]
        | effect p d =>
          simp only [Eligible]
          split <;> simp only [List.not_mem_nil,List.mem_singleton,reduceCtorEq,false_iff] <;>
            rintro ⟨_,_,m,e⟩ <;> simp [noAct p m] at e
        | requireField => cases h : s.receiver <;> simp [Eligible,nr,h] <;> exact noAct
      next nonempty =>
        have h := mt ((no_hits ..).trans (s.none_visible ps)).mpr nonempty
        cases t with
        | role r d => simp [Eligible,nr r d]
        | _ => simp [Eligible,mem_candidates,Candidate,acts,nil,nr,h]
    next someRole =>
      have nr := mt (no_hits ..).mpr someRole
      cases t <;> simp [Eligible,mem_candidates,nil,nr]
  next nonempty =>
    have known : s.receiver ≠ none := by intro h; simp [h] at nonempty
    cases t <;> simp [Eligible,nonempty,known]

end Site
end Fresh.Effect.Dot
