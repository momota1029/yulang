import Yulang.GeneralDeclarativeWitnessConstructorModes357
import Yulang.CommonRecursiveNominalIntervals

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G21OriginalKind535
open CommonDeclaredNominalInspection (Kind Parameter Registry)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse targetKind)

def physicalKind (a : Argument Nat) : Kind :=
  match a with
  | .inl _ => .value
  | .inr _ => .row

def atPosition (key i : Nat) (e : Endpoint Nat) : Option (Argument Nat) :=
  match e with
  | .nominal found args => if found = key then args[i]? else none
  | .ordinary _ => none

def actualArity (key arity : Nat) (e : Endpoint Nat) : Bool :=
  match e with
  | .nominal found args => decide (found = key ∧ args.length = arity)
  | .ordinary _ => false

structure Site where
  ordinal : Nat
  parameter : Parameter
  deriving DecidableEq

def physMatches (key arity : Nat) (left right : Endpoint Nat) (site : Site) : Bool :=
  actualArity key arity left && actualArity key arity right &&
  match atPosition key site.ordinal left, atPosition key site.ordinal right with
  | some a, some b => decide (physicalKind a = site.parameter.kind ∧ physicalKind b = site.parameter.kind)
  | _, _ => false

def declaredAt (e : Environment) (table : Registry) (key arity i : Nat) : Option Parameter := do
  let use ← readUse e key arity
  match use.mode with
  | .declared params =>
    if table[key]? = some params then params[i]? else none
  | _ => none

def checkSite (e : Environment) (table : Registry) (key arity : Nat)
    (left right : Endpoint Nat) (site : Site) : Bool :=
  decide (declaredAt e table key arity site.ordinal = some site.parameter) &&
    physMatches key arity left right site

structure ModeEvidence (e : Environment) (table : Registry) (key arity : Nat) (site : Site) where
  use : Use e key arity
  params : List Parameter
  reader : readUse e key arity = some use
  decoded : use.mode = .declared params
  installed : table[key]? = some params
  ordinal : params[site.ordinal]? = some site.parameter

theorem declaredAt_exact {e table key arity site} :
    declaredAt e table key arity site.ordinal = some site.parameter ↔
      Nonempty (ModeEvidence e table key arity site) := by
  constructor
  · intro ok
    unfold declaredAt at ok
    cases h : readUse e key arity with
    | none => simp [h] at ok
    | some use =>
      cases k : use.mode with
      | primitive => simp [h,k] at ok
      | invariant => simp [h,k] at ok
      | declared ps =>
        by_cases valid : table[key]? = some ps
        · exact ⟨⟨use,ps,h,k,valid,by simpa [h,k,valid] using ok⟩⟩
        · simp [h,k,valid] at ok
  · rintro ⟨r⟩
    simp [declaredAt,r.reader,r.decoded,r.installed,r.ordinal]

theorem actual_constructor_kind_at_checked_ordinal {e table key arity site}
    (r : ModeEvidence e table key arity site) :
    r.use.declared.parameters[site.ordinal]? = some (targetKind site.parameter.kind) ∧
      r.use.current.parameters[site.ordinal]? = some (targetKind site.parameter.kind) := by
  have h := r.use.kinded
  rw [r.decoded] at h
  change r.use.declared.parameters = r.params.map (targetKind ∘ Parameter.kind) at h
  have matched : r.use.declared.parameters[site.ordinal]? = some (targetKind site.parameter.kind) := by
    rw [h,List.getElem?_map,r.ordinal]
    rfl
  exact ⟨matched,by rw [r.use.sameLayout]; exact matched⟩

theorem physical_site_exact {key arity left right site} :
    physMatches key arity left right site = true ↔
      actualArity key arity left = true ∧ actualArity key arity right = true ∧
      ∃ a b, atPosition key site.ordinal left = some a ∧ atPosition key site.ordinal right = some b ∧
        physicalKind a = site.parameter.kind ∧ physicalKind b = site.parameter.kind := by
  cases al : atPosition key site.ordinal left <;>
    cases ar : atPosition key site.ordinal right <;>
    simp [physMatches,al,ar,and_assoc]

theorem site_check_exact {e table key arity left right site} :
    checkSite e table key arity left right site = true ↔
      Nonempty (ModeEvidence e table key arity site) ∧
      actualArity key arity left = true ∧ actualArity key arity right = true ∧
      ∃ a b, atPosition key site.ordinal left = some a ∧ atPosition key site.ordinal right = some b ∧
        physicalKind a = site.parameter.kind ∧ physicalKind b = site.parameter.kind := by
  simp only [checkSite,Bool.and_eq_true_iff,decide_eq_true_eq,declaredAt_exact,physical_site_exact]

theorem two_accepted_claims_at_the_same_ordinal_have_the_same_parameter
    {e table key arity left right} {a b : Site} (pos : a.ordinal = b.ordinal)
    (x : checkSite e table key arity left right a = true)
    (y : checkSite e table key arity left right b = true) : a.parameter = b.parameter := by
  have p := of_decide_eq_true (Bool.and_eq_true_iff.mp x).1
  have q := of_decide_eq_true (Bool.and_eq_true_iff.mp y).1
  rw [pos] at p
  exact Option.some.inj (p.symm.trans q)

end Yulang.G21OriginalKind535
