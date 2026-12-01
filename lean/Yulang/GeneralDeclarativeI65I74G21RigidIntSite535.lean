import Yulang.GeneralDeclarativeI65I74G21OrderedKindTape535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralDeclarationPatterns (Pattern)

def intArgument : Argument Nat := .inl (.point (.ordinary (.base .int)))

def isIntArgument : Argument Nat → Bool
  | .inl (.point (.ordinary (.base .int))) => true
  | _ => false

theorem is_int_argument_iff (a : Argument Nat) :
    isIntArgument a = true ↔ a = intArgument := by
  constructor
  · intro h
    cases a with
    | inr p => simp [isIntArgument] at h
    | inl p =>
      cases p with
      | interval => simp [isIntArgument] at h
      | point e =>
        cases e with
        | nominal => simp [isIntArgument] at h
        | ordinary t =>
          cases t with
          | base b => cases b <;> simp_all [isIntArgument,intArgument]
          | _ => simp [isIntArgument] at h
  · rintro rfl
    rfl

def authenticPrimitiveInt (e : Environment) (key : Nat) : Bool :=
  match readUse e key 0 with
  | some u =>
    match u.mode with
    | .primitive (.scalar .int) => true
    | _ => false
  | _ => false

theorem authentic_primitive_int_exact {e key} (ok : authenticPrimitiveInt e key = true) :
    ∃ u : Use e key 0, readUse e key 0 = some u ∧ u.mode = .primitive (.scalar .int) := by
  unfold authenticPrimitiveInt at ok
  cases hr : readUse e key 0 with
  | none => simp [hr] at ok
  | some u =>
    refine ⟨u,rfl,?_⟩
    cases hm : u.mode with
    | declared => simp [hr,hm] at ok
    | invariant => simp [hr,hm] at ok
    | primitive a =>
      cases a with
      | scalar b => cases b <;> simp_all
      | _ => simp [hr,hm] at ok

def checkIntTriple (e : Environment) (written : Pattern) (left right : Option (Argument Nat)) : Bool :=
  match written, left, right with
  | .app prim [], some a, some b => authenticPrimitiveInt e prim && isIntArgument a && isIntArgument b
  | _,_,_ => false

/-- Positive receipt only: exact two literal native point children.
Missing data and unsupported interval or variable syntax are not
negative matching results. Unused children are not inspected. -/
def checkIntSite (e : Environment) (table : Registry) (key arity : Nat)
    (left right : Endpoint Nat) (site : Site) (written : Pattern) : Bool :=
  checkSite e table key arity left right site && (site.parameter.variance != .unused) &&
    checkIntTriple e written (atPosition key site.ordinal left) (atPosition key site.ordinal right)

theorem checked_int_site_retains_authored_primitive_and_both_literals
    {e table key arity left right site written}
    (ok : checkIntSite e table key arity left right site written = true) :
    checkSite e table key arity left right site = true ∧ site.parameter.variance ≠ .unused ∧
      ∃ p, ∃ u : Use e p 0, written = .app p [] ∧ readUse e p 0 = some u ∧
        u.mode = .primitive (.scalar .int) ∧
        atPosition key site.ordinal left = some intArgument ∧
        atPosition key site.ordinal right = some intArgument := by
  obtain ⟨test,matched⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mode,used⟩ := Bool.and_eq_true_iff.mp test
  have notUnused : site.parameter.variance ≠ .unused := by
    intro h
    rw [h] at used
    exact Bool.noConfusion used
  refine ⟨mode,notUnused,?_⟩
  cases written with
  | var => simp [checkIntTriple] at matched
  | app p ps =>
    cases ps with
    | cons => simp [checkIntTriple] at matched
    | nil =>
      cases hx : atPosition key site.ordinal left with
      | none => simp [checkIntTriple,hx] at matched
      | some a =>
        cases hy : atPosition key site.ordinal right with
        | none => simp [checkIntTriple,hx,hy] at matched
        | some b =>
          rw [hx,hy] at matched
          change (authenticPrimitiveInt e p && isIntArgument a && isIntArgument b) = true at matched
          obtain ⟨xy,bb⟩ := Bool.and_eq_true_iff.mp matched
          obtain ⟨px,aa⟩ := Bool.and_eq_true_iff.mp xy
          obtain ⟨u,found,authored⟩ := authentic_primitive_int_exact px
          exact ⟨p,u,rfl,found,authored,congrArg some ((is_int_argument_iff a).mp aa),
            congrArg some ((is_int_argument_iff b).mp bb)⟩
  | _ => simp [checkIntTriple] at matched

end Yulang.G21OriginalKind535
