import Yulang.GeneralDeclarativeI65I74G21ProjectionFidelity535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (State Origin Request)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open CommonDeclaredNominalInspection (Registry)

def SiteFact (e : Environment) (table : Registry) (parent arity : Nat)
    (left right : Endpoint Nat) (site : Site) : Prop :=
  Nonempty (ModeEvidence e table parent arity site) ∧
  actualArity parent arity left = true ∧ actualArity parent arity right = true ∧
  ∃ a b, atPosition parent site.ordinal left = some a ∧
    atPosition parent site.ordinal right = some b ∧
    physicalKind a = site.parameter.kind ∧ physicalKind b = site.parameter.kind

inductive AuthoredOperand (s : State) (l r : Origin) (parent : Nat) (args : List Pattern)
    (site : Site) : Expr → Prop where
  | binder (n : Nat) (written : args[site.ordinal]? = some (.var n)) :
      AuthoredOperand s l r parent args site (.variable n)
  | rigid (key : Nat) (base : Inference.Base)
      (written : args[site.ordinal]? = some (.app key []))
      (use : Use s.current.environment key 0)
      (sourced : readUse s.current.environment key 0 = some use)
      (mode : use.mode = .primitive (.scalar base))
      (kind : SiteFact s.current.environment s.modes parent args.length l.endpoint r.endpoint site)
      (used : site.parameter.variance ≠ .unused)
      (left : atPosition parent site.ordinal l.endpoint = some (scalarArgument base))
      (right : atPosition parent site.ordinal r.endpoint = some (scalarArgument base)) :
      AuthoredOperand s l r parent args site (.primitive (.scalar base) [])

theorem project_mixed_operand_is_exactly_the_independent_authored_rule
    {s l r parent args site exp} :
    projectMixedOperand s l r parent args site = some exp ↔
      AuthoredOperand s l r parent args site exp := by
  constructor
  · intro ok
    rcases project_operand_preserves_written_variable_or_authorized_scalar ok with
      ⟨n,written,rfl⟩|⟨key,base,written,rfl,accepted⟩
    · exact .binder n written
    · obtain ⟨kind,used,⟨must,writtenAgain,use,read,mode⟩,left,right⟩ :=
        exact_checked_rigid_scalar_scope.mp accepted
      have eq := (Pattern.app.inj writtenAgain).1
      subst must
      exact .rigid key base written use read mode (site_check_exact.mp kind) used left right
  · intro h
    cases h with
    | binder n written =>
      simp [projectMixedOperand,written]
    | rigid key base atSource u got mode kind used left right =>
      have h := exact_checked_rigid_scalar_scope.mpr
        ⟨site_check_exact.mpr kind,used,⟨key,rfl,u,got,mode⟩,left,right⟩
      have read := read_authored_base_is_exact.mpr ⟨u,got,mode⟩
      simp [projectMixedOperand,atSource,read,h]

private theorem mapM_pairs_exact {A B : Type} {f : A → Option B} {xs : List A} {ys : List B} :
    xs.mapM f = some ys ↔ All₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons y ys =>
      constructor
      · intro impossible; cases impossible
      · intro bad; cases bad
  | cons a as ih =>
    cases ys with
    | nil =>
      constructor
      · intro h
        rw [List.mapM_cons] at h
        cases he : f a <;> cases ht : as.mapM f <;> simp [he,ht] at h
      · intro bad; cases bad
    | cons b bs =>
      constructor
      · intro assembled
        rw [List.mapM_cons] at assembled
        cases head : f a with
        | none => simp [head] at assembled
        | some one =>
          cases tail : as.mapM f with
          | none => simp [head,tail] at assembled
          | some rest =>
            have eq : one :: rest = b :: bs := by simpa [head,tail] using assembled
            cases eq
            exact .cons head (ih.mp tail)
      · intro h
        cases h with
        | cons head tail =>
          rw [List.mapM_cons]
          simp [head,ih.mpr tail]

private theorem transfer_pairs {A B : Type} {p q : A → B → Prop} {as bs}
    (move : ∀ a b, p a b → q a b) (xs : All₂ p as bs) : All₂ q as bs := by
  induction xs with
  | nil => exact .nil
  | cons head tail ih => exact .cons (move _ _ head) ih

theorem checked_projection_operands_equiv_independent_authority
    {s l r parent args tape operands} :
    tape.mapM (projectMixedOperand s l r parent args) = some operands ↔
      All₂ (AuthoredOperand s l r parent args) tape operands := by
  rw [mapM_pairs_exact]
  exact ⟨transfer_pairs (fun _ _ h => project_mixed_operand_is_exactly_the_independent_authored_rule.mp h),
    transfer_pairs (fun _ _ h => project_mixed_operand_is_exactly_the_independent_authored_rule.mpr h)⟩

def AuthoredFlatProjection (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) (out : Expr) : Prop :=
  ∃ (a : OriginalKindInput s q w) (key : Nat) (args : List Pattern) (ops : List Expr),
    readOriginalKindInput s q w = some a ∧ a.written = .app key args ∧
    checkTape s.current.environment s.modes key args.length a.left.endpoint a.right.endpoint tape = true ∧
    All₂ (AuthoredOperand s a.left a.right key args) tape ops ∧ out = .nominal key ops

theorem the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule
    {s q w tape out} :
    projectOriginalMixedHead s q w tape = some out ↔ AuthoredFlatProjection s q w tape out := by
  constructor
  · intro valid
    obtain ⟨a⟩ := positive_projection_has_exact_original_assembly valid
    exact ⟨a.input,a.key,a.args,a.emitted,a.readback,a.written,a.kindCheck,
      checked_projection_operands_equiv_independent_authority.mp a.run,a.result⟩
  · rintro ⟨a,key,args,ops,read,written,kinds,paired,result⟩
    have run := checked_projection_operands_equiv_independent_authority.mpr paired
    simp [projectOriginalMixedHead,read,written,kinds,run,result]

end Yulang.G21OriginalKind535
