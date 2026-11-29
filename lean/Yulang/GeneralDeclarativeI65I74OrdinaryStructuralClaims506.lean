import Yulang.GeneralDeclarativeI65I74WholeRowMixedProducer506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralDeclarativeWitnessBound349 (replay check)

mutual
/-- A checked forward path has an exact upper lexical name. Ignore the constructor
row here; this extraction alone is not the original validation. -/
def structuralClaims506 (s : GeneralDeclarativeHead320.State) (m : Mode) (code : Expr) :
    G06ReadWire499 → Option (List OrdinaryKeyClaim506)
  | .capture there _ => match code with
    | .variable n => (replay s there).map fun x => [((n,m),x.upper)]
    | _ => none
  | .unary _ _ child => match code with
    | .variant _ e => structuralClaims506 s m e child
    | _ => none
  | .binary _ _ _ a b => match code with
    | .record _ e f | .join e f => do
      let x ← structuralClaims506 s m e a
      let y ← structuralClaims506 s m f b
      pure (x ++ y)
    | _ => none
  | .app _ forest => match code with
    | .primitive _ es => structuralForestClaims506 s m es forest
    | .nominal _ es => structuralForestClaims506 s .actual es forest
    | _ => none
termination_by structural w => w

def structuralForestClaims506 (s : GeneralDeclarativeHead320.State) (m : Mode) (codes : List Expr) :
    G06ReadForest499 → Option (List OrdinaryKeyClaim506)
  | .nil => match codes with
    | [] => some []
    | _::_ => none
  | .cons _ w ws => match codes with
    | e::es => do
      let a ← structuralClaims506 s m e w
      let b ← structuralForestClaims506 s m es ws
      pure (a++b)
    | [] => none
termination_by structural ws => ws
end

mutual
/-- A successful structural wire uses every lookup of the translated expression,
and its path receipts reconstruct precisely the keys in that accepted capture. -/
theorem original_structural_success_recovers_all_ordered_claims506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (name : Nat)
    (code : Expr) (w : G06ReadWire499)
    (yes : checkG06Read499 s c m name code w = true) :
    structuralLookups506 m code w = logicalLookups506 m code ∧
      structuralClaims506 s m code w =
        some ((logicalLookups506 m code).map (fun q => (q,byMode (c q.1) q.2))) := by
  cases w with
  | capture there back =>
    cases code <;> try contradiction
    rename_i n
    obtain ⟨one,_⟩ := Bool.and_eq_true_iff.mp yes
    cases run : replay s there with
    | none => simp [check,run] at one
    | some x =>
      have needed : decide (x.lower = name ∧ x.upper = byMode (c n) m) = true := by
        simpa [check,run] using one
      have key := (of_decide_eq_true needed).2
      exact ⟨rfl,by simp [structuralClaims506,run,key,logicalLookups506]⟩
  | unary ix child w =>
    cases code <;> try contradiction
    rename_i tag e
    have h := original_structural_success_recovers_all_ordered_claims506 s c m child e w
      (Bool.and_eq_true_iff.mp yes).2
    simpa only [structuralLookups506,logicalLookups506,structuralClaims506] using h
  | binary ix left right wl wr =>
    cases code <;> try contradiction
    all_goals
      rename_i e f
      have yes2 := (Bool.and_eq_true_iff.mp yes).2
      have hl := original_structural_success_recovers_all_ordered_claims506 s c m left e wl
        (Bool.and_eq_true_iff.mp yes2).1
      have hr := original_structural_success_recovers_all_ordered_claims506 s c m right f wr
        (Bool.and_eq_true_iff.mp yes2).2
      simp only [structuralLookups506,logicalLookups506,structuralClaims506,hl.1,hr.1,hl.2,hr.2,
        List.map_append,Bind.bind,Option.bind_some,Option.pure_def,and_self]
  | app ix forest =>
    cases code <;> try contradiction
    · rename_i k es
      exact original_structural_forest_success_recovers_all_ordered_claims506 s c m es forest
        (Bool.and_eq_true_iff.mp yes).2
    · rename_i k es
      exact original_structural_forest_success_recovers_all_ordered_claims506 s c .actual es forest
        (Bool.and_eq_true_iff.mp yes).2
termination_by structural w

theorem original_structural_forest_success_recovers_all_ordered_claims506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (codes : List Expr) (ws : G06ReadForest499)
    (yes : checkG06ReadForest499 s c m codes ws = true) :
    structuralForestLookups506 m codes ws = logicalListLookups506 m codes ∧
      structuralForestClaims506 s m codes ws =
        some ((logicalListLookups506 m codes).map (fun q => (q,byMode (c q.1) q.2))) := by
  cases ws with
  | nil => cases codes <;> first | contradiction | exact ⟨rfl,rfl⟩
  | cons n w ws =>
    cases codes with
    | nil => contradiction
    | cons e es =>
      have split := Bool.and_eq_true_iff.mp yes
      have h := original_structural_success_recovers_all_ordered_claims506 s c m n e w split.1
      have t := original_structural_forest_success_recovers_all_ordered_claims506 s c m es ws split.2
      simp only [structuralForestLookups506,logicalListLookups506,structuralForestClaims506,h.1,t.1,
        h.2,t.2,List.map_append,Bind.bind,Option.bind_some,Option.pure_def,and_self]
termination_by structural ws
end

def recoverEquationClaims506 (s : GeneralDeclarativeHead320.State) (m : Mode) (e : Expr) :
    G06EquationWire499 → Option (List OrdinaryKeyClaim506)
  | .particular row => s.equations[row]?.map (fun eq => orderedOrdinaryClaims506 m e eq.right)
  | .structural w => structuralClaims506 s m e w

theorem accepted_original_equation_recovers_all_literal_keys506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (name : Nat) (e : Expr) (w : G06EquationWire499)
    (yes : checkG06Equation499 s c m name e w = true) :
    equationLookups506 m e w = logicalLookups506 m e ∧
      recoverEquationClaims506 s m e w =
        some ((logicalLookups506 m e).map (fun q => (q,byMode (c q.1) q.2))) := by
  cases w with
  | structural w =>
    exact original_structural_success_recovers_all_ordered_claims506 s c m name e w yes
  | particular row =>
    have eq := checked_g06_read_row_at_exact_index499.mp yes
    exact ⟨rfl,by simp [recoverEquationClaims506,eq,exact_original_logical_rhs_supplies_its_full_ordered_claims506]⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
