import Yulang.GeneralDeclarativeI65I74G06NativeSourcePair499
import Yulang.GeneralDeclarativeI65Reflection365

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 (Compare CompareArguments CompareArgument Listed DeclaredComparison
  reflects_existing_compiler)
open CommonRecursiveNominalIntervals
  (Endpoint Argument Bounds Obligation ContextObligation ResultHolds inspectContext inspectContextObligation
   decomposeContextArguments decomposeContextArgument decomposeArgument inspect_context_nominal
   concatenate_exact result_map_exact result_some append_exact valueChecks rowChecks admitContext
   admit_context_exact compileInContext)
open CommonDeclaredNominalInspection (Registry Parameter)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarativeWitnessSparseIntervals357 (hasLicense visited)
open PresenceNormalForm (Atom)

private def obligationListed499 (s : GeneralDeclarativeHead320.State) (table : Registry)
    (context : Bool) : Obligation Nat → Prop
  | .value a b => ResultHolds (Listed s) (inspectContext table context a b)
  | .row a b => Listed s (.rowLe a b)

private def contextListed499 (s : GeneralDeclarativeHead320.State) (table : Registry)
    (item : ContextObligation Nat) : Prop :=
  obligationListed499 s table item.1 item.2

private theorem nominalInspection499
    {s : GeneralDeclarativeHead320.State} {table : Registry} {context : Bool}
    {name : Nat} {row : List Parameter} {before after : List (Argument Nat)}
    (declared : table[name]? = some row)
    (source : ResultHolds (contextListed499 s table) (decomposeContextArguments context row before after)) :
    ResultHolds (Listed s) (inspectContext table context (.nominal name before) (.nominal name after)) := by
  obtain ⟨obs,built,each⟩ := source
  rw [inspect_context_nominal table context name before after row obs declared built,concatenate_exact]
  simp only [List.forall_mem_map]
  intro o used
  have premise := each o used
  rcases o with ⟨c,step⟩
  cases step with
  | value a b => exact premise
  | row a b => exact (result_some ..).mpr (by simpa [contextListed499,obligationListed499] using premise)

private theorem listInspection499
    {s : GeneralDeclarativeHead320.State} {table : Registry} {context : Bool}
    {p : Parameter} {row : List Parameter} {a b : Argument Nat} {as bs : List (Argument Nat)}
    (h : ResultHolds (obligationListed499 s table (CommonRecursiveNominalIntervals.childContext context p))
      (decomposeArgument (CommonRecursiveNominalIntervals.effectiveParameter context p) a b))
    (t : ResultHolds (contextListed499 s table) (decomposeContextArguments context row as bs)) :
    ResultHolds (contextListed499 s table) (decomposeContextArguments context (p::row) (a::as) (b::bs)) := by
  rw [decomposeContextArguments,append_exact]
  constructor
  · rw [decomposeContextArgument,result_map_exact]
    exact h
  · exact t

theorem g06_declared_comparison_cites_only_original_compiler_leaves499
    {s : GeneralDeclarativeHead320.State} {table : Registry} {context : Bool} {lo hi : Endpoint Nat}
    (read : Compare s table context lo hi) :
    ResultHolds (Listed s) (inspectContext table context lo hi) := by
  refine Compare.rec
    (motive_1 := fun c a b _ => ResultHolds (Listed s) (inspectContext table c a b))
    (motive_2 := fun c ps xs ys _ => ResultHolds (contextListed499 s table) (decomposeContextArguments c ps xs ys))
    (motive_3 := fun c p a b _ => ResultHolds (obligationListed499 s table c) (decomposeArgument p a b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ read
  · intro c a b member
    rw [inspectContext,result_some]
    simpa only [List.mem_singleton,forall_eq,Listed] using member
  · intro c n a b row declared _ paths
    exact nominalInspection499 declared paths
  · intro c
    simp [decomposeContextArguments]
  · intro c p ps a b as bs _ _ head tail
    exact listInspection499 head tail
  · intro c a b _ h
    simpa [decomposeArgument,obligationListed499] using h
  · intro c a b _ h
    simpa [decomposeArgument,obligationListed499] using h
  · intro c a b _ _ _ _ one two three four
    simp [decomposeArgument,valueChecks,Bounds.checks,obligationListed499,one,two,three,four]
  · intro c a b
    simp [decomposeArgument]
  · intro c a b found
    simpa [decomposeArgument,obligationListed499,Listed] using found
  · intro c a b found
    simpa [decomposeArgument,obligationListed499,Listed] using found
  · intro c a b one two three four
    simp [decomposeArgument,rowChecks,Bounds.checks,obligationListed499,Listed,one,two,three,four]
  · intro c a b
    simp [decomposeArgument]

private theorem license_complete499 (e : Environment) (table : Registry)
    (site : Nat × Nat) (legal : GeneralDeclarativeWitnessSparseIntervals357.Legal e table site) :
    hasLicense e table site = true := by
  obtain ⟨use,params,name,listed⟩ := legal
  simp [hasLicense,RetainedFull445.read_use_reconstructs_exact_placement445 use,name,listed]

def checkG06DeclaredComparison499 (e : Environment) (s : GeneralDeclarativeHead320.State)
    (table : Registry) (context : Bool) (lo hi : Endpoint Nat) : Bool :=
  if (visited lo ++ visited hi).all (hasLicense e table) then
    match compileInContext table context lo hi with
    | none => false
    | some rows => rows.all (fun a => decide (a ∈ s.normal.ordinary))
  else false

theorem original_g06_declared_comparison_iff_sparse_compiler_membership499
    (e : Environment) (s : GeneralDeclarativeHead320.State)
    (table : Registry) (context : Bool) (lo hi : Endpoint Nat) :
    checkG06DeclaredComparison499 e s table context lo hi = true ↔
      Nonempty (DeclaredComparison e s table context lo hi) := by
  constructor
  · intro yes
    by_cases licensed : (visited lo ++ visited hi).all (hasLicense e table) = true
    · cases generated : compileInContext table context lo hi with
      | none => simp [checkG06DeclaredComparison499,licensed,generated] at yes
      | some rows =>
        simp only [checkG06DeclaredComparison499,licensed,ite_true,generated,List.all_eq_true,decide_eq_true_eq] at yes
        exact reflects_existing_compiler ⟨fun site here =>
          GeneralDeclarativeWitnessSparseIntervals357.independently_licensed
            (List.all_eq_true.mp licensed site here),rows,generated⟩ yes
    · simp [checkG06DeclaredComparison499,licensed] at yes
  · rintro ⟨proof⟩
    have scope : (visited lo ++ visited hi).all (hasLicense e table) = true :=
      List.all_eq_true.mpr fun site used => license_complete499 e table site (proof.actualSource site used)
    have admittedEndpoints : (admitContext table context lo && admitContext table context hi) = true :=
      Bool.and_eq_true_iff.mpr ⟨(admit_context_exact ..).mpr proof.left,(admit_context_exact ..).mpr proof.right⟩
    obtain ⟨rows,eq,all⟩ := g06_declared_comparison_cites_only_original_compiler_leaves499 proof.compared
    have emitted : compileInContext table context lo hi = some rows := by simp [compileInContext,admittedEndpoints,eq]
    simpa [checkG06DeclaredComparison499,scope,emitted,List.all_eq_true,Listed] using all

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
