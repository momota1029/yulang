import Yulang.GeneralDeclarativeI65I74G06NativeDeep499
import Yulang.GeneralDeclarativeI65I74NativeDeepShape504


set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarativeWitnessSparseIntervals357 (names)
open GeneralDeclarativeWitnessModeCoverage357 (pattern pattern_exact)
open G06Scope498

/-- A structural receipt records the original ordered leaves exactly once.
Obtaining it does not assert that any capture realizes the leaves. -/
structure NativeBindingObligations505 (s : GeneralDeclarativeI65.State)
    (F : (Nat → Capture) → List Binding → Type) where
  leaves : List Binding
  reify : ∀ capture, (∀ b ∈ leaves, Binding.Source s capture b) → Nonempty (F capture leaves)

namespace NativeBindingObligations505
variable {s : GeneralDeclarativeI65.State}
variable {F G H : (Nat → Capture) → List Binding → Type}

def trivial (d : ∀ c, F c []) : NativeBindingObligations505 s F :=
  ⟨[],fun c _ => ⟨d c⟩⟩

def single (b : Binding) (d : ∀ c, Binding.Source s c b → F c [b]) :
    NativeBindingObligations505 s F :=
  ⟨[b],fun c support => ⟨d c (support b List.mem_cons_self)⟩⟩

def double (b₁ b₂ : Binding) (d : ∀ c, Binding.Source s c b₁ → Binding.Source s c b₂ →
    F c [b₁,b₂]) : NativeBindingObligations505 s F :=
  ⟨[b₁,b₂],fun c support => ⟨d c (support b₁ List.mem_cons_self)
    (support b₂ (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩

def transform (r : NativeBindingObligations505 s F)
    (d : ∀ c bs, F c bs → G c bs) : NativeBindingObligations505 s G :=
  ⟨r.leaves,fun c support => by
    obtain ⟨required⟩ := r.reify c support
    exact ⟨d c r.leaves required⟩⟩

def concat (left : NativeBindingObligations505 s F)
    (right : NativeBindingObligations505 s G)
    (d : ∀ c a b, F c a → G c b → H c (a++b)) :
    NativeBindingObligations505 s H :=
  ⟨left.leaves++right.leaves,fun c support => by
    obtain ⟨l⟩ := left.reify c (fun b h => support b (List.mem_append_left _ h))
    obtain ⟨r⟩ := right.reify c (fun b h => support b (List.mem_append_right _ h))
    exact ⟨d c _ _ l r⟩⟩
end NativeBindingObligations505

mutual
/-- Same authored lookup and literal structural reads as the original replay,
but leaves binding positions unresolved until the source receives a capture. -/
def collectNativeObligations505 (s : GeneralDeclarativeI65.State) :
    Nat → (ctx : Bool) → (p : Pattern) → (lo hi : Endpoint Nat) →
      Option (NativeBindingObligations505 s (fun c => DeepRead s c ctx p lo hi))
  | 0,_,_,_,_ => none
  | _+1,_,.var n,.ordinary lo,.ordinary hi =>
    some (.single (.value n lo hi) (fun _ proof => .bind proof))
  | fuel+1,ctx,.app key ps,.nominal k ls,.nominal j hs => do
    if equal : k=key ∧ j=key then
      let use ← readUse s.current.environment key ps.length
      match known : names use.mode ps.length with
      | none => none
      | some params =>
        if place : s.modes[key]? = some params then do
          let obligations ← collectNativeArgumentList505 s fuel ctx params ps ls hs
          return obligations.transform (fun _ _ d => equal.1.symm ▸ equal.2.symm ▸
            DeepRead.nominal use known place d)
        else none
    else none
  | _,_,_,_,_ => none
termination_by structural f _ _ _ _ => f

def collectNativeArgumentList505 (s : GeneralDeclarativeI65.State) :
    Nat → (ctx : Bool) → (params : List Parameter) → (ps : List Pattern) →
      (lo hi : List (Argument Nat)) →
      Option (NativeBindingObligations505 s (fun c => DeepArguments s c ctx params ps lo hi))
  | 0,_,_,_,_,_ => none
  | _+1,_,[],[],[],[] => some (.trivial fun _ => .nil)
  | f+1,ctx,param::params,p::ps,l::ls,h::hs => do
    let first ← collectNativeArgument505 s f (childContext ctx param) (effectiveParameter ctx param) p l h
    let rest ← collectNativeArgumentList505 s f ctx params ps ls hs
    return first.concat rest (fun _ _ _ l r => .cons l r)
  | _,_,_,_,_,_ => none
termination_by structural f _ _ _ _ _ => f

def collectNativeArgument505 (s : GeneralDeclarativeI65.State) :
    Nat → (ctx : Bool) → (param : Parameter) → (p : Pattern) → (lo hi : Argument Nat) →
      Option (NativeBindingObligations505 s (fun c => DeepArgument s c ctx param p lo hi))
  | 0,_,_,_,_,_ => none
  | f+1,ctx,⟨.value,.covariant⟩,p,.inl (.point l),.inl (.point h) => do
    let r ← collectNativeObligations505 s f ctx p l h
    return r.transform (fun _ _ d => .covariantValue d)
  | f+1,ctx,⟨.value,.contravariant⟩,p,.inl (.point l),.inl (.point h) => do
    let r ← collectNativeObligations505 s f ctx p h l
    return r.transform (fun _ _ d => .contravariantValue d)
  | f+1,ctx,⟨.value,.invariant⟩,p,.inl l,.inl h => do
    let first ← collectNativeObligations505 s f ctx p l.lower l.upper
    let last ← collectNativeObligations505 s f ctx p h.lower h.upper
    return first.concat last (fun _ _ _ a b => .invariantValue a b)
  | _+1,_,⟨.value,.unused⟩,p,.inl _,.inl _ =>
    if good : pattern s.current.environment p = true then
      some (.trivial fun _ => .unusedValue ((pattern_exact ..).mp good))
    else none
  | _+1,_,⟨.row,.covariant⟩,.var n,.inr (.point lo),.inr (.point hi) =>
    some (.single (.row n lo hi) (fun _ proof => .covariantRow proof))
  | _+1,_,⟨.row,.contravariant⟩,.var n,.inr (.point lo),.inr (.point hi) =>
    some (.single (.row n hi lo) (fun _ proof => .contravariantRow proof))
  | _+1,_,⟨.row,.invariant⟩,.var n,.inr lo,.inr hi =>
    some (.double (.row n lo.lower lo.upper) (.row n hi.lower hi.upper)
      (fun _ a b => .invariantRow a b))
  | _+1,_,⟨.row,.unused⟩,p,.inr _,.inr _ =>
    if good : pattern s.current.environment p = true then
      some (.trivial fun _ => .unusedRow ((pattern_exact ..).mp good))
    else none
  | _,_,_,_,_,_ => none
termination_by structural f _ _ _ _ _ => f
end

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502


set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessModeCoverage357 (pattern_exact)
open RetainedFull445 (read_use_reconstructs_exact_placement445)
open G06Scope498

/-- At the sufficient literal pattern bound, every existing native read
generates the same exact ordered obligations, independent of the capture. -/
theorem every_original_native_read_collects_exact_leaves505
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {pat : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx pat lo hi found) :
    ∀ f, 2*nativePatternMass504 pat+2 ≤ f →
      ∃ r, collectNativeObligations505 s f ctx pat lo hi = some r ∧ r.leaves=found := by
  apply DeepRead.rec
    (motive_1 := fun ctx p lo hi found _ => ∀ f, 2*nativePatternMass504 p+2 ≤ f →
      ∃ r, collectNativeObligations505 s f ctx p lo hi = some r ∧ r.leaves=found)
    (motive_2 := fun ctx params ps lo hi found _ => ∀ f, 2*nativePatternListMass504 ps+2 ≤ f →
      ∃ r, collectNativeArgumentList505 s f ctx params ps lo hi = some r ∧ r.leaves=found)
    (motive_3 := fun ctx param p lo hi found _ => ∀ f, 2*nativePatternMass504 p+3 ≤ f →
      ∃ r, collectNativeArgument505 s f ctx param p lo hi = some r ∧ r.leaves=found)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro n lo hi ctx read f enough
    cases f with
    | zero => omega
    | succ f => exact ⟨_,rfl,rfl⟩
  · intro ctx ls hs found name ps params use eqNames eqModes child ih f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨r,ok,exactLeaves⟩ := ih f (by simp [nativePatternMass504] at enough; omega)
      simp only [collectNativeObligations505,read_use_reconstructs_exact_placement445 use,Bind.bind,Option.bind]
      split
      · split
        · rename_i impossible
          rw [eqNames] at impossible
          cases impossible
        · rename_i seen exactUse
          have eq := Option.some.inj (exactUse.symm.trans eqNames)
          subst seen
          simp only [dite_eq_left eqModes,ok]
          exact ⟨_,rfl,exactLeaves⟩
      · rename_i impossible
        simp at impossible
  · intro ctx f enough
    cases f with
    | zero => omega
    | succ f => exact ⟨_,rfl,rfl⟩
  · intro ctx param p l h before params ps ls hs after left right ihLeft ihRight f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨r,hl,bl⟩ := ihLeft f (by simp [nativePatternListMass504] at enough; omega)
      obtain ⟨t,hr,br⟩ := ihRight f (by simp [nativePatternListMass504] at enough; omega)
      simp only [collectNativeArgumentList505,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl,by change r.leaves ++ t.leaves = _; rw [bl,br]⟩
  · intro ctx p lo hi found read ih f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨r,ok,leaves⟩ := ih f (by omega)
      simp only [collectNativeArgument505,ok,Bind.bind,Option.bind]
      exact ⟨_,rfl,leaves⟩
  · intro ctx p hi lo found read ih f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨r,ok,leaves⟩ := ih f (by omega)
      simp only [collectNativeArgument505,ok,Bind.bind,Option.bind]
      exact ⟨_,rfl,leaves⟩
  · intro ctx p lo hi a b left right ihLeft ihRight f enough
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨r,hl,bl⟩ := ihLeft f (by omega)
      obtain ⟨t,hr,br⟩ := ihRight f (by omega)
      simp only [collectNativeArgument505,hl,hr,Bind.bind,Option.bind]
      exact ⟨_,rfl,by change r.leaves ++ t.leaves = _; rw [bl,br]⟩
  · intro p ctx lo hi covers f enough
    cases f with
    | zero => omega
    | succ f =>
      have yes := (pattern_exact ..).mpr covers
      simp only [collectNativeArgument505,dite_eq_left yes]
      exact ⟨_,rfl,rfl⟩
  · intro n ctx lo hi read f enough
    cases f with
    | zero => omega
    | succ f => exact ⟨_,rfl,rfl⟩
  · intro n ctx hi lo read f enough
    cases f with
    | zero => omega
    | succ f => exact ⟨_,rfl,rfl⟩
  · intro n ctx lo hi first last f enough
    cases f with
    | zero => omega
    | succ f => exact ⟨_,rfl,rfl⟩
  · intro p ctx lo hi covers f enough
    cases f with
    | zero => omega
    | succ f =>
      have yes := (pattern_exact ..).mpr covers
      simp only [collectNativeArgument505,dite_eq_left yes]
      exact ⟨_,rfl,rfl⟩

theorem original_native_head_is_exactly_one_realizable_collected_receipt505
    (s : GeneralDeclarativeI65.State) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    (∃ capture found, Nonempty (DeepRead s capture ctx p lo hi found)) ↔
      ∃ receipt, collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi = some receipt ∧
        ∃ capture, ∀ b ∈ receipt.leaves, Binding.Source s capture b := by
  constructor
  · rintro ⟨capture,found,⟨d⟩⟩
    obtain ⟨r,ran,eq⟩ := every_original_native_read_collects_exact_leaves505 d _ (Nat.le_refl _)
    exact ⟨r,ran,capture,by rw [eq]; exact GeneralDeclarativeI65.deep_reads_retain_all_sources d⟩
  · rintro ⟨r,ran,c,h⟩
    exact ⟨c,r.leaves,r.reify c h⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
