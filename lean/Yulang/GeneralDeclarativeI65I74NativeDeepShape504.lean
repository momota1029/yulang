import Yulang.GeneralDeclarativeI65I74G06NativeDeepExact499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint Argument Bounds childContext effectiveParameter)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarativeWitnessSparseIntervals357 (names)
open RetainedFull445 (read_use_reconstructs_exact_placement445)
open G06Scope498

mutual
/-- Necessary shape test with no capture or ordinary binding input.
True does not promise the binding constraints or a native match. -/
def nativeHeadShapeFuel504 (s : GeneralDeclarativeI65.State) :
    Nat → Bool → Pattern → Endpoint Nat → Endpoint Nat → Bool
  | 0,_,_,_,_ => false
  | _+1,_,.var _, .ordinary _,.ordinary _ => true
  | f+1,ctx,.app key ps,.nominal k ls,.nominal j hs =>
    if k = key ∧ j = key then
      match readUse s.current.environment key ps.length with
      | none => false
      | some use =>
        match names use.mode ps.length with
        | none => false
        | some params =>
          if s.modes[key]? = some params then nativeArgumentShapesFuel504 s f ctx params ps ls hs else false
    else false
  | _,_,_,_,_ => false
termination_by structural f _ _ _ _ => f

def nativeArgumentShapesFuel504 (s : GeneralDeclarativeI65.State) :
    Nat → Bool → List Parameter → List Pattern → List (Argument Nat) → List (Argument Nat) → Bool
  | 0,_,_,_,_,_ => false
  | _+1,_,[],[],[],[] => true
  | f+1,ctx,param::params,p::ps,l::ls,h::hs =>
    nativeArgumentShapeFuel504 s f (childContext ctx param) (effectiveParameter ctx param) p l h &&
    nativeArgumentShapesFuel504 s f ctx params ps ls hs
  | _,_,_,_,_,_ => false
termination_by structural f _ _ _ _ _ => f

def nativeArgumentShapeFuel504 (s : GeneralDeclarativeI65.State) :
    Nat → Bool → Parameter → Pattern → Argument Nat → Argument Nat → Bool
  | 0,_,_,_,_,_ => false
  | f+1,ctx,⟨.value,.covariant⟩,p,.inl (.point l),.inl (.point h) =>
    nativeHeadShapeFuel504 s f ctx p l h
  | f+1,ctx,⟨.value,.contravariant⟩,p,.inl (.point l),.inl (.point h) =>
    nativeHeadShapeFuel504 s f ctx p h l
  | f+1,ctx,⟨.value,.invariant⟩,p,.inl l,.inl h =>
    nativeHeadShapeFuel504 s f ctx p l.lower l.upper &&
    nativeHeadShapeFuel504 s f ctx p h.lower h.upper
  | _+1,_,⟨.value,.unused⟩,_,.inl _,.inl _ => true
  | _+1,_,⟨.row,.covariant⟩,.var _,.inr (.point _),.inr (.point _) => true
  | _+1,_,⟨.row,.contravariant⟩,.var _,.inr (.point _),.inr (.point _) => true
  | _+1,_,⟨.row,.invariant⟩,.var _,.inr _,.inr _ => true
  | _+1,_,⟨.row,.unused⟩,_,.inr _,.inr _ => true
  | _,_,_,_,_,_ => false
termination_by structural f _ _ _ _ _ => f
end

mutual
def nativePatternMass504 : Pattern → Nat
  | .app _ ps => nativePatternListMass504 ps + 1
  | _ => 1

def nativePatternListMass504 : List Pattern → Nat
  | [] => 0
  | p::ps => nativePatternMass504 p + nativePatternListMass504 ps + 1
end

theorem every_native_deep_read_passes_the_bounded_shape_test504
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    ∀ fuel, 2*nativePatternMass504 p+2 ≤ fuel → nativeHeadShapeFuel504 s fuel ctx p lo hi = true := by
  refine DeepRead.rec
    (motive_1 := fun ctx p lo hi _ _ => ∀ fuel, 2*nativePatternMass504 p+2 ≤ fuel →
      nativeHeadShapeFuel504 s fuel ctx p lo hi = true)
    (motive_2 := fun ctx params ps lo hi _ _ => ∀ fuel, 2*nativePatternListMass504 ps+2 ≤ fuel →
      nativeArgumentShapesFuel504 s fuel ctx params ps lo hi = true)
    (motive_3 := fun ctx param p lo hi _ _ => ∀ fuel, 2*nativePatternMass504 p+3 ≤ fuel →
      nativeArgumentShapeFuel504 s fuel ctx param p lo hi = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  · intro n l h ctx fact fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro ctx ls hs found key ps params use eqNames eqModes child ih fuel enough
    cases fuel with
    | zero => omega
    | succ f =>
      have hFuel : 2*nativePatternListMass504 ps+2 ≤ f := by simp [nativePatternMass504] at enough; omega
      simp [nativeHeadShapeFuel504,read_use_reconstructs_exact_placement445 use,eqNames,eqModes,ih _ hFuel]
  · intro ctx fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro ctx param p l h found params ps ls hs rest first next ihFirst ihRest fuel enough
    cases fuel with
    | zero => omega
    | succ f =>
      have hf : 2*nativePatternMass504 p+3 ≤ f := by simp [nativePatternListMass504] at enough; omega
      have hr : 2*nativePatternListMass504 ps+2 ≤ f := by simp [nativePatternListMass504] at enough; omega
      simp [nativeArgumentShapesFuel504,ihFirst f hf,ihRest f hr]
  · intro ctx p l h found first ih fuel enough
    cases fuel with
    | zero => omega
    | succ f => exact ih f (by omega)
  · intro ctx p h l found first ih fuel enough
    cases fuel with
    | zero => omega
    | succ f => exact ih f (by omega)
  · intro ctx p left right l h first second ih1 ih2 fuel enough
    cases fuel with
    | zero => omega
    | succ f => simp [nativeArgumentShapeFuel504,ih1 f (by omega),ih2 f (by omega)]
  · intro p ctx l h cover fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro n ctx lo hi binder fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro n ctx hi lo binder fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro n ctx a b left right fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl
  · intro p ctx a b cover fuel enough
    cases fuel with
    | zero => omega
    | succ f => rfl

def nativeHeadShape504 (s : GeneralDeclarativeI65.State) (p : Pattern) (lo hi : Endpoint Nat) : Bool :=
  nativeHeadShapeFuel504 s (2*nativePatternMass504 p+2) false p lo hi

theorem a_negative_native_shape_is_independent_of_every_capture504
    {s : GeneralDeclarativeI65.State} {p : Pattern} {lo hi : Endpoint Nat}
    (absent : nativeHeadShape504 s p lo hi = false)
    (capture : Nat → Capture) (bindings : List Binding) :
    ¬ Nonempty (DeepRead s capture false p lo hi bindings) := by
  rintro ⟨deep⟩
  have hit : nativeHeadShape504 s p lo hi = true :=
    every_native_deep_read_passes_the_bounded_shape_test504 deep _ (Nat.le_refl _)
  rw [absent] at hit
  contradiction

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
