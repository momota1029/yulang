import Yulang.GeneralDeclarativeI65I74G07NativeOriginClash510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarations (Declaration)
open CommonDeclaredNominalInspection (Parameter)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Mode Use readUse)
open GeneralDeclarativeWitnessModeCoverage357 (readUse_exact available)
open RetainedFull445 (FullProblem)

structure AuthoredDeclaredUse510 (e : Environment) (name arity : Nat) where
  use : Use e name arity
  parameters : List Parameter
  mode : use.mode = .declared parameters

def readDeclaredUse510 (e : Environment) (name arity : Nat) :
    Option (AuthoredDeclaredUse510 e name arity) :=
  match readUse e name arity with
  | none => none
  | some use =>
    match mode : use.mode with
    | .declared ps => some ⟨use,ps,mode⟩
    | _ => none

theorem declared_use_readback_cannot_confuse_constructor_lanes510
    (e : Environment) (name arity : Nat) :
    (readDeclaredUse510 e name arity).isSome = true ↔ Nonempty (AuthoredDeclaredUse510 e name arity) := by
  constructor
  · intro seen
    obtain ⟨u,_⟩ := Option.isSome_iff_exists.mp seen
    exact ⟨u⟩
  · rintro ⟨old⟩
    obtain ⟨u,out⟩ := Option.isSome_iff_exists.mp (readUse_exact.mpr ⟨old.use⟩)
    obtain ⟨m,h,value⟩ := available u.sourced
    obtain ⟨n,k,declared⟩ := available old.use.sourced
    have same := Option.some.inj (h.symm.trans k)
    have matchOld : u.mode = .declared old.parameters :=
      value.symm.trans (congrArg Subtype.val same) |>.trans (declared.trans old.mode)
    simp only [readDeclaredUse510,out]
    split
    next _ _ => rfl
    next excluded => exact False.elim (excluded _ matchOld)

abbrev OriginalRivalAt510 (s : GeneralDeclarativeI65.State) (q : I72.Request)
    (d : Declaration) (j : Nat) := {r : RigidCandidateMiss s q d // r.index = j}

def readNativeRivalAt510 (s : GeneralDeclarativeI65.State) (q : I72.Request)
    (d : Declaration) (j : Nat) : Option (OriginalRivalAt510 s q d j) :=
  match atArg : q.demand.arguments[j]?, atPat : d.head[j]? with
  | some arg,some (.app name written) => do
    let use ← readDeclaredUse510 s.current.environment name written.length
    let clash ← findNativeClashAtLower510 s arg name written
    pure ⟨⟨j,arg,atArg,name,written,atPat,use.use,use.parameters,use.mode,clash⟩,rfl⟩
  | _,_ => none

theorem finite_native_rival_lookup_replays_exact_old_reason_at_each_argument510
    (s : GeneralDeclarativeI65.State) (q : I72.Request) (d : Declaration) (j : Nat) :
    (readNativeRivalAt510 s q d j).isSome = true ↔ Nonempty (OriginalRivalAt510 s q d j) := by
  constructor
  · intro seen
    obtain ⟨got,_⟩ := Option.isSome_iff_exists.mp seen
    exact ⟨got⟩
  · rintro ⟨⟨old,rfl⟩⟩
    obtain ⟨u,used⟩ := Option.isSome_iff_exists.mp
      ((declared_use_readback_cannot_confuse_constructor_lanes510 ..).mpr
        ⟨⟨old.authored,old.parameters,old.actualMode⟩⟩)
    obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp
      ((finite_native_origin_scan_is_exact_for_the_old_physical_clash510 ..).mpr ⟨old.conflict⟩)
    unfold readNativeRivalAt510
    split
    next arg name written atArg atPat =>
      have inlet := Option.some.inj (atArg.symm.trans old.exactInput)
      have pat := GeneralDeclarationPatterns.Pattern.app.inj (Option.some.inj (atPat.symm.trans old.exactHead))
      rcases pat with ⟨nm,ps⟩
      subst arg name written
      simp [used,found]
    next excluded => exact False.elim (excluded _ _ _ old.exactInput old.exactHead)

def readNativeRival510 (s : GeneralDeclarativeI65.State) (q : I72.Request)
    (d : Declaration) : Option (RigidCandidateMiss s q d) :=
  (List.range d.head.length).findSome? fun j => (readNativeRivalAt510 s q d j).map Subtype.val

theorem native_rival_search_is_complete_only_for_the_old_positive_miss_relation510
    (s : GeneralDeclarativeI65.State) (q : I72.Request) (d : Declaration) :
    (readNativeRival510 s q d).isSome = true ↔ Nonempty (RigidCandidateMiss s q d) := by
  constructor
  · intro found
    obtain ⟨v,_⟩ := Option.isSome_iff_exists.mp found
    exact ⟨v⟩
  · rintro ⟨v⟩
    have inside : v.index < d.head.length := (List.getElem?_eq_some_iff.mp v.exactHead).1
    simp only [readNativeRival510,List.isSome_findSome?,List.any_eq_true,Option.isSome_map,
      List.mem_range,finite_native_rival_lookup_replays_exact_old_reason_at_each_argument510]
    exact ⟨v.index,inside,⟨v,rfl⟩⟩

def nativeRivalsAsNonPositiveReader510 (p : FullProblem) : NonPositiveOriginalReader510 p :=
  fun _ _ d _ => (readNativeRival510 p.old.state.core p.old.root d).map Sum.inl

theorem a_read_native_rival_excludes_every_original_source_head_in_an_old_fit510
    {s q d} {m : GeneralDeclarativeI65.Model} (fit : GeneralDeclarativeI65.Fits s m)
    (v : RigidCandidateMiss s q d) (checked : readNativeRival510 s q d = some v) :
    ¬ Nonempty (SourceHead s q d) := by
  have _ := checked
  rintro ⟨head⟩
  exact rigid_candidate_excludes_a_source_head v head m fit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
