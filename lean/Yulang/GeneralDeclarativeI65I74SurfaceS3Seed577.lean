import Yulang.GeneralDeclarativeI65I74SurfaceS3Goal577
import Yulang.GeneralDeclarativeI65I74SurfaceS2Coherence576
import Yulang.GeneralDeclarativeI65I74SurfaceS2SeedExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2ThirdExact575

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-! Concrete original inputs and a manually assembled reference stage.
This is not the general S3 producer and does not prove its existential. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Seed577
open SurfaceA1Goal570.Positive
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern ParameterKind)
open GeneralSourceMetadataBundle291 (SourceBundle)
open GeneralSourceMetadataRoles291 (RoleRow)
open GeneralDeclarativeWitnessDeclaredState357 (Current)
open PreparedDeclarations463 (CheckedTable CertificateProtocol prepareTable prepareOne prepared_table_retains_only_exact_declaration_order)
open GD1FixedGoal557 (verifyPositive558 verify_positive_exact558)

def a0 : Declaration := ⟨key 3,key 2,[.app (key 0) []],[],[],[]⟩
def a1 : Declaration := ⟨key 4,key 2,[.app (key 1) []],[],[],[]⟩
def a2 : Declaration :=
  ⟨key 6,key 5,[.app listKey [.var (key 6)]],[⟨269,key 2,[.var (key 6)],[]⟩],[],[]⟩
def a3 : Declaration := ⟨key 8,key 7,[.app listKey [.var (key 8)]],[],[],[]⟩

private def sourceType (k : Nat) (p : List ParameterKind) : GeneralSourceMetadataRows291.Row :=
  ⟨k,some ⟨p,k⟩,.unclassified⟩

private def words : GeneralSourceMetadataRows291.Source :=
  ⟨.absent,[sourceType listKey [.type],sourceType (key 0) [],sourceType (key 1) []]⟩

private def sig (i : Nat) : RoleRow :=
  ⟨key i,1,[],fun _ _ h => False.elim (List.not_mem_nil h)⟩

def originalBundle : SourceBundle :=
  ⟨words,words,⟨0,[sig 2,sig 5,sig 7]⟩,[a0,a1,a2,a3]⟩

def originalReceipts : List RegistryReceipt :=
  [⟨3,a0,seedImpl0.rhs,none,true⟩,⟨4,a1,seedImpl1.rhs,none,true⟩,
   ⟨6,a2,seedImpl2.rhs,seedImpl2.prereq,true⟩,⟨8,a3,seedImpl3.rhs,none,true⟩]

def originalWhere : WhereSeed := ⟨2,6,⟨269,287⟩,2,key 6⟩

def typedPrefix : TypedPrefix := Lower576.fromOrigin seedFile 10 seedCall (.writtenEnum 0 "seed" "one")
def tape : Tape := Emit574.emittedTape seedFile 10

theorem seed_uses_actual_S1_and_S2 :
    Emit574.emit seedFile 10 = some tape ∧ ExactTape seedFile 10 seedCall tape ∧
      Lower576.lower tape = some typedPrefix ∧ ExactPrefix seedFile 10 seedCall tape typedPrefix := by
  have ht : ExactTape seedFile 10 seedCall tape :=
    Emit574.executable_tape_has_every_original_field seed_scope seed_call
  have hi : Items576.itemOrigin seedFile 10 seedCall = some (.writtenEnum 0 "seed" "one") := by decide +kernel
  refine ⟨rfl,ht,?_,Lower576.original_prefix_exact seed_scope seed_call ht
    Positive575.enum_origin_and_actual_recursive_return_are_distinct.1⟩
  rw [Coherence576.lower_exact_tape_read_formula ht,hi]
  rfl

def originalStage : Stage :=
  ⟨originalBundle,originalReceipts,[originalWhere],[
    ⟨0,RootRow 10,.receiver⟩,
    ⟨1,NamedItemRow 10 0,.enumItem 0⟩,
    ⟨2,RecRhsRow 9 Positive575.writtenLoop,.recursiveRhs 9⟩],[(37,36)]⟩

theorem actual_metadata : ExactMetadata seedFile originalBundle := by
  refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl⟩
  · intro r h
    change r ∈ [sourceType listKey [.type],sourceType (key 0) [],sourceType (key 1) []] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · intro r h
    change r ∈ [sig 2,sig 5,sig 7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem byOrdFour {α : Type} {a b c d x : α} {n : Nat}
    (h : [a,b,c,d][n]? = some x) :
    (n = 0 ∧ x = a) ∨ (n = 1 ∧ x = b) ∨
      (n = 2 ∧ x = c) ∨ (n = 3 ∧ x = d) := by
  cases n with
  | zero => exact Or.inl ⟨rfl,(Option.some.inj h).symm⟩
  | succ n => cases n with
    | zero => exact Or.inr (Or.inl ⟨rfl,(Option.some.inj h).symm⟩)
    | succ n => cases n with
      | zero => exact Or.inr (Or.inr (Or.inl ⟨rfl,(Option.some.inj h).symm⟩))
      | succ n => cases n with
        | zero => exact Or.inr (Or.inr (Or.inr ⟨rfl,(Option.some.inj h).symm⟩))
        | succ n => simp at h

private theorem showAtom_is_original_role : RoleAt seedFile 2 "ShowAtom" "show_atom" :=
  ⟨"a","x",⟨59,85⟩,rfl⟩
private theorem showPack_is_original_role : RoleAt seedFile 5 "ShowPack" "show_pack" :=
  ⟨"a","x",⟨213,239⟩,rfl⟩
private theorem keep_is_original_role : RoleAt seedFile 7 "Keep" "keep" :=
  ⟨"a","x",⟨339,360⟩,rfl⟩
private theorem seed_named : DeclTypeAt seedFile 0 "seed" := ⟨"one",rfl⟩
private theorem stone_named : DeclTypeAt seedFile 1 "stone" := ⟨"pebble",rfl⟩

private theorem d0_exact : RegistryRow seedFile 3 seedImpl0 a0 :=
  ⟨rfl,⟨2,showAtom_is_original_role,rfl⟩,
    ⟨.app (key 0) [],⟨0,seed_named,rfl⟩,rfl⟩,rfl,rfl,rfl⟩
private theorem d1_exact : RegistryRow seedFile 4 seedImpl1 a1 :=
  ⟨rfl,⟨2,showAtom_is_original_role,rfl⟩,
    ⟨.app (key 1) [],⟨1,stone_named,rfl⟩,rfl⟩,rfl,rfl,rfl⟩
private theorem d2_exact : RegistryRow seedFile 6 seedImpl2 a2 :=
  ⟨rfl,⟨5,showPack_is_original_role,rfl⟩,⟨.app listKey [.var (key 6)],rfl,rfl⟩,
    ⟨2,⟨"show_atom",showAtom_is_original_role⟩,rfl⟩,rfl,rfl⟩
private theorem d3_exact : RegistryRow seedFile 8 seedImpl3 a3 :=
  ⟨rfl,⟨7,keep_is_original_role,rfl⟩,⟨.app listKey [.var (key 8)],rfl,rfl⟩,rfl,rfl,rfl⟩

theorem actual_registry_rows (i : Nat) (r : RegistryReceipt)
    (h : originalReceipts[i]? = some r) : OriginalRegistryReceipt seedFile i r := by
  rcases byOrdFour h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨seedImpl0,rfl,d0_exact,rfl,rfl⟩
  · exact ⟨seedImpl1,rfl,d1_exact,rfl,rfl⟩
  · exact ⟨seedImpl2,rfl,d2_exact,rfl,rfl⟩
  · exact ⟨seedImpl3,rfl,d3_exact,rfl,rfl⟩

theorem actual_certificates :
    verifyPositive558 originalBundle a0 (canonicalWire 0 a0) = true ∧
    verifyPositive558 originalBundle a1 (canonicalWire 1 a1) = true ∧
    verifyPositive558 originalBundle a2 (canonicalWire 2 a2) = true ∧
    verifyPositive558 originalBundle a3 (canonicalWire 3 a3) = true := by
  decide +kernel

theorem actual_certificate_flags (i : Nat) (r : RegistryReceipt)
    (h : originalReceipts[i]? = some r) :
    r.certified = verifyPositive558 originalBundle r.declaration (canonicalWire i r.declaration) := by
  rcases byOrdFour h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact actual_certificates.1.symm
  · exact actual_certificates.2.1.symm
  · exact actual_certificates.2.2.1.symm
  · exact actual_certificates.2.2.2.symm

theorem actual_old_checked_table (cur : Current)
    (h : cur.environment.source = originalBundle) :
    ∃ tab : CheckedTable cur, tab.rows = certifiedRows originalStage := by
  let cert : CertificateProtocol cur := {
    Data := GD1FixedGoal557.PositiveWire
    verify := verifyPositive558 cur.environment.source
    sound := fun d w yes => ((verify_positive_exact558 cur d w).mp yes).2.2
  }
  let input := [(a0,canonicalWire 0 a0),(a1,canonicalWire 1 a1),
    (a2,canonicalWire 2 a2),(a3,canonicalWire 3 a3)]
  have done : ∃ t, prepareTable cert input = some t := by
    have a : cert.verify a0 (canonicalWire 0 a0) = true := by
      change verifyPositive558 cur.environment.source _ _ = true
      rw [h]
      exact actual_certificates.1
    have b : cert.verify a1 (canonicalWire 1 a1) = true := by
      change verifyPositive558 cur.environment.source _ _ = true
      rw [h]
      exact actual_certificates.2.1
    have c : cert.verify a2 (canonicalWire 2 a2) = true := by
      change verifyPositive558 cur.environment.source _ _ = true
      rw [h]
      exact actual_certificates.2.2.1
    have d : cert.verify a3 (canonicalWire 3 a3) = true := by
      change verifyPositive558 cur.environment.source _ _ = true
      rw [h]
      exact actual_certificates.2.2.2
    simp only [input,prepareTable,prepareOne,dite_eq_left a,dite_eq_left b,dite_eq_left c,
      dite_eq_left d,bind,Option.bind,pure]
    exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := done
  exact ⟨t,prepared_table_retains_only_exact_declaration_order cert input t ht⟩


private theorem showAtom_unique_source {i : Nat} (h : DeclRoleAt seedFile i "ShowAtom") :
    i = 2 := by
  obtain ⟨method,binder,recv,member,row⟩ := h
  obtain ⟨s,loc,st⟩ := Raw576.original_get_row row
  have bound : i < seedFile.statements.length := (List.getElem?_eq_some_iff.mp loc).choose
  have every :
      ((List.range seedFile.statements.length).all (fun j =>
        match atStmt seedFile j with
        | some (.role n _ _ _ _) => if n = "ShowAtom" then decide (j = 2) else true
        | _ => true)) = true := by decide +kernel
  have entry := List.all_eq_true.mp every i (List.mem_range.mpr bound)
  simpa [row] using entry

private theorem written_where_is_original : OriginalWhereSeed seedFile originalWhere := by
  refine ⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,
    ⟨"show_atom",showAtom_is_original_role⟩,rfl,rfl⟩

theorem actual_where_seeds (w : WhereSeed) :
    w ∈ originalStage.whereSeeds ↔ OriginalWhereSeed seedFile w := by
  constructor
  · intro h
    change w ∈ [originalWhere] at h
    rw [List.mem_singleton.mp h]
    exact written_where_is_original
  · rintro ⟨d,c,hreg,pre,span,role,bind,keyeq⟩
    rcases w with ⟨k,j,sp,i,kb⟩
    change ([(seedImpl0,3),(seedImpl1,4),(seedImpl2,6),(seedImpl3,8)][k]?) =
      some (d,j) at hreg
    rcases byOrdFour hreg with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · have hd : d = seedImpl0 := (Prod.mk.inj he).1
      subst d
      contradiction
    · have hd : d = seedImpl1 := (Prod.mk.inj he).1
      subst d
      contradiction
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hc : c = (⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩ : Located Clause) :=
        (Option.some.inj pre).symm
      subst c
      change sp = (⟨269,287⟩ : Span) at span
      change kb = key 6 at keyeq
      have hi : i = 2 := showAtom_unique_source role
      subst sp i kb
      exact List.mem_cons_self
    · have hd : d = seedImpl3 := (Prod.mk.inj he).1
      subst d
      contradiction

theorem actual_raw_events (a : RawEquationSeed) (hm : a ∈ originalStage.equationSeeds) :
    OriginalRawEquationSeed seedFile 10 seedCall typedPrefix a := by
  change a ∈ [⟨0,RootRow 10,.receiver⟩,⟨1,NamedItemRow 10 0,.enumItem 0⟩,
    ⟨2,RecRhsRow 9 Positive575.writtenLoop,.recursiveRhs 9⟩] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,Items576.enum_source_item (show EnumAt seedFile 0 "seed" "one" from rfl),rfl⟩
  · exact ⟨rfl,Positive575.writtenLoop,rfl,rfl⟩

/-- A hand-built literal reference meets the whole output relation
non-vacuously, including the original checker path for every seed row. -/
theorem seed_reference_has_exact_stage : ExactStage seedFile 10 seedCall typedPrefix originalStage := by
  refine ⟨actual_metadata,rfl,actual_registry_rows,rfl,actual_certificate_flags,?_,
    actual_where_seeds,by decide,rfl,actual_raw_events,rfl⟩
  intro cur hs hsOrdinary
  exact actual_old_checked_table cur hs

private def noNominalBodies : GeneralDeclarativeWitnessSparseVariance357.Source 0 0 0 :=
  ⟨[],Fin.elim0,Fin.elim0⟩

private def noNominalGraph : GeneralDeclarativeWitnessSparseVariance357.Made noNominalBodies :=
  ⟨⟨Fin.elim0,Fin.elim0⟩,rfl,fun i => i.elim0,by
     refine ⟨by simp [noNominalBodies],by simp [noNominalBodies],fun i => i.elim0,by rfl⟩⟩

/-- A current with the actual nonempty source table and ordinary prefix.
It does not assert a body-mode, model, or child evaluation. -/
def replayCurrent : Current :=
  ⟨⟨0,0,0,noNominalBodies,noNominalGraph,originalBundle⟩,
    ⟨⟨[],originalStage.intervals⟩,typedPrefix.equations⟩,[]⟩

theorem actual_current_has_all_four_checked_rows :
    ∃ tab : CheckedTable replayCurrent, tab.rows = [a0,a1,a2,a3] := by
  exact seed_reference_has_exact_stage.prepared replayCurrent rfl rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Seed577
