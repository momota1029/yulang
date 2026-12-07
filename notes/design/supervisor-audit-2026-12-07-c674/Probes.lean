import Fixtures
import Audit.I140C674

/-!
# 名前解決の対照

元の AST を固定したまま実行側の lookup を差し替える対照と、
仕様との照合に使う AST の最小差分を検査する。
-/
namespace Dots.I140.C674.SupervisorAudit

open Yulang.Common (Row)

/-- Even with unfolding enabled, the two original propositions do not close by reflexivity. -/
example (a : Ast) (_rows : Positions a → Row) : True := by
  fail_if_success
    have same : meaning a _rows = HasInstance a _rows := by
      with_unfolding_all rfl
  trivial

/-- The collaborator's modified resolver cannot satisfy the frozen equivalence. -/
theorem originalControlRefutesMutatedIff :
    ¬ (∀ (a : Ast) (rows : Positions a → Row), meaning a rows ↔
      ∃ s ∈ runWith Checks.dropCaller a, ∃ p : Positions a → Row, s.instantiate p = rows) := by
  intro h
  obtain ⟨meaningHolds, empty⟩ := Checks.executableOnlyContrast
  have instanceExists := (h Checks.relay Checks.rows).mp meaningHolds
  simp [empty] at instanceExists

/-- Rewrite only the executable lookup for the written family path. -/
private def misreadQualifier : Resolver := fun tree caller q =>
  if q = qualified ["left"] "flip" then resolve tree caller (qualified ["absent"] "flip")
  else resolve tree caller q

/-- Mutating the executable qualifier destroys correspondence on the fixed AST. -/
theorem qualifierControl :
    meaning leftCall (sampleRows leftHead) ∧
    runWith misreadQualifier leftCall = [] ∧ ¬ LookupExact misreadQualifier := by
  obtain ⟨_, _, _, same, holds⟩ := leftRoundTrip
  refine ⟨same ▸ holds, rfl, ?_⟩
  intro exactLookup
  have h := (exactLookup leftCall.modules leftCall.caller (qualified ["left"] "flip")
    (actSite "left")).mpr siblingSites.1
  change none = some (actSite "left") at h
  contradiction

private def aliasBridge : Tree :=
  .module "bridge" .band [.useOne .band "renamed" (qualified ["left"] "flip")] []

private def aliasCall :=
  fixture (moduleTree (client [bindMy roomy]) packet [aliasBridge])
    (family := qualified ["bridge"] "renamed")

/-- Direct and one-hop alias references agree on the declaration and all rows. -/
theorem aliasKeepsDeclarationAndAllRows (rows : Fin 3 → Row) :
    Resolves aliasCall.modules aliasCall.caller (qualified ["bridge"] "renamed") (actSite "left") ∧
    run aliasCall = run leftCall ∧ (meaning aliasCall rows ↔ meaning leftCall rows) := by
  refine ⟨(resolve_exact _ _ _ _).mp (by decide), rfl, ?_⟩
  rw [all_rows aliasCall rows, all_rows leftCall rows]
  rfl

private def fieldsTwice (secondVisible : Bool) : Ast :=
  fixture (moduleTree (client [bindMy roomy])
    {packet with fields := [runField, {runField with visible := secondVisible}]})

/-- Changing the second field's Boolean alone changes both judgments. -/
theorem fieldBooleanChangesAnswer :
    run (fieldsTwice true) = [] ∧
    (∀ rows : Positions (fieldsTwice true) → Row, ¬ meaning (fieldsTwice true) rows) ∧
    meaning (fieldsTwice false) (sampleRows leftHead) ∧
    HasInstance (fieldsTwice false) (sampleRows leftHead) := by
  obtain ⟨s, hs, p, same, holds⟩ :=
    accepted (fieldsTwice false) rfl leftHead (sampleRows leftHead) (by decide)
      (Or.inr rfl) (fun _ _ => Or.inl (by decide))
  exact ⟨rfl, reject_no_solution _ rfl, same ▸ holds, s, hs, p, same⟩

/-- The target scope contains a direct family and a conflicting named import. -/
private def conflictedSource : Tree :=
  .module "source" .band
    [.binding .band (.family flip), .useOne .band "flip" (qualified ["right"] "flip")] []

private def conflictTree : Tree :=
  moduleTree (client [bindMy roomy]) packet
    [conflictedSource,
     .module "bridge" .band [.useOne .band "renamed" (qualified ["source"] "flip")] []]

private def conflictDirect := fixture conflictTree (family := qualified ["source"] "flip")
private def conflictAlias := fixture conflictTree (family := qualified ["bridge"] "renamed")

/-- The same target name fails directly and succeeds through a re-export. -/
theorem importBypassesTargetCollision :
    run conflictDirect = [] ∧
    (∀ rows : Positions conflictDirect → Row, ¬ meaning conflictDirect rows) ∧
    Resolves conflictTree ["clients"] (qualified ["bridge"] "renamed") (actSite "source") ∧
    meaning conflictAlias (sampleRows (familyHead ["source"] "flip")) ∧
    HasInstance conflictAlias (sampleRows (familyHead ["source"] "flip")) := by
  obtain ⟨s, hs, p, same, holds⟩ :=
    accepted conflictAlias rfl (familyHead ["source"] "flip")
      (sampleRows (familyHead ["source"] "flip")) (by decide)
      (Or.inr rfl) (fun _ _ => Or.inl (by decide))
  exact ⟨rfl, reject_no_solution _ rfl, (resolve_exact _ _ _ _).mp (by decide),
    same ▸ holds, s, hs, p, same⟩

private def privateCollisionTree : Tree :=
  moduleTree (client [bindMy pureOnly, .useOne .band "accept" (qualified ["provider"] "accept")])
    packet [.module "provider" .band [.binding .band (.receiver roomy)] []]

private def privateCollisionInside := fixture privateCollisionTree
private def privateCollisionOutside :=
  fixture privateCollisionTree [] (qualified ["clients"] "accept")

/-- The same local definition/import collision disappears for an outside caller. -/
theorem callerVisibilityMasksCollision :
    run privateCollisionInside = [] ∧
    (∀ rows : Positions privateCollisionInside → Row, ¬ meaning privateCollisionInside rows) ∧
    meaning privateCollisionOutside (sampleRows leftHead) ∧
    HasInstance privateCollisionOutside (sampleRows leftHead) := by
  obtain ⟨s, hs, p, same, holds⟩ :=
    accepted privateCollisionOutside rfl leftHead (sampleRows leftHead) (by decide)
      (Or.inr rfl) (fun _ _ => Or.inl (by decide))
  exact ⟨rfl, reject_no_solution _ rfl, same ▸ holds, s, hs, p, same⟩

private def nearModuleTree : Tree :=
  moduleTree (.module "clients" .band [bindMy roomy] [.module "left" .band [] []])

/-- A nearer left module exists, but only the outer left has flip. -/
theorem qualifierFallsBackAfterMissingLeaf :
    Reach ["clients"] [] nearModuleTree ["clients", "left"] (.module "left" .band [] []) ∧
    Resolves nearModuleTree ["clients"] (qualified ["left"] "flip") (actSite "left") := by
  exact ⟨(follow_exact _ _ _ _ _).mp (by rfl), (resolve_exact _ _ _ _).mp (by decide)⟩

private def twoHopsTree : Tree :=
  moduleTree (client [bindMy roomy]) packet
    [.module "source" .band [.useOne .band "via" (qualified ["left"] "flip")] [],
     .module "bridge" .band [.useOne .band "renamed" (qualified ["source"] "via")] []]

private def twoHops := fixture twoHopsTree (family := qualified ["bridge"] "renamed")

/-- Both judgments reject the explicitly excluded import-on-import case. -/
theorem twoHopsOutsideSlice (rows : Positions twoHops → Row) :
    run twoHops = [] ∧ ¬ meaning twoHops rows ∧ ¬ HasInstance twoHops rows :=
  ⟨rfl, rejected twoHops rfl rows⟩

#print axioms Dots.I140.C674.all_rows
#print axioms Dots.I140.C674.resolve_exact
#print axioms originalControlRefutesMutatedIff
#print axioms qualifierControl
#print axioms aliasKeepsDeclarationAndAllRows
#print axioms fieldBooleanChangesAnswer
#print axioms importBypassesTargetCollision
#print axioms callerVisibilityMasksCollision
#print axioms qualifierFallsBackAfterMissingLeaf
#print axioms twoHopsOutsideSlice

end Dots.I140.C674.SupervisorAudit
