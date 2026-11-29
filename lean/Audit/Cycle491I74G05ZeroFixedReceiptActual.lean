import Yulang.GeneralDeclarativeI65I74G05BareReceiptRoute491
import Yulang.GeneralDeclarativeI65I74RecordEntry412

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485.ZeroFixedReceiptActual491
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarations (Declaration)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open Checker408 (Problem)
open RetainedFull445 (FullProblem liftProblem)
open PreparedDeclarations463 (CertificateProtocol CheckedTable prepareTable)
open ObservationAlternatives473 (Positions)

def outside491 : Declaration := ⟨30,11,[],[],[],[]⟩
def first491 : Declaration := ⟨31,7,[],[],[],[]⟩
def second491 : Declaration := ⟨32,7,[],[],[],[]⟩
def registry491 : List Declaration := [outside491,first491,second491]

def bodies491 : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def surface491 : InputBundle :=
  let primitives : List Row := [⟨9,some ⟨[],9⟩,.primitive .emptyRecord⟩]
  ⟨⟨.absent,primitives⟩,⟨.absent,primitives⟩,⟨0,[⟨7,0,[]⟩]⟩,registry491⟩

def make491 : Option Problem := do
  let program ← compile bodies491
  let source ← GeneralSourceMetadataBareBundle291.compile surface491
  let environment : Environment := ⟨0,0,0,bodies491,program,source⟩
  let s : GeneralDeclarativeI65.State := ⟨⟨environment,⟨⟨[],[]⟩,[]⟩,[]⟩,[],[],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[710],⟨7,[],[]⟩⟩⟩

def p491 := liftProblem (make491.get (by decide +kernel))

def fixtureProtocol491 (p : FullProblem) : CertificateProtocol p.old.state.core.current where
  Data := Unit
  verify d _ := RecordTrail455.localAuthorBits p.old.state.core.current.environment d &&
    decide (d.requirements = [])
  sound := by
    intro d _ checked
    obtain ⟨localBits,emptyBody⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨covered,sig,id,produces,only,scope⟩ := (RecordTrail455.local_author_bits_exact455 ..).mp localBits
    refine ⟨sig,id,produces,only,scope,GeneralDeclarativeWitnessModeDeclaration357.scoped_decl covered,?_⟩
    intro clause member
    rw [of_decide_eq_true emptyBody] at member
    cases member

def gd491 : CheckedTable p491.old.state.core.current :=
  (prepareTable (fixtureProtocol491 p491) [(first491,()),(second491,())]).get (by decide +kernel)

def pos491 : Positions 0 := ⟨#v[],[],#v[]⟩
def forbid491 (_ : Nat) (_ : CandidateVisitKey485 0) : Bool := false
def allowed491 (_ : Nat) (_ : CandidateVisitKey485 0) : Prop := False

def tape491 : G05SignedReceipt489 0 := ⟨[],[(1,⟨0,[]⟩),(2,⟨1,[]⟩)]⟩
def dropped491 : G05SignedReceipt489 0 := {tape491 with authoredTape := tape491.authoredTape.take 1}
def outOfOrder491 : G05SignedReceipt489 0 := {tape491 with authoredTape := tape491.authoredTape.reverse}
def wrongSource491 : G05SignedReceipt489 0 := {tape491 with authoredTape := [(1,⟨1,[]⟩),(2,⟨1,[]⟩)]}

def read491 := recheckG05FixedTape491 p491 gd491 pos491 [] [] forbid491

theorem real_zero_demand_checks_all_authored_packets_before_any_local_token491 :
    (read491 tape491).map Prod.snd = some [(1,false),(2,false)] ∧
    (read491 dropped491).isNone = true ∧ (read491 outOfOrder491).isNone = true ∧
    (read491 wrongSource491).isNone = true ∧
    gateG05FixedReceipt491 p491 gd491 pos491 [] [] forbid491 tape491 = some (.allSafe [1,2]) := by
  decide +kernel

def local491 (i ord : Nat) (d : Declaration) (token : List Nat) : Option G05LocalVerdict487 :=
  if (i,ord,d.id) = (0,1,31) then
    if token = [101] then some .rigidMismatch else if token = [102] then some .unresolved else none
  else if (i,ord,d.id,token) = (1,2,32,[103]) then some .rigidMatch
  else none

def claim491 (first : G05LocalVerdict487) : G05Report487 0 :=
  ⟨[⟨1,[],.nonrecursive first⟩,⟨2,[],.nonrecursive .rigidMatch⟩],.eligible [(1,first),(2,.rigidMatch)]⟩

def emit491 : List (Nat × G05LocalVerdict487) → Nat
  | (_, .rigidMismatch)::_ => 1
  | (_, .unresolved)::_ => 2
  | _ => 0

def observe491 : G05Continuation488 Nat → Nat × List Nat
  | .notReplayed => (0,[])
  | .blockedByK2 hits => (1,hits)
  | .continued value => (2,[value])

def run491 (wire : G05SignedReceipt489 0) (give : Unit → Option (G05LateClaim491 0)) :=
  observe491 (routeG05FromFixedReceipt491 p491 gd491 pos491 [] [] forbid491 local491 wire give emit491)

theorem zero_demand_same_fixed_tape_completes_two_permitted_reports_but_not_missing_or_stale_local_data491 :
    run491 tape491 (fun _ => some (claim491 .rigidMismatch,[some [101],some [103]])) = (2,[1]) ∧
    run491 tape491 (fun _ => some (claim491 .unresolved,[some [102],some [103]])) = (2,[2]) ∧
    run491 tape491 (fun _ => some (claim491 .unresolved,[some [101],some [103]])) = (0,[]) ∧
    run491 tape491 (fun _ => none) = (0,[]) ∧
    run491 wrongSource491 (fun _ => some (claim491 .rigidMismatch,[some [101],some [103]])) = (0,[]) := by
  decide +kernel

theorem zero_fixture_original_visit_scope_is_exact_independently_of_local_variants491 :
    G05ExactVisitInputs487 p491 gd491 pos491 [] [] forbid491 allowed491 := by
  refine ⟨fun _ _ => by simp [forbid491,allowed491],?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ wrong
    contradiction
  · trivial
  · simp
  · intro _ _ _ none
    simp at none

#print axioms real_zero_demand_checks_all_authored_packets_before_any_local_token491
#print axioms zero_demand_same_fixed_tape_completes_two_permitted_reports_but_not_missing_or_stale_local_data491
#print axioms zero_fixture_original_visit_scope_is_exact_independently_of_local_variants491
end Yulang.GeneralDeclarativeI65.I72.CandidateTape485.ZeroFixedReceiptActual491
