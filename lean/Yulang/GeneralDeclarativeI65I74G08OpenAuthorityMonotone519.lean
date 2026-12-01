import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519
import Yulang.GeneralDeclarativeI65I74G08OpenReturningChildFixture519

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

private theorem allowMoreOpenPrefixes519
    {n : Nat} {Left Right : CandidateVisitKey485 n → Prop}
    (more : ∀ key, Left key → Right key)
    {head : OriginalVisitPrefix487 n} {path points}
    (given : IndependentPrefixPermission487 Left head path points) :
    IndependentPrefixPermission487 Right head path points := by
  induction given with
  | empty atRoot => exact .empty atRoot
  | extend h _ ih => exact .extend (more _ h) ih

theorem expanding_a_genuine_open_prefix_authority_cannot_erase_an_original_return519
    {p : FullProblem} {n : Nat} {gd : CheckedTable p.old.state.core.current} {pos : Positions n}
    {rel : List (Fin n × Fin n)} {coords : List (Fin n)} {i : Nat}
    {A B : Nat → CandidateVisitKey485 n → Prop} (more : ∀ ord k, A ord k → B ord k)
    (seen : IndependentOpenReturn519 p gd pos rel coords A i) :
    IndependentOpenReturn519 p gd pos rel coords B i := by
  obtain ⟨ord,d,seat,k,⟨arg,root,found,start,⟨visit,trail,depth,authorized,word⟩⟩,ret⟩ := seen
  exact ⟨ord,d,seat,k,⟨arg,root,found,start,⟨visit,trail,depth,
    allowMoreOpenPrefixes519 (more ord) authorized,word⟩⟩,ret⟩

theorem verified_safety_tables_keep_every_positive_cell_after_a_true_original_authority_extension519
    {p : FullProblem} {n : Nat}
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (A B : Nat → CandidateVisitKey485 n → Prop) (more : ∀ ord k, A ord k → B ord k)
    (testA testB : Nat → CandidateVisitKey485 n → Bool)
    (lawA : ∀ ord k, testA ord k = true ↔ A ord k) (lawB : ∀ ord k, testB ord k = true ↔ B ord k)
    (receiptA receiptB : G05SignedReceipt489 n) {old new}
    (readA : readOpenSignedRoster519 p gd pos rel coords testA receiptA = some old)
    (readB : readOpenSignedRoster519 p gd pos rel coords testB receiptB = some new)
    (i : Fin (visible485 p).length) (ord : Nat) (yes : old[i.val]? = some (ord,true)) :
    new[i.val]? = some (ord,true) := by
  have first := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords testA receiptA A lawA readA
  have next := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords testB receiptB B lawB readB
  obtain ⟨o,d,flag,seat,atA,path⟩ := first.2 i
  obtain ⟨o',d',flag',seat',atB,path'⟩ := next.2 i
  obtain ⟨sameOrd,sign⟩ := Prod.mk.inj (Option.some.inj (atA.symm.trans yes))
  have exactA := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
  have exactB := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat'
  have sameSource : o' = o := congrArg Prod.fst (Option.some.inj (exactB.symm.trans exactA))
  have ret := expanding_a_genuine_open_prefix_authority_cannot_erase_an_original_return519 more (path.mp sign)
  have still : flag' = true := path'.mpr ret
  simpa only [sameSource,sameOrd,still] using atB

namespace Fixture

def omittedChildPermission519 : Option (List (Nat × Bool)) := do
  let (coords,receipt) ← produceOpenSignedReceipt519 openReturningChildProblem519 openReturningChildChecked519
    openReturningChildPositions519 openLowerDefinedRel519 (fun _ _ => false)
  readOpenSignedRoster519 openReturningChildProblem519 openReturningChildChecked519 openReturningChildPositions519
    openLowerDefinedRel519 coords (fun _ _ => false) receipt

theorem the_real_child_is_positive_only_when_its_original_visit_is_authorized519 :
    omittedChildPermission519 = some [(0,false)] ∧
      openReturningChildSummary519.map (fun x => x.2.2.1) = some [(0,true)] := by decide +kernel

theorem the_returning_child_test_is_not_triggered_by_the_unchanged_raw_request_root_guard519 :
    OpenTail414.checkRawDemandCycle496 openReturningChildCore519.current.ordinary
      openReturningChildProblem519.old.root.demand = false := by decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
