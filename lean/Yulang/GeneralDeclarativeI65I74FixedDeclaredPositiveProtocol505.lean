import Yulang.GeneralDeclarativeI65I74FixedDeclaredRosterMatch505
import Yulang.GeneralDeclarativeI65I74BinderEndpointNativeWindow505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (normalize)
open CandidateTape485 (G05LocalVerdict487 G05LocalMeaning487 G05ExactLocalProtocol487
  OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Independent semantic condition for the fixed lexical windows, not a
predicate defined by the checker or by a dispatcher decision. -/
def OriginalFixedDeclaredRead505 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) : Prop :=
  ∃ c, ∀ r ∈ plan.windows, ∃ leaves,
    Nonempty (DeepRead p.old.state.core c false (normalize r.written)
      r.window.lower.endpoint r.window.upper.endpoint leaves)

theorem fixed_declared_roster_check_is_exact_for_its_scoped_source_meaning505
    {p : FullProblem} {i ord : Nat} {d : Declaration} (plan : FixedDeclaredRoster505 p i ord d) :
    checkFixedDeclaredRoster505 plan = true ↔ OriginalFixedDeclaredRead505 plan :=
  fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505 p.old.state.core plan.windows

def fixedDeclaredPositiveMeaning505 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) : G05LocalMeaning487 :=
  fun j order written verdict => j=i ∧ order=ord ∧ written=d ∧
    verdict=.rigidMatch ∧ OriginalFixedDeclaredRead505 plan

/-- A single fixed-source positive decoder using its caller-supplied
opaque token. It is not installed as a global G05 token wire. -/
def readFixedDeclaredPositive505 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (authorized : List Nat)
    (j order : Nat) (written : Declaration) (token : List Nat) : Option G05LocalVerdict487 :=
  if token=authorized ∧ j=i ∧ order=ord ∧ written=d ∧ checkFixedDeclaredRoster505 plan=true
  then some .rigidMatch else none

theorem fixed_declared_positive_decoder_checks_its_exact_scope_and_token505
    {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (authorized : List Nat)
    (j order : Nat) (written : Declaration) (token : List Nat) (v : G05LocalVerdict487) :
    readFixedDeclaredPositive505 plan authorized j order written token = some v ↔
      token=authorized ∧ fixedDeclaredPositiveMeaning505 plan j order written v := by
  by_cases h : token=authorized ∧ j=i ∧ order=ord ∧ written=d ∧ checkFixedDeclaredRoster505 plan=true
  · rw [readFixedDeclaredPositive505,ite_eq_left h,Option.some.injEq,fixedDeclaredPositiveMeaning505]
    obtain ⟨tag,idx,slot,decl,read⟩ := h
    exact ⟨fun eq => ⟨tag,idx,slot,decl,eq.symm,
      (fixed_declared_roster_check_is_exact_for_its_scoped_source_meaning505 _).mp read⟩,
      fun h => h.2.2.2.2.1.symm⟩
  · rw [readFixedDeclaredPositive505,ite_eq_right h,fixedDeclaredPositiveMeaning505]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨tag,jh,oh,dh,_,meaning⟩
      exact False.elim (h ⟨tag,jh,oh,dh,
        (fixed_declared_roster_check_is_exact_for_its_scoped_source_meaning505 _).mpr meaning⟩)

theorem fixed_declared_positive_decoder_implements_the_scoped_original_g05_protocol505
    {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (authorized : List Nat) :
    G05ExactLocalProtocol487 (readFixedDeclaredPositive505 plan authorized) (fixedDeclaredPositiveMeaning505 plan) := by
  exact ⟨fun j o w token v accepted =>
    ((fixed_declared_positive_decoder_checks_its_exact_scope_and_token505 ..).mp accepted).2,
    fun j o w v selected => ⟨authorized,
      (fixed_declared_positive_decoder_checks_its_exact_scope_and_token505 ..).mpr ⟨rfl,selected⟩⟩⟩

theorem accepted_fixed_declared_positive_packet_has_actual_source_and_model_meaning505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) {authorized : List Nat}
    {j order : Nat} {written : Declaration} {token : List Nat}
    (packet : readFixedDeclaredPositive505 plan authorized j order written token = some .rigidMatch)
    (m : I72.Model) (fit : FitsFull p.state m) :
    LocalVerdict502 s j order written .rigidMatch ∧ LocalModelEvidence502 s m j order written .rigidMatch := by
  obtain ⟨_,ji,oo,dd,_,holds⟩ :=
    (fixed_declared_positive_decoder_checks_its_exact_scope_and_token505 ..).mp packet
  subst j; subst order; subst written
  have accepted := (fixed_declared_roster_check_is_exact_for_its_scoped_source_meaning505 _).mpr holds
  exact ⟨a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505 s plan accepted,
    a_verified_fixed_declared_roster_has_g05_evidence_in_every_full_fit505 s plan accepted m fit⟩

/-- Our restricted positive match producer and the restricted native-excluded
clash cannot assert opposite evidence at the same cell in an actual fit. -/
theorem fixed_declared_match_does_not_overlap_the_exact_scoped_clash505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d)
    (matchHead : checkFixedDeclaredRoster505 plan = true)
    (m : I72.Model) (fit : FitsFull p.state m)
    (key : G06ConflictKey498) (ix : key.index=i) (atOrd : key.ordinal=ord)
    (token : List Nat) :
    readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = false := by
  cases got : readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token with
  | false => rfl
  | true =>
    obtain ⟨other,atCell,negative⟩ :=
      (the_binder_scan_retains_both_original_model_interfaces505 s).2 key token got m fit
    have original : OriginalRosterCell485 p i (ord,other) := by simpa only [ix,atOrd] using atCell
    have same : other=d := congrArg Prod.snd (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr original).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr plan.roster)))
    subst other
    exact False.elim (negative
      (a_verified_fixed_declared_roster_has_g05_evidence_in_every_full_fit505 s plan matchHead m fit).2)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
