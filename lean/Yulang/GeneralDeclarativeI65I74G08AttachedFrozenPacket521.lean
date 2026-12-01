import Yulang.GeneralDeclarativeI65I74G08FinitePlain521
import Yulang.GeneralDeclarativeI65I74G08FiniteNominal521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521
import Yulang.GeneralDeclarativeI65I74G08AttachPlainFrame518

set_option maxHeartbeats 29000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)

abbrev FrozenGroupReport521 := Sum G08PlainReport521 G08NominalReport521
abbrev FrozenGroupWire521 := FrozenGroupReport521 × List Nat

inductive G08GroupAtFrame521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis argument : Nat) :
    FrozenGroupReport521 → Type where
  | plain {r : G08PlainReport521} (visible : r.visible = vis) (arg : r.localReport.argument = argument)
      (j : G08PlainSource521 p s r) (same : G08PlainAttached521 j f) : G08GroupAtFrame521 s f vis argument (.inl r)
  | nominal {r : G08NominalReport521} (visible : r.visible = vis) (arg : r.argument = argument)
      (j : G08NominalSource521 p r) (same : G08NominalAttached521 j f) : G08GroupAtFrame521 s f vis argument (.inr r)

private def attachPlainFrozen521 {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) :
    Option (PLift (G08PlainAttached521 j f)) :=
  if h : f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
      (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) = literalWholeCaptureWord517 j.whole) then
    some ⟨⟨h.1,h.2.1,fun n b => (literal_whole_triples_distinguish_all_three_source_slots518 ..).mp (h.2.2 n b)⟩⟩
  else none

private theorem attach_plain_frozen_exact521 {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (j : G08PlainSource521 p s r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (h : G08PlainAttached521 j f) : attachPlainFrozen521 j f = some ⟨h⟩ := by
  have checked : f.ordinal = r.localReport.declaration ∧ f.decl = j.decl ∧
      (∀ n ∈ j.written.binders, literalWholeCaptureWord517 (f.input n) = literalWholeCaptureWord517 j.whole) :=
    ⟨h.1,h.2.1,fun n b => congrArg literalWholeCaptureWord517 (h.2.2 n b)⟩
  unfold attachPlainFrozen521
  rw [dite_eq_left checked]

private def attachNominalFrozen521 {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) :
    Option (PLift (G08NominalAttached521 j f)) :=
  if h : f.ordinal = r.raw ∧ f.decl = j.decl ∧
      ∀ pair ∈ r.centers, (f.input pair.1).center = pair.2 then
    some ⟨⟨h.1,h.2.1,fun b c seen => h.2.2 (b,c) seen⟩⟩
  else none

private theorem attach_nominal_frozen_exact521 {p : FullProblem} {r : G08NominalReport521}
    (j : G08NominalSource521 p r) (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (h : G08NominalAttached521 j f) : attachNominalFrozen521 j f = some ⟨h⟩ := by
  have checked : f.ordinal = r.raw ∧ f.decl = j.decl ∧
      ∀ pair ∈ r.centers, (f.input pair.1).center = pair.2 :=
    ⟨h.1,h.2.1,fun pair there => h.2.2 pair.1 pair.2 there⟩
  unfold attachNominalFrozen521
  rw [dite_eq_left checked]

/-- An explicit positive-only reader for a given original frame. It
may mix the two authored group forms across arguments. It does not
elect a candidate, retry a failed legacy result, or mutate any frame. -/
def readFrozenGroupAtFrame521 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis argument : Nat)
    (r : FrozenGroupReport521) (words : List Nat) : Option (G08GroupAtFrame521 s f vis argument r) :=
  match r,words with
  | .inl r,[lo,mid,hi,origin] => do
    if h : r.visible = vis ∧ r.localReport.argument = argument then
      let j ← readPlainSourceWithoutLiteralJoin521 p s r ⟨lo,mid,hi⟩ origin
      let ⟨same⟩ ← attachPlainFrozen521 j f
      some (.plain h.1 h.2 j same)
    else none
  | .inr r,[left,right,lo,mid,hi] => do
    if h : r.visible = vis ∧ r.argument = argument then
      let j ← readFiniteNominalSource521 p r left right ⟨lo,mid,hi⟩
      let ⟨same⟩ ← attachNominalFrozen521 j f
      some (.nominal h.1 h.2 j same)
    else none
  | _,_ => none

theorem every_independent_frozen_group_attachment_has_an_exact_finite_read_at_the_same_frame521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis argument r}
    (a : G08GroupAtFrame521 s f vis argument r) :
    ∃ w, readFrozenGroupAtFrame521 s f vis argument r w = some a := by
  cases a with
  | plain visAt argAt j body =>
    obtain ⟨o,atOrigin⟩ := List.mem_iff_getElem?.mp j.originPresent
    refine ⟨[j.whole.lower,j.whole.center,j.whole.upper,o],?_⟩
    simp [readFrozenGroupAtFrame521,visAt,argAt,
      an_original_plain_judgment_replays_its_unchanged_whole_receipt_without_a_join_row521 j o atOrigin,
      attach_plain_frozen_exact521 j f body]
  | nominal visAt argAt j body =>
    refine ⟨[j.firstBinder,j.lastBinder,j.whole.lower,j.whole.center,j.whole.upper],?_⟩
    simp [readFrozenGroupAtFrame521,visAt,argAt,
      an_original_nominal_source_judgment_reads_back_with_all_three_same_payload_positions521 j,
      attach_nominal_frozen_exact521 j f body]

def GroupAtFrameMeaning521 {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis arg report}
    (a : G08GroupAtFrame521 s f vis arg report) (m : I72.Model) : Prop :=
  match a with
  | .plain _ _ j _ => G08PlainMeaning521 j m
  | .nominal _ _ j _ => G08NominalMeaning521 j m

theorem both_frozen_attached_group_lanes_retain_their_original_meaning_in_every_old_model521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis arg r}
    (a : G08GroupAtFrame521 s f vis arg r) (m : I72.Model) (fit : Fits p.old.state m) :
    GroupAtFrameMeaning521 a m := by
  cases a with
  | plain _ _ j _ => exact the_fixed_plain_meaning_holds_at_every_original_coordinate_in_every_old_fit521 j m fit
  | nominal _ _ j _ => exact the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521 j m fit

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
