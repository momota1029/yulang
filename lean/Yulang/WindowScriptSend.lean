import Yulang.WindowScriptOffers

/-!
# A full offer ledger at the ordinary point of emission

Source masks and callback slots are reconstructed *in order*. Four
supplemental probes per surviving entry use its real sequence of
positioned denials. A debt exactly repaying that sequence recovers the
underlying authority, even for repeated scopes. Omitting a payment for a
nonempty list or adding one more always fails. These are additional tests
of the signed projection and do not make the source program start in debt.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Offers

open ArrowPackets.Windows.Bytecode.Physical
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark)
open Origins (Source)
open CallbackDenial (GrantSource)
open Weights
open Directed (raw)

variable {n : Nat} (coord : Nat → Fin n)

def Track.charges (t : Track) (key : Nat) :=
  WindowPermissions.denials [] [] t.history key

def invoice (charges : List Nat) : Debt.Offsets :=
  charges.map fun i => (i,-1)

theorem total (charges : List Nat) (i : Fin n) :
    Debt.total coord (invoice charges) i = -(((charges.map coord).count i : Nat) : Int) := by
  induction charges with
  | nil => simp [invoice,Debt.total]
  | cons j js ih =>
    change Debt.total coord ((j,-1) :: invoice js) i = _
    unfold Debt.total at *
    by_cases eq : coord j = i
    · simp [eq,ih]; omega
    · simp [eq,ih]

def Track.repaid (owner : Nat) (t : Track) (key : Nat) (charges : List Nat) :=
  t.enabled coord owner (Debt.balances coord key (invoice charges))

theorem Track.paid (owner : Nat) (t : Track) (key : Nat) (charges : List Nat) :
    t.repaid coord owner key charges = true ↔
      t.authority.allows key = true ∧
      ∀ i, (charges.map coord).count i = ((t.charges key).map coord).count i := by
  rw [repaid,Track.signed coord (Debt.live coord key _),Debt.balances_eq,
    Track.ready,WindowPermissions.signed]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  change Debt.total coord (invoice charges) i + (((t.charges key).map coord).count i : Int) = 0 ↔ _
  rw [total]
  omega

abbrev Reading := List Nat × Bool × Bool × Bool × Bool

def Track.reading (owner : Nat) (t : Track) (key : Nat) : Reading :=
  let xs := t.charges key
  let pay := t.repaid coord owner key
  (xs,pay [],pay xs,pay xs.tail,pay (owner :: xs))

theorem Track.reading_eq (owner : Nat) (t : Track) (key : Nat) :
    t.reading coord owner key = (t.charges key,t.reduced.allows key,t.authority.allows key,
      t.reduced.allows key,false) := by
  let xs := t.charges key
  have raw : t.repaid coord owner key [] = t.reduced.allows key := by
    apply Bool.eq_iff_iff.mpr
    rw [repaid,Track.signed coord (Debt.live coord key _),Track.raw_eq coord]
    change t.ready coord (Routing.zero key).read ↔ _
    rw [Routing.zero_eq]
  have all : t.repaid coord owner key xs = t.authority.allows key :=
    Bool.eq_iff_iff.mpr (by simp [Track.paid,xs])
  have tail : t.repaid coord owner key xs.tail = t.repaid coord owner key [] := by
    apply Bool.eq_iff_iff.mpr
    rw [Track.paid,Track.paid]
    change (_ ∧ ∀ i, (xs.tail.map coord).count i = (xs.map coord).count i) ↔
      (_ ∧ ∀ i, ([].map coord).count i = (xs.map coord).count i)
    cases xs with
    | nil => rfl
    | cons i is =>
      constructor <;> rintro ⟨_,h⟩ <;> specialize h (coord i) <;> simp at h
  have extra : t.repaid coord owner key (owner :: xs) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,Track.paid]
    rintro ⟨_,h⟩
    specialize h (coord owner)
    simp [xs] at h
  change (xs,_,_,_,_) = _
  rw [all,tail,extra,raw]

def Before.entries (b : Before) := b.offers ++ b.candidates.map fun e => (e.1,e.2.2)

def Before.readings (b : Before) (key : Nat) :=
  b.entries.map fun e => e.2.reading coord e.1 key

def Before.answers (b : Before) (key : Nat) : List Reading :=
  b.entries.map fun e => (e.2.charges key,e.2.reduced.allows key,e.2.authority.allows key,
    e.2.reduced.allows key,false)

theorem Before.readings_eq (b : Before) (key : Nat) :
    b.readings coord key = b.answers key := by
  simp [readings,answers,Track.reading_eq]

/-- An initializer that never sees the projected Send mask. -/
def Before.initial (b : Before) (src : Source) (links : List GrantSource) : Mask :=
  ⟨(src.active ++ src.callers).filter fun i =>
    !b.enabled coord (Routing.zero src.parent) i, src.scopes,
    CallbackDenial.request src.parent (links.map (CallbackDenial.projectSource src.parent))⟩

theorem Before.initial_eq (b : Before) (src : Source) (links : List GrantSource) :
    b.initial coord src links = Origins.start (b.project src) links := by
  have eq (i : Nat) : b.enabled coord (Routing.zero src.parent) i =
      (b.project src).accepts i := by
    apply Bool.eq_iff_iff.mpr
    rw [Before.signed coord (Routing.zero_live _) _ _,Routing.zero_eq,Before.allows coord]
  simp only [initial,Origins.start,Origins.Source.denied,eq]
  rfl

/-- Ordinary searches starting from full grant histories and from the
merged offers agree at each visit, also after a retry. No condition on
distinct names, number of stages, or movement through the stack. -/
theorem raw_exact (b : Before) (src : Source) (links : List GrantSource)
    (prior : List ScriptEdge) (op cursor : Nat) (fs : List ScriptEdge) :
    RequestSearch.search op cursor
      (prior.foldl (RequestCrossing.advance op) (b.initial coord src links)) fs =
    RequestSearch.search op cursor (Origins.before (b.project src) links prior op) fs := by
  rw [Before.initial_eq]
  rfl

def check (b : Before) (readings : List Reading) (src : Source) (slots : List Origins.Slot)
    (links : List GrantSource) (prior : List ScriptEdge) (op : Nat)
    (hidden guards : List Nat) (current : Mask) (cursor : Nat) (fs : List ScriptEdge)
    (actual : RequestSearch.Answer) (active : List Bool) (measurements : Debt.Results)
    (q : Cuts) (uses : List Shot) : Bool :=
  decide ((b.project src).offers = src.offers ∧ (b.project src).slots = src.slots) &&
    decide (b.readings Debt.address src.parent = readings) &&
    Debt.check src slots links prior op hidden guards current cursor fs actual active
      measurements q uses

variable {b : Before} {readings : List Reading} {src : Source} {slots : List Origins.Slot}
    {links : List GrantSource} {prior fs : List ScriptEdge} {op cursor : Nat}
    {hidden guards : List Nat} {current : Mask} {actual : RequestSearch.Answer}
    {active : List Bool} {q : Cuts} {uses : List Shot} {measurements : Debt.Results}

theorem verified
    (ok : check b readings src slots links prior op hidden guards current cursor fs actual
      active measurements q uses = true) :
    Debt.check src slots links prior op hidden guards current cursor fs actual active
      measurements q uses = true ∧
    readings = b.answers src.parent ∧
    (∀ i, i ∈ hidden ↔ i ∈ src.active ++ src.callers ∧
        ¬∃ t, (i,t) ∈ b.offers ∧ t.ready coord (raw src.parent)) ∧
    (∀ i j p, (i,j,p) ∈ slots ↔ p = src.parent ∧
        ∃ t, (i,j,t) ∈ b.candidates ∧ t.ready coord (raw src.parent)) ∧
    RequestSearch.search op cursor
      (prior.foldl (RequestCrossing.advance op) (b.initial coord src links)) fs = actual := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨offers,candidates⟩,rfl⟩,debt⟩ := ok
  have same : b.project src = src := by
    change {src with offers := (b.project src).offers,slots := (b.project src).slots} = _
    rw [offers,candidates]
  have origin := (Script.verified (Debt.checked debt).1).1
  obtain ⟨sl,_,hidden',_,state,visits⟩ := Origins.inputs origin
  refine ⟨debt,b.readings_eq Debt.address _,?_,?_,?_⟩
  · intro i
    have mask := Before.allows coord b src i
    rw [same] at mask
    simp only [← hidden',Origins.Source.denied,List.mem_filter,Bool.not_eq_true',← mask,
      Bool.not_eq_true]
  · intro i j p
    have membership := Before.slots coord b src i j p
    rwa [same,sl] at membership
  · have eq := (Bridge.visits visits).1
    simp only [MeasuredRequest.checkAfter,RequestSearch.check,
      Bool.and_eq_true,decide_eq_true_eq] at eq
    rw [raw_exact,same,← state]
    exact eq.2.2

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Offers
