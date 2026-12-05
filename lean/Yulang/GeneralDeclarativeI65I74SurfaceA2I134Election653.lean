import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Erase653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

inductive OriginalElection where
  | noMatch | kept (header : HeadRead) | ambiguous | rejectedK2
  deriving DecidableEq, Repr

def rootInspection (value : Shape) : Bool :=
  match value with | .cycle _ => true | _ => false

def strictTest : Test → Bool
  | .reaches .. => true
  | _ => false

def firstMatch (value : Shape) (h : HeadRead) : Bool :=
  decide (visit h.head.first value ≠ .miss)

def firstStrict (value : Shape) (h : HeadRead) : Bool :=
  strictTest (visit h.head.first value)

/-- Single-kind original head roster. Only the written first ordinary
position and the bare root can trigger the inspected-cycle guard here.
This helper is intentionally for impls with *no where inputs*. -/
def plainElection (value : Shape) (visible : List HeadRead) : OriginalElection :=
  if rootInspection value || visible.any (firstStrict value) then .rejectedK2 else
  match visible.filter (firstMatch value) with
  | [] => .noMatch
  | [h] => .kept h
  | _::_::_ => .ambiguous

def RootK2Written (v : Shape) : Prop := ∃ n, v = .cycle n

def OrdinaryK2Written (v : Shape) (visible : List HeadRead) : Prop :=
  ∃ h ∈ visible, ∃ path node, WrittenVisit h.head.first v (.reaches path node)

def KeptByFirst (v : Shape) (h : HeadRead) : Prop :=
  ∃ cert, WrittenVisit h.head.first v cert ∧ cert ≠ .miss

/-- Exact ordered list of successful first-place tests. Each dropped row
must have a genuine written miss; duplicates are not silently deduplicated. -/
inductive EligibleWritten (v : Shape) : List HeadRead → List HeadRead → Prop where
  | nil : EligibleWritten v [] []
  | keep {h t xs} : KeptByFirst v h → EligibleWritten v t xs → EligibleWritten v (h::t) (h::xs)
  | skip {h t xs} : WrittenVisit h.head.first v .miss →
      EligibleWritten v t xs → EligibleWritten v (h::t) xs

theorem first_match_exact (v : Shape) (h : HeadRead) :
    firstMatch v h = true ↔ KeptByFirst v h := by
  simp only [firstMatch,decide_eq_true_eq,KeptByFirst]
  exact ⟨fun hm => ⟨_,executable_visit_written _ _,hm⟩,
    fun ⟨_,hv,hm⟩ => written_visit_exact hv ▸ hm⟩

theorem eligible_written_exact (v : Shape) (visible xs : List HeadRead) :
    visible.filter (firstMatch v) = xs ↔ EligibleWritten v visible xs := by
  constructor
  · intro same
    subst xs
    induction visible with
    | nil => exact .nil
    | cons h t ih =>
      cases hm : firstMatch v h with
      | true =>
        rw [List.filter_cons_of_pos hm]
        exact .keep ((first_match_exact _ _).mp hm) ih
      | false =>
        rw [List.filter_cons_of_neg (by simp [hm])]
        have no : visit h.head.first v = .miss := by simpa [firstMatch] using hm
        exact .skip (no ▸ executable_visit_written _ _) ih
  · intro source
    induction source with
    | nil => rfl
    | @keep h _ _ fit _ ih =>
      rw [List.filter_cons_of_pos ((first_match_exact _ _).mpr fit),ih]
    | @skip h _ _ no _ ih =>
      rw [List.filter_cons_of_neg (by simp [firstMatch,written_visit_exact no]),ih]

theorem k2_written_exact (v : Shape) (visible : List HeadRead) :
    (rootInspection v || visible.any (firstStrict v)) = true ↔
    RootK2Written v ∨ OrdinaryK2Written v visible := by
  have root : rootInspection v = true ↔ RootK2Written v := by
    cases v <;> simp [rootInspection,RootK2Written]
  have candidate : visible.any (firstStrict v) = true ↔ OrdinaryK2Written v visible := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨h,mem,inspected⟩
      unfold firstStrict at inspected
      have authored := executable_visit_written h.head.first v
      cases e : visit h.head.first v with
      | miss => simp [e,strictTest] at inspected
      | captureOrMatch => simp [e,strictTest] at inspected
      | reaches path node => exact ⟨h,mem,path,node,e ▸ authored⟩
    · rintro ⟨h,mem,path,node,written⟩
      exact ⟨h,mem,by simp [firstStrict,written_visit_exact written,strictTest]⟩
  rw [Bool.or_eq_true,root,candidate]

def ElectionPlainWritten (v : Shape) (visible : List HeadRead) : OriginalElection → Prop
  | .rejectedK2 => RootK2Written v ∨ OrdinaryK2Written v visible
  | .noMatch => ¬ (RootK2Written v ∨ OrdinaryK2Written v visible) ∧ EligibleWritten v visible []
  | .kept h => ¬ (RootK2Written v ∨ OrdinaryK2Written v visible) ∧ EligibleWritten v visible [h]
  | .ambiguous => ¬ (RootK2Written v ∨ OrdinaryK2Written v visible) ∧
      ∃ a b rest, EligibleWritten v visible (a::b::rest)

theorem plain_election_exact (v : Shape) (visible : List HeadRead) (out : OriginalElection) :
    plainElection v visible = out ↔ ElectionPlainWritten v visible out := by
  unfold plainElection
  cases k2 : rootInspection v || visible.any (firstStrict v) with
  | true =>
    have yes := (k2_written_exact v visible).mp k2
    cases out <;> simp [ElectionPlainWritten,yes]
  | false =>
    have no : ¬ (RootK2Written v ∨ OrdinaryK2Written v visible) := by
      intro yes
      have test := (k2_written_exact v visible).mpr yes
      rw [k2] at test
      contradiction
    cases ff : visible.filter (firstMatch v) with
    | nil =>
      cases out <;> simp [ElectionPlainWritten,no,← eligible_written_exact,ff]
    | cons h t =>
      cases t <;> cases out <;> simp [ElectionPlainWritten,no,
        ← eligible_written_exact,ff]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
