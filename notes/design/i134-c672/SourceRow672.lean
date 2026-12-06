import CanonicalBinding672

namespace Dots.I134.C672.Row
open Dots.I134.C672 Dots.I134.C672.Binding Dots.I134.C670 Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def BindingAt (b : Block) (name : Bytes) (loc : Location) : Prop :=
  loc.sourceBlock = b ∧ loc.binding.name = name ∧ Written b.text.toUTF8.data.toList loc.binding

theorem at_one_exact (b : Block) (n : Bytes) (point : Location) :
    atOne b n = some point ↔ BindingAt b n point := by
  constructor
  · intro h
    unfold atOne at h
    obtain ⟨parsed,reads,ifSame⟩ := Option.bind_eq_some_iff.mp h
    by_cases e : parsed.name = n
    · have equal : Location.mk b parsed = point := by simpa [e] using ifSame
      cases equal
      exact ⟨rfl,e,(read_exact _ _).mp reads⟩
    · simp [e] at ifSame
  · rintro ⟨rfl,h,w⟩
    cases point with
    | mk b k =>
      change k.name = n at h
      change Written b.text.toUTF8.data.toList k at w
      have e := (read_exact b.text.toUTF8.data.toList k).mpr w
      unfold atOne
      simp only [Option.bind_eq_bind,e,Option.bind_some,h,ite_true]

inductive OriginalBindings (n : Bytes) : List Block → List Location → Prop
  | nil : OriginalBindings n [] []
  | skip {b bs rs} : (¬ ∃ r, BindingAt b n r) → OriginalBindings n bs rs →
      OriginalBindings n (b::bs) rs
  | keep {b bs r rs} : BindingAt b n r → OriginalBindings n bs rs →
      OriginalBindings n (b::bs) (r::rs)

theorem source_catalogue_exact (blocks : List Block) (name : Bytes) (rs : List Location) :
    matchesBinding blocks name = rs ↔ OriginalBindings name blocks rs := by
  constructor
  · induction blocks generalizing rs with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons b bs ih =>
      intro h
      cases e : atOne b name with
      | none =>
        have no : ¬ ∃ r, BindingAt b name r := by
          rintro ⟨r,w⟩
          have yes := (at_one_exact _ _ _).mpr w
          rw [e] at yes
          contradiction
        exact .skip no (ih _ (by simpa [matchesBinding,e] using h))
      | some found =>
        have eq : found :: matchesBinding bs name = rs := by simpa [matchesBinding,e] using h
        cases eq
        exact .keep ((at_one_exact _ _ _).mp e) (ih _ rfl)
  · intro h
    induction h with
    | nil => rfl
    | @skip b bs rs no tail ih =>
      have e : atOne b name = none := by
        cases chosen : atOne b name with
        | none => rfl
        | some r => exact False.elim (no ⟨r,(at_one_exact _ _ _).mp chosen⟩)
      simp [matchesBinding,e] at ih ⊢
      exact ih
    | @keep b bs r rs yes tail ih =>
      have e := (at_one_exact _ _ _).mpr yes
      simp [matchesBinding,e] at ih ⊢
      exact ih

def BodyPicked (files : List OriginalFile) (path : String) (name : Bytes) (loc : Location) (q : Query) :
    Prop :=
  ∃ r, EntryReadWritten files path r ∧ OriginalBindings name r.core [loc] ∧
    q.consumer = path ∧ q.window = bindingBodyLoc loc.sourceBlock.origin.lo loc.binding

theorem authored_body_selection_is_exact (files : List OriginalFile) (path : String) (n : Bytes)
    (loc : Location) (q : Query) :
    bindingQuery files path n = some (loc,q) ↔ BodyPicked files path n loc q := by
  unfold bindingQuery BodyPicked
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,direct_entry_exact]
  constructor
  · rintro ⟨r,scope,amt⟩
    split at amt
    next selected exactOne =>
      cases amt
      exact ⟨r,scope,(source_catalogue_exact _ _ _).mp exactOne,rfl,rfl⟩
    next => contradiction
  · rintro ⟨r,scope,w,receiver,span⟩
    have exactOne := (source_catalogue_exact _ _ _).mpr w
    exact ⟨r,scope,by cases q; simp_all⟩

inductive Receipt where
  | pure (loc : Location) (q : Query)
  | operation (loc : Location) (q : Query) (origin : Marked.Origin)

def infer (files : List OriginalFile) (path : String) (n : Bytes) : Option Receipt := do
  let (loc,q) ← bindingQuery files path n
  match loc.binding.body with
  | .pureTrue => some (.pure loc q)
  | .direct0 _ _ => (Marked.scan files q).map fun out => .operation loc q out

def SourceReceipt (files : List OriginalFile) (path : String) (n : Bytes) : Receipt → Prop
  | .pure loc q => BodyPicked files path n loc q ∧ loc.binding.body = .pureTrue
  | .operation loc q origin => BodyPicked files path n loc q ∧
      (∃ f o, loc.binding.body = .direct0 f o) ∧ Marked.AuthoredResult files q origin

theorem infer_source_exact (files : List OriginalFile) (path : String) (name : Bytes)
    (r : Receipt) : infer files path name = some r ↔ SourceReceipt files path name r := by
  constructor
  · intro h
    unfold infer at h
    obtain ⟨⟨loc,q⟩,body,check⟩ := Option.bind_eq_some_iff.mp h
    have exactBody := (authored_body_selection_is_exact _ _ _ _ _).mp body
    cases e : loc.binding.body with
    | pureTrue =>
      have eq : Receipt.pure loc q = r := by simpa [e] using check
      cases eq
      exact ⟨exactBody,e⟩
    | direct0 f o =>
      cases scan : Marked.scan files q with
      | none => simp [e,scan] at check
      | some out =>
        have eq : Receipt.operation loc q out = r := by simpa [e,scan] using check
        cases eq
        exact ⟨exactBody,⟨f,o,e⟩,(Marked.scoped_scan_exact _ _ _).mp scan⟩
  · cases r with
    | pure loc q =>
      rintro ⟨src,pure'⟩
      simp [infer,(authored_body_selection_is_exact _ _ _ _ _).mpr src,pure']
    | operation loc q origin =>
      rintro ⟨src,⟨f,o,b⟩,provider⟩
      simp [infer,(authored_body_selection_is_exact _ _ _ _ _).mpr src,b,
        (Marked.scoped_scan_exact _ _ _).mpr provider]

open Yulang.Effects

def exactRow : Receipt → Yulang.Effects.Row (Yulang.Effects.OperationKey Bytes Bytes Unit)
  | .pure _ _ => []
  | .operation _ _ origin => [builtOperation origin.names.family origin.names.operation]

theorem empty_effect_row_is_witnessed_purity_not_failed_search
    (files : List OriginalFile) (path : String) (n : Bytes) (r : Receipt)
    (h : infer files path n = some r) :
    exactRow r = [] ↔ ∃ loc q, r = .pure loc q ∧ BodyPicked files path n loc q ∧ loc.binding.body = .pureTrue := by
  cases r with
  | pure loc q =>
    have ⟨body,pure'⟩ := (infer_source_exact _ _ _ _).mp h
    constructor
    · intro _
      exact ⟨loc,q,rfl,body,pure'⟩
    · intro _
      rfl
  | operation loc q orig => simp [exactRow]

#print axioms at_one_exact
#print axioms source_catalogue_exact
#print axioms authored_body_selection_is_exact
#print axioms infer_source_exact
#print axioms empty_effect_row_is_witnessed_purity_not_failed_search

end Dots.I134.C672.Row
