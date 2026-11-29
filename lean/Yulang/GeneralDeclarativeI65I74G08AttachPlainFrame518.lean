import Yulang.GeneralDeclarativeI65I74G08SupportedLocalReport517
import Yulang.GeneralDeclarativeI65I74G08WholeCaptureScope517

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeHead320 (Equation byMode environment)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCenteredHeadMatExpressions (value)

theorem literal_whole_triples_distinguish_all_three_source_slots518
    (a b : Capture) :
    literalWholeCaptureWord517 a = literalWholeCaptureWord517 b ↔ a = b := by
  cases a; cases b
  simp [literalWholeCaptureWord517, Prod.mk.injEq]

structure PlainLocalAtFrame518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (visibleRows : List Equation)
    (r : LocalPlainWholeReport517) (w : LocalPlainWholeWitness517) where
  read : ExactPlainWholeRead517 s q r.tag (PlainWitnessWire517 r w)
  ordinal : r.declaration = f.ordinal
  declared : read.declared = f.decl
  issuer : read.place.source.issuer = r.issuer
  backed : ∀ row ∈ requiredWholeRows517 r.tag read.place.arg read.place.payload
    read.place.first read.place.second, row ∈ visibleRows
  sameInput : ∀ n ∈ read.tree.binders, f.names.input n = read.place.payload

/-- Positive frame evidence only. A failed read is neither a mismatch
nor a substitute for the exact original roster or for checked B6 input. -/
def attachPlainLocalAtFrame518 {s : I72.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) (r : LocalPlainWholeReport517)
    (w : LocalPlainWholeWitness517) : Option (PlainLocalAtFrame518 f rows r w) := do
  if atDecl : r.declaration = f.ordinal then
    let read ← readExactPlainWhole517 s q r.tag (PlainWitnessWire517 r w)
    if backed : read.place.source.issuer = r.issuer ∧
        ∀ row ∈ requiredWholeRows517 r.tag read.place.arg read.place.payload read.place.first read.place.second,
          row ∈ rows then
      if bound : ∀ n ∈ read.tree.binders, literalWholeCaptureWord517 (f.names.input n) =
          literalWholeCaptureWord517 read.place.payload then
        have selected : read.declared = f.decl := by
          have old := read.atDecl
          change (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.core.current).declarations[r.declaration]? =
            some read.declared at old
          rw [atDecl] at old
          exact Option.some.inj (old.symm.trans f.authored)
        some ⟨read,atDecl,selected,backed.1,backed.2,
          fun n used => (literal_whole_triples_distinguish_all_three_source_slots518 ..).mp (bound n used)⟩
      else none
    else none
  else none

theorem attached_plain_argument_roundtrips_at_its_original_body_and_all_three_slots518
    {s q f rows r w} (a : PlainLocalAtFrame518 (s:=s) (q:=q) f rows r w) :
    attachPlainLocalAtFrame518 f rows r w = some a := by
  cases a with
  | mk read ordinal declared issuer backed sameInput =>
    have selected := exact_plain_group_and_actual_whole_rows_replay_at_their_original_position517 read
    have bound : ∀ n ∈ read.tree.binders, literalWholeCaptureWord517 (f.names.input n) =
        literalWholeCaptureWord517 read.place.payload :=
      fun n inTree => congrArg literalWholeCaptureWord517 (sameInput n inTree)
    unfold attachPlainLocalAtFrame518
    rw [dite_eq_left ordinal]
    simp only [selected,Bind.bind,Option.bind]
    rw [dite_eq_left (And.intro issuer backed),dite_eq_left bound]

theorem attachment_requires_original_declaration_and_never_changes_the_visible_ledger518
    {s : I72.State} {q : I72.Request} (f : AuthoredBodyFrame393 s.core q) (rows : List Equation) (r : LocalPlainWholeReport517)
    (w : LocalPlainWholeWitness517) :
    (attachPlainLocalAtFrame518 f rows r w).isSome = true ↔ Nonempty (PlainLocalAtFrame518 f rows r w) := by
  constructor
  · intro found
    obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp found
    exact ⟨a⟩
  · rintro ⟨a⟩
    simp [attached_plain_argument_roundtrips_at_its_original_body_and_all_three_slots518 a]

theorem exact_same_frame_slot_interprets_every_plain_binder_at_each_original_mode518
    {s q f rows r w} (a : PlainLocalAtFrame518 (s:=s) (q:=q) f rows r w)
    (m : I72.Model) (mode : Mode) :
    Equivalent
      (value (fun md n => environment m.assignment md (byMode (f.names.input n) md))
        mode (normalizedPlainPayloadCode517 a.read.tree))
      (environment m.assignment mode (byMode a.read.place.payload mode)) := by
  apply normalized_plain_payload_after_capturing_all_its_authored_names_is_the_whole_value517
  intro n used
  rw [a.sameInput n used]
  exact GeneralNominalCenteredHeadMatPatternSemantics.eqv_refl _

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
