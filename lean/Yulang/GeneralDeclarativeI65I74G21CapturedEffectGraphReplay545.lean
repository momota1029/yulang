import Yulang.GeneralDeclarativeI65I74G21FixedRowsUniversalGraph545
import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Common (rowLe)
open CommonRoleRegularGraph (successors)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality exists_exact_finite_replay)

def unionEquivCheck (s : State) (table : List (List Common.Occurrence)) (a b : Nat) : Bool :=
  (answerCaptured s table (.var a,.var b) == some .implied) &&
  (answerCaptured s table (.var b,.var a) == some .implied)

def scopedRows (s : State) (seed : Model) (m : {m : Model // ScopedFit s seed m}) : RowAssignment539 :=
  fun n => (m.val.assignment n).2

theorem fixed_scope_equivalence_reader_is_exact_between_actual_written_rows
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (live : ∃ m, ScopedFit s seed m) (a b : Nat) :
    unionEquivCheck s table a b = true ↔ ∀ m, scopedRows s seed m a = scopedRows s seed m b := by
  have ab := (every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    data cap seedOk (.var a,.var b)).2.1
  have ba := (every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    data cap seedOk (.var b,.var a)).2.1
  simp only [unionEquivCheck,Bool.and_eq_true,beq_iff_eq,ab,ba]
  constructor
  · rintro ⟨⟨_,f⟩,_,r⟩ m
    exact Common.rowLe_antisymm (f m.val m.property) (r m.val m.property)
  · intro eq
    refine ⟨⟨live,?_⟩,live,?_⟩
    · intro m hm
      change rowLe (scopedRows s seed ⟨m,hm⟩ a) (scopedRows s seed ⟨m,hm⟩ b)
      rw [eq ⟨m,hm⟩]
      exact Common.rowLe_refl _
    · intro m hm
      change rowLe (scopedRows s seed ⟨m,hm⟩ b) (scopedRows s seed ⟨m,hm⟩ a)
      rw [eq ⟨m,hm⟩]
      exact Common.rowLe_refl _

def chosenRowColor (test : Nat → Nat → Bool) (names : List Nat) (a : Nat) : Nat :=
  (names.find? (test a)).getD a

theorem chosen_color_exactly_names_the_universal_row_equality
    {M : Type} (rows : M → RowAssignment539) (test : Nat → Nat → Bool)
    (exact : ∀ a b, test a b = true ↔ ∀ m, rows m a = rows m b) (names : List Nat) (a b : Nat) (hb : b ∈ names) :
    chosenRowColor test names a = chosenRowColor test names b ↔ ∀ m, rows m a = rows m b := by
  have found (n : Nat) : ∀ m, rows m n = rows m (chosenRowColor test names n) := by
    unfold chosenRowColor
    cases h : names.find? (test n) with
    | none => exact fun _ => rfl
    | some z => exact (exact n z).mp (List.find?_some (p := test n) h)
  constructor
  · intro eq m
    exact (found a m).trans (eq ▸ (found b m).symm)
  · intro eq
    have same : test a = test b := by
      funext n
      apply Bool.eq_iff_iff.mpr
      rw [exact a n,exact b n]
      exact ⟨fun h m => (eq m).symm.trans (h m),fun h m => (eq m).trans (h m)⟩
    unfold chosenRowColor
    rw [same]
    cases h : names.find? (test b) with
    | some v => rfl
    | none =>
      exact False.elim (List.find?_eq_none.mp h b hb ((exact b b).mpr (fun _ => rfl)))

def capturedColors (s : State) (table : List (List Common.Occurrence)) (topology : RowAwareTable539 n) :=
  chosenRowColor (unionEquivCheck s table) (knownRowNames539 topology)

theorem captured_color_names_compare_exactly_the_rows_equal_in_every_scoped_original_fit
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table} (topology : RowAwareTable539 n)
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (live : ∃ m, ScopedFit s seed m) :
    UniversalColorContract topology (scopedRows s seed) (capturedColors s table topology) := by
  intro i j a b _ right
  exact chosen_color_exactly_names_the_universal_row_equality _ _
    (fixed_scope_equivalence_reader_is_exact_between_actual_written_rows data cap seedOk live)
    (knownRowNames539 topology) a b (every_symbolic_row_has_its_original_name_in_the_computed_roster539
      (table := topology) (i := j) right)

def SameScopedWalk (s : State) (seed : Model) (topology : RowAwareTable539 n)
    (colors : Nat → Nat) (root : Fin n) : Prop :=
  let next := successors (rowAwareGraph539 topology colors)
  ∃ first ∈ next root, ∃ last, FiniteWorklist.Path next first last ∧
    ∀ m : {m : Model // ScopedFit s seed m}, InterpretedVertexSame539 topology (scopedRows s seed m) last root

def replayCapturedUniform (s : State) (table : List (List Common.Occurrence)) (pos : Positions p)
    (topology : RowAwareTable539 n) (wires : Fin n → RowAwareNodeWire539 p n) (root : Fin n)
    {l : Nat} (cert : Wire n l) : Option Bool :=
  if answerCaptured s table (.empty,.empty) = some .implied then
    replayRowAwareTable539 s pos topology wires (capturedColors s table topology) root cert
  else none

theorem replay_of_fixed_captured_rows_is_exact_for_one_original_walk_shared_by_all_fits
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table} {pos : Positions p}
    {topology : RowAwareTable539 n} {wires : Fin n → RowAwareNodeWire539 p n}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (live : ∃ m, ScopedFit s seed m)
    (source : checkRowAwareTable539 s pos topology wires = true) (root : Fin n) :
    ((∃ (l : Nat) (cert : Wire n l), replayCapturedUniform s table pos topology wires root cert = some true) ↔
      SameScopedWalk s seed topology (capturedColors s table topology) root) ∧
    ((∃ (l : Nat) (cert : Wire n l), replayCapturedUniform s table pos topology wires root cert = some false) ↔
      ¬ SameScopedWalk s seed topology (capturedColors s table topology) root) := by
  have gate := (every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    data cap seedOk (.empty,.empty)).2.1.mpr ⟨live,fun _ _ => Common.rowLe_refl _⟩
  let g := rowAwareGraph539 topology (capturedColors s table topology)
  have covered : ∀ j, g j ≠ .unresolved := by
    intro j
    cases label : (topology j).label <;> simp [g,rowAwareGraph539,label]
  obtain ⟨m,hm⟩ := live
  have eq (a b : Fin n) := fixed_effect_universal_graph_equals_all_interpreted_models_without_a_single_separator
    ⟨⟨m,hm⟩⟩ (authentic_row_aware_topology_preserves_every_child_kind539 source)
    (captured_color_names_compare_exactly_the_rows_equal_in_every_scoped_original_fit topology data cap seedOk ⟨m,hm⟩) a b
  have same : ReturnsUpToEquality g root ↔ SameScopedWalk s seed topology (capturedColors s table topology) root := by
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      exact ⟨a,ha,b,hb,(eq b root).mp e⟩
    · rintro ⟨a,ha,b,hb,e⟩
      exact ⟨a,ha,b,hb,(eq b root).mpr e⟩
  have yes := exists_exact_finite_replay covered root
  simpa [g,replayCapturedUniform,gate,replayRowAwareTable539,source] using
    And.intro (yes.1.trans same) (yes.2.trans (not_congr same))

theorem an_inconsistent_captured_frame_never_issues_a_false_uniform_graph_certificate
    {s : State} {table} {pos : Positions p} {topology : RowAwareTable539 n}
    {wires : Fin n → RowAwareNodeWire539 p n} {root : Fin n} {l : Nat} {cert : Wire n l}
    (bad : answerCaptured s table (.empty,.empty) = some .noModel) :
    replayCapturedUniform s table pos topology wires root cert = none := by
  simp [replayCapturedUniform,bad]

end Yulang.G21OriginalKind535.FixedEffect545
