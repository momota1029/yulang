import Yulang.GeneralDeclarativeI65I74G21CapturedPairLocalEvidence548

/-! Finite syntax for resolved occurrences in already-fixed arrow values.
No visible metavariable or source annotation is reinterpreted as an effect. -/
namespace Yulang.G21OriginalKind535.FixedEffect545

inductive ResolvedEffectTree where
  | nil
  | occurrence (o : Common.Occurrence)
  | union (left right : ResolvedEffectTree)
  | unresolved (token : Nat)

inductive AllOccurrencesResolved : ResolvedEffectTree → Prop where
  | nil : AllOccurrencesResolved .nil
  | occurrence (o) : AllOccurrencesResolved (.occurrence o)
  | union {a b} :
      AllOccurrencesResolved a → AllOccurrencesResolved b → AllOccurrencesResolved (.union a b)

inductive WrittenEffectOccurrence : ResolvedEffectTree → Common.Occurrence → Prop where
  | leaf (o) : WrittenEffectOccurrence (.occurrence o) o
  | left {l r o} : WrittenEffectOccurrence l o → WrittenEffectOccurrence (.union l r) o
  | right {l r o} : WrittenEffectOccurrence r o → WrittenEffectOccurrence (.union l r) o

def ResolvedEffectTree.collect : ResolvedEffectTree → Option (List Common.Occurrence)
  | .nil => some []
  | .occurrence o => some [o]
  | .union l r => do
      let x ← l.collect
      let y ← r.collect
      pure (x ++ y)
  | .unresolved _ => none

theorem closed_occurrence_syntax_is_readable_exactly_when_all_leaves_are_resolved
    (t : ResolvedEffectTree) :
    (∃ xs, t.collect = some xs) ↔ AllOccurrencesResolved t := by
  constructor
  · induction t with
    | nil => intro _; exact .nil
    | occurrence o => intro _; exact .occurrence o
    | unresolved token => rintro ⟨xs,h⟩; cases h
    | union a b ia ib =>
      rintro ⟨xs,h⟩
      unfold ResolvedEffectTree.collect at h
      obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp rest
      exact .union (ia ⟨l,hl⟩) (ib ⟨r,hr⟩)
  · intro h
    induction h with
    | nil => exact ⟨[],rfl⟩
    | occurrence o => exact ⟨[o],rfl⟩
    | union a b ia ib =>
      obtain ⟨l,hl⟩ := ia
      obtain ⟨r,hr⟩ := ib
      exact ⟨l++r,by simp [ResolvedEffectTree.collect,hl,hr]⟩

theorem collecting_a_resolved_effect_tree_preserves_exactly_the_written_occurrence
    {t : ResolvedEffectTree} {xs : List Common.Occurrence}
    (read : t.collect = some xs) (o : Common.Occurrence) :
    o ∈ xs ↔ WrittenEffectOccurrence t o := by
  induction t generalizing xs with
  | nil =>
    cases Option.some.inj read
    constructor <;> intro h <;> cases h
  | occurrence x =>
    cases Option.some.inj read
    constructor
    · intro h; simp only [List.mem_singleton] at h
      cases h; exact .leaf _
    · intro h; cases h; exact List.Mem.head _
  | unresolved token => cases read
  | union a b ia ib =>
    unfold ResolvedEffectTree.collect at read
    obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨r,hr,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · exact .left ((ia hl).mp h)
      · exact .right ((ib hr).mp h)
    · intro h
      cases h with
      | left h => exact List.mem_append_left _ ((ia hl).mpr h)
      | right h => exact List.mem_append_right _ ((ib hr).mpr h)

def ResolvedEffectTree.row (t : ResolvedEffectTree) : Common.Occurrence → Prop :=
  WrittenEffectOccurrence t

theorem the_collected_effect_row_is_the_independent_written_occurrence_predicate
    {t : ResolvedEffectTree} {xs : List Common.Occurrence} (read : t.collect = some xs) :
    (fun o => o ∈ xs) = t.row := by
  funext o
  exact propext (collecting_a_resolved_effect_tree_preserves_exactly_the_written_occurrence read o)

end Yulang.G21OriginalKind535.FixedEffect545
