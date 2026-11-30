import Yulang.GeneralDeclarativeI65I74G21FiniteRepresentativeEffects546

/-! A checked finite representation can certify comparison of anchored literal
arrow views without deciding equality of arbitrary semantic values. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

structure ArrowViewCode (Atom Occ : Type) where
  tag : Nat
  name : Nat
  domain : Atom
  codomain : Atom
  effects : FiniteEffectPair Occ

abbrev ArrowViewMeaning (Atom Occ : Type) :=
  Nat × Nat × Atom × Atom × ((Occ → Prop) × (Occ → Prop))

def ArrowViewCode.meaning {Atom Occ : Type} (x : ArrowViewCode Atom Occ) : ArrowViewMeaning Atom Occ :=
  (x.tag,x.name,x.domain,x.codomain,x.effects.meaning)

def ArrowViewCode.same {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ]
    (x y : ArrowViewCode Atom Occ) : Bool :=
  decide (x.tag = y.tag ∧ x.name = y.name ∧ x.domain = y.domain ∧ x.codomain = y.codomain) &&
    x.effects.same y.effects

theorem finite_arrow_view_code_checks_the_complete_written_tuple
    {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ] (a b : ArrowViewCode Atom Occ) :
    a.same b = true ↔ a.meaning = b.meaning := by
  simp only [ArrowViewCode.same,ArrowViewCode.meaning,Bool.and_eq_true,decide_eq_true_eq,
    both_effect_slots_compare_by_their_actual_occurrence_predicates,Prod.mk.injEq]
  constructor
  · intro ⟨⟨a,b,c,d⟩,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro ⟨a,b,c,d,e⟩
    exact ⟨⟨a,b,c,d⟩,e⟩

def optionalArrowViewComparison {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ] :
    Option (ArrowViewCode Atom Occ) → Option (ArrowViewCode Atom Occ) → Check
  | some a, some b => if a.same b then .yes else .no
  | _, _ => .unknown

theorem a_finite_arrow_code_comparison_cannot_certify_unknown_decodings
    {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ]
    {a b : Option (ArrowViewCode Atom Occ)}
    (known : optionalArrowViewComparison a b ≠ .unknown) :
    ∃ x y, a = some x ∧ b = some y := by
  cases a <;> cases b <;> simp_all [optionalArrowViewComparison]

theorem a_certified_arrow_comparison_is_sound_in_any_injective_actual_encoding
    {Entry Atom Occ Sem : Type} [DecidableEq Atom] [DecidableEq Occ]
    (decode : Entry → Option (ArrowViewCode Atom Occ)) (original : Entry → Sem)
    (encode : ArrowViewMeaning Atom Occ → Sem)
    (faithful : ∀ a b, encode a = encode b → a = b)
    (cert : ∀ e v, decode e = some v → encode v.meaning = original e)
    (a b : Entry) :
    (optionalArrowViewComparison (decode a) (decode b) = .yes → original a = original b) ∧
    (optionalArrowViewComparison (decode a) (decode b) = .no → original a ≠ original b) := by
  constructor <;> intro done
  · have known : optionalArrowViewComparison (decode a) (decode b) ≠ .unknown := by rw [done]; decide
    obtain ⟨x,y,ax,by'⟩ := a_finite_arrow_code_comparison_cannot_certify_unknown_decodings known
    rw [ax,by'] at done
    have h : x.same y = true := by
      by_cases yes : x.same y = true
      · exact yes
      · simp [optionalArrowViewComparison,yes] at done
    exact (cert a x ax).symm.trans ((congrArg encode ((finite_arrow_view_code_checks_the_complete_written_tuple x y).mp h)).trans (cert b y by'))
  · have known : optionalArrowViewComparison (decode a) (decode b) ≠ .unknown := by rw [done]; decide
    obtain ⟨x,y,ax,by'⟩ := a_finite_arrow_code_comparison_cannot_certify_unknown_decodings known
    rw [ax,by'] at done
    intro eq
    have values := faithful x.meaning y.meaning ((cert a x ax).trans (eq.trans (cert b y by').symm))
    have h := (finite_arrow_view_code_checks_the_complete_written_tuple x y).mpr values
    simp [optionalArrowViewComparison,h] at done

end Yulang.G21OriginalKind535.SharedPlace546
