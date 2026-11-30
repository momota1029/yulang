import Yulang.GeneralDeclarativeI65I74G21FiniteArrowRepresentatives546
import Yulang.GeneralDeclarativeWitnessDeclaredState357

/-! The checked code has the actual original nominal-view representation as
its meaning. This is representation equality, not language type equivalence. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

open GeneralDeclarativeWitnessDeclaredState357 (Value)
open CommonNominalFullCarrier (Ty)

def encodeActualFiniteArrow {Atom : Type}
    (atom : Atom → Ty) (v : ArrowViewMeaning Atom Common.Occurrence) : Value :=
  let (tag,name,a,b,r,s) := v
  ⟨tag,name,[.inl (CommonNominalFullCarrier.arrow (atom a) r (atom b) s)]⟩

theorem the_actual_nominal_value_encoding_retains_all_arrow_fields
    {Atom : Type} (atom : Atom → Ty) (inj : ∀ a b, atom a = atom b → a = b)
    (a b : ArrowViewMeaning Atom Common.Occurrence)
    (eq : encodeActualFiniteArrow atom a = encodeActualFiniteArrow atom b) : a = b := by
  rcases a with ⟨t,n,i,o,r,s⟩
  rcases b with ⟨t',n',i',o',r',s'⟩
  simp only [encodeActualFiniteArrow,Value.mk.injEq,List.cons.injEq,Sum.inl.injEq,
    CommonNominalFullCarrier.arrow,CommonNominalSyntax.Layer.arrow.injEq,and_true] at eq
  rcases eq with ⟨ht,hn,hi,hr,ho,hs⟩
  cases ht; cases hn; cases inj _ _ (CommonNominalSyntax.State.node.inj hi); cases inj _ _ (CommonNominalSyntax.State.node.inj ho); cases hr; cases hs
  rfl

theorem an_actual_certified_nominal_arrow_comparison_never_invents_equalities
    {Entry Atom : Type} [DecidableEq Atom] (atom : Atom → Ty)
    (inj : ∀ a b, atom a = atom b → a = b)
    (decode : Entry → Option (ArrowViewCode Atom Common.Occurrence))
    (original : Entry → Value)
    (checked : ∀ e v, decode e = some v → encodeActualFiniteArrow atom v.meaning = original e)
    (a b : Entry) :
    (optionalArrowViewComparison (decode a) (decode b) = .yes → original a = original b) ∧
    (optionalArrowViewComparison (decode a) (decode b) = .no → original a ≠ original b) :=
  a_certified_arrow_comparison_is_sound_in_any_injective_actual_encoding
    decode original (encodeActualFiniteArrow atom)
    (the_actual_nominal_value_encoding_retains_all_arrow_fields atom inj) checked a b

end Yulang.G21OriginalKind535.SharedPlace546
