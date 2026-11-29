import Yulang.GeneralDeclarativeI65I74OriginalRawTail493

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessRank350 (rank)
open Checker408 (Problem)
open List410 (aliasRanks aliasRanks_eq_on_original_alias410)

def RawTailAliasRankSeparated493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Prop :=
  let s := p.state.core.current.ordinary
  let key := rank w.rootEscape.ranks
  (∀ e ∈ s.equations, key e.left ≠ key a.tail) ∧
    (∀ o ∈ p.state.core.origins, key o.slot ≠ key a.tail)

def checkRawTailAliasRankSeparated493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Bool :=
  let key := rank w.rootEscape.ranks
  (p.state.core.current.ordinary.equations.all (fun e => decide (key e.left ≠ key a.tail))) &&
    p.state.core.origins.all (fun o => decide (key o.slot ≠ key a.tail))

theorem checkRawTailAliasRankSeparated493_exact (p : Problem) (w : OpenWire) (a : RawTailNames493) :
    checkRawTailAliasRankSeparated493 p w a = true ↔ RawTailAliasRankSeparated493 p w a := by
  simp [checkRawTailAliasRankSeparated493, RawTailAliasRankSeparated493, List.all_eq_true]

def checkAliasIsolatedOriginalRawTail493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Bool :=
  checkOriginalRawUnboundTail493 p w a && checkRawTailAliasRankSeparated493 p w a

theorem checkAliasIsolatedOriginalRawTail493_exact (p : Problem) (w : OpenWire) (a : RawTailNames493) :
    checkAliasIsolatedOriginalRawTail493 p w a = true ↔
      (OriginalRawTailFragment493 p w a ∧
        List410.checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true) ∧
      RawTailAliasRankSeparated493 p w a := by
  simp only [checkAliasIsolatedOriginalRawTail493, Bool.and_eq_true,
    checkOriginalRawUnboundTail493_exact,checkRawTailAliasRankSeparated493_exact]

/-- Present rank separation is a sufficient certificate. It does not
compute the full equivalence relation or a completed source route. -/
def OriginalRawTailHasNoAliasedDefinition493 (p : Problem) (a : RawTailNames493) : Prop :=
  ∀ x, GeneralDeclarativeLowerKnown321.Alias p.state.core.current.ordinary a.tail x →
    (∀ e ∈ p.state.core.current.ordinary.equations, e.left ≠ x) ∧
    (∀ o ∈ p.state.core.origins, o.slot ≠ x)

theorem checkedAliasIsolatedOriginalRawTail493_sound {p : Problem} {w : OpenWire} {a : RawTailNames493}
    (checked : checkAliasIsolatedOriginalRawTail493 p w a = true) :
    OriginalRawTailFragment493 p w a ∧ (¬ RootCycle p.state p.root) ∧
      OriginalRawTailHasNoAliasedDefinition493 p a := by
  obtain ⟨unbound,separated⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨raw,safe⟩ := checkedOriginalRawUnboundTail493_excludes_original_root_K2 unbound
  obtain ⟨noRows,noOrigins⟩ := (checkRawTailAliasRankSeparated493_exact p w a).mp separated
  have escaped := ((checkOriginalRawUnboundTail493_exact p w a).mp unbound).2
  have goodRank : aliasRanks p.state.core.current.ordinary (rank w.rootEscape.ranks) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp escaped).1).1
  refine ⟨raw,safe,?_⟩
  intro x ala
  have equalRank := aliasRanks_eq_on_original_alias410 goodRank ala
  exact ⟨fun e present h => noRows e present ((congrArg (rank w.rootEscape.ranks) h).trans equalRank.symm),
    fun o present h => noOrigins o present ((congrArg (rank w.rootEscape.ranks) h).trans equalRank.symm)⟩

theorem checkAliasIsolatedOriginalRawTail493_rejects_actual_aliased_equation
    {p : Problem} {w : OpenWire} {a : RawTailNames493} {x : Nat} {e : Equation}
    (aliased : GeneralDeclarativeLowerKnown321.Alias p.state.core.current.ordinary a.tail x)
    (known : e ∈ p.state.core.current.ordinary.equations) (left : e.left = x) :
    checkAliasIsolatedOriginalRawTail493 p w a = false := by
  cases ran : checkAliasIsolatedOriginalRawTail493 p w a
  · rfl
  · exact False.elim (((checkedAliasIsolatedOriginalRawTail493_sound ran).2.2 x aliased).1 e known left)

theorem checkAliasIsolatedOriginalRawTail493_rejects_actual_aliased_origin
    {p : Problem} {w : OpenWire} {a : RawTailNames493} {x : Nat} {o : Origin}
    (aliased : GeneralDeclarativeLowerKnown321.Alias p.state.core.current.ordinary a.tail x)
    (known : o ∈ p.state.core.origins) (loc : o.slot = x) :
    checkAliasIsolatedOriginalRawTail493 p w a = false := by
  cases ran : checkAliasIsolatedOriginalRawTail493 p w a
  · rfl
  · exact False.elim (((checkedAliasIsolatedOriginalRawTail493_sound ran).2.2 x aliased).2 o known loc)

theorem checkedAliasIsolatedOriginalRawTail493_has_no_raw_constructor_knowledge
    {p : Problem} {w : OpenWire} {a : RawTailNames493}
    (checked : checkAliasIsolatedOriginalRawTail493 p w a = true)
    (tag : GeneralDeclarativeLowerKnown321.Tag) :
    ¬ GeneralDeclarativeLowerKnown321.Knows p.state.core.current.ordinary a.tail tag := by
  rintro ⟨row,present,aliased,_⟩
  exact ((checkedAliasIsolatedOriginalRawTail493_sound checked).2.2 row.left aliased).1 row present rfl

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
