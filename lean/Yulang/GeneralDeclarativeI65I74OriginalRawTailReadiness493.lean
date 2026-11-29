import Yulang.GeneralDeclarativeI65I74OriginalRawTailAlias493

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Tag Knows knows_mono Delayed Ready ready_iff_not_delayed)
open GeneralDeclarativeDemand320 (Demand)
open GeneralDeclarativeWhere319 (Capture)
open Checker408 (Problem)

/-- Restricting the same finite raw State to source- or completed-backed
rows cannot create independent knowledge at the isolated input name. -/
theorem checkedAliasIsolatedOriginalRawTail493_has_no_available_constructor
    {p : Problem} {w : OpenWire} {a : RawTailNames493}
    (checked : checkAliasIsolatedOriginalRawTail493 p w a = true)
    {completed : Nat → Prop}
    (support : Supported p.state.core.current.ordinary completed) (tag : Tag) :
    ¬ Knows (restriction support) a.tail tag := by
  intro known
  have sub : (restriction support).equations ⊆ p.state.core.current.ordinary.equations := by
    intro eq member
    obtain ⟨origin,fromThere,_⟩ := (backed_iff support eq).mp member
    exact support.ordinary fromThere
  exact checkedAliasIsolatedOriginalRawTail493_has_no_raw_constructor_knowledge checked tag
    (knows_mono (s := restriction support) (t := p.state.core.current.ordinary) rfl sub known)

/-- The existing readiness rule delays any actual demand argument with
this original tail as its lower name. The certificate does not construct
a child, select a candidate, or prove a full report. -/
theorem checkedAliasIsolatedOriginalRawTail493_delays_demand_at_that_lower
    {p : Problem} {w : OpenWire} {a : RawTailNames493}
    (checked : checkAliasIsolatedOriginalRawTail493 p w a = true)
    {completed : Nat → Prop}
    (support : Supported p.state.core.current.ordinary completed)
    (d : Demand) (arg : Capture) (originalArg : arg ∈ d.arguments) (sameTail : arg.lower = a.tail) :
    Delayed support d := by
  refine ⟨arg,originalArg,?_⟩
  intro tag
  rw [sameTail]
  exact checkedAliasIsolatedOriginalRawTail493_has_no_available_constructor checked support tag

theorem supported_constructor_at_actual_tail_refutes_alias_isolation493
    {p : Problem} {w : OpenWire} {a : RawTailNames493}
    {completed : Nat → Prop}
    (support : Supported p.state.core.current.ordinary completed)
    {tag : Tag} (known : Knows (restriction support) a.tail tag) :
    checkAliasIsolatedOriginalRawTail493 p w a = false := by
  cases success : checkAliasIsolatedOriginalRawTail493 p w a
  · rfl
  · exact False.elim (checkedAliasIsolatedOriginalRawTail493_has_no_available_constructor
      success support tag known)

theorem checkedAliasIsolatedOriginalRawTail493_cannot_be_ready_at_that_lower
    {p : Problem} {w : OpenWire} {a : RawTailNames493}
    (checked : checkAliasIsolatedOriginalRawTail493 p w a = true)
    {completed : Nat → Prop}
    (support : Supported p.state.core.current.ordinary completed)
    (d : Demand) (arg : Capture) (originalArg : arg ∈ d.arguments) (sameTail : arg.lower = a.tail) :
    ¬ Ready support d := by
  intro ready
  exact (ready_iff_not_delayed (p := support) (d := d)).mp ready
    (checkedAliasIsolatedOriginalRawTail493_delays_demand_at_that_lower
      checked support d arg originalArg sameTail)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
