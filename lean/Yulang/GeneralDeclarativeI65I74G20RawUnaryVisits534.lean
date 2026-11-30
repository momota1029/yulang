import Yulang.GeneralDeclarativeI65I74ExactEscape410
import Yulang.GeneralDeclarativeInspect321

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeK2Graph321 (View)
open GeneralDeclarativeInspect321 (Visit PatternK2 variable_has_no_visit)
open GeneralDeclarativeGraphRows321 (observed structural)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (State)
open GeneralDeclarativeI65.I72.List410 (ExactEscapeWire checkExactEscape exact_escape_refutes_raw_root_K2410)

def rawUnaryQuery (binder : Nat) : List Nat → Expr
  | [] => .variable binder
  | key :: tail => .nominal key [rawUnaryQuery binder tail]

/-- The exact finite positions actually inspected by a written unary
constructor prefix. Positive shape receipts prevent fabricated visits;
coverage is independent, so unavailable alternate raw positions cannot
silently disappear. The last binder never inspects its bound value. -/
inductive RawUnaryRead (view : View) : Nat → List Nat → List Nat → Prop where
  | done (site) : RawUnaryRead view site [] []
  | step {here child key keys sites} :
      view here (.nominal key [child]) →
      (∀ children, view here (.nominal key children) → ∀ n,
        children[0]? = some n → n = child) →
      RawUnaryRead view child keys sites →
      RawUnaryRead view here (key :: keys) (here :: sites)

theorem old_raw_unary_visits_are_exactly_the_certified_stems
    {view : View} {root keys sites} (chain : RawUnaryRead view root keys sites)
    (binder site : Nat) :
    Visit view root (rawUnaryQuery binder keys) site ↔ site ∈ sites := by
  induction chain with
  | done here =>
    exact ⟨fun v => (variable_has_no_visit v).elim,fun m => (List.not_mem_nil m).elim⟩
  | step shape all rest ih =>
    constructor
    · intro v
      change Visit _ _ (.nominal _ [rawUnaryQuery _ _]) _ at v
      cases v with
      | here => exact List.mem_cons_self
      | nominal raw written physical deeper =>
        have w := List.mem_singleton.mp (List.mem_of_getElem? written)
        cases w
        have i0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.mp written).1)
        subst_vars
        have chosen := all _ raw _ physical
        subst_vars
        exact List.mem_cons_of_mem _ (ih.mp deeper)
    · intro member
      rcases List.mem_cons.mp member with here|tail
      · subst site
        exact .here .nominal
      · exact .nominal (i := 0) shape rfl rfl (ih.mpr tail)

theorem checked_escapes_for_all_actual_stems_exclude_old_pattern_K2
    {s : State} {root keys sites} (chain : RawUnaryRead (structural s) root keys sites)
    {binder : Nat}
    (stable : ∀ site ∈ sites, ∃ w : ExactEscapeWire, checkExactEscape s site w = true) :
    ¬ PatternK2 s root (rawUnaryQuery binder keys) := by
  rintro ⟨site,v,x⟩
  obtain ⟨w,check⟩ := stable site ((old_raw_unary_visits_are_exactly_the_certified_stems chain binder site).mp v)
  exact exact_escape_refutes_raw_root_K2410 check x

end Yulang.G20OriginalEnd534
