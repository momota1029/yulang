import Yulang.GeneralDeclarativeI65I74G20CrossingSeparation534

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeI65
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)

/-- The tape contains positions only. The reported head and native endpoints
are read from the original declaration and state, never supplied by the tape. -/
structure EndpointTape where
  declarationId : Nat
  argumentOrdinal : Nat
  lowerOrdinal : Nat
  upperOrdinal : Nat
  deriving DecidableEq

structure DirectEndpointRead (s : State) (q : Request) (d : Declaration) (w : EndpointTape) where
  arg : Capture
  pat : Pattern
  left : Origin
  right : Origin
  declaration : w.declarationId = d.id
  argumentAt : q.demand.arguments[w.argumentOrdinal]? = some arg
  patternAt : d.head[w.argumentOrdinal]? = some pat
  leftAt : s.origins[w.lowerOrdinal]? = some left
  rightAt : s.origins[w.upperOrdinal]? = some right
  directLeft : left.slot = arg.lower
  directRight : right.slot = arg.upper
  distinct : left.slot ≠ right.slot
  issuerLeft : left.issuer = q.occurrence
  issuerRight : right.issuer = q.occurrence

def acceptsEndpoints (s : State) (q : Request) (d : Declaration) (w : EndpointTape) : Bool :=
  match q.demand.arguments[w.argumentOrdinal]?, d.head[w.argumentOrdinal]?,
      s.origins[w.lowerOrdinal]?, s.origins[w.upperOrdinal]? with
  | some a, some _, some l, some r =>
    decide (w.declarationId = d.id ∧ l.slot = a.lower ∧ r.slot = a.upper ∧
       l.slot ≠ r.slot ∧ l.issuer = q.occurrence ∧ r.issuer = q.occurrence)
  | _,_,_,_ => false

theorem endpoint_tape_complete_for_direct_original_receipt {s q d w}
    (a : DirectEndpointRead s q d w) : acceptsEndpoints s q d w = true := by
  unfold acceptsEndpoints
  rw [a.argumentAt,a.patternAt,a.leftAt,a.rightAt]
  exact decide_eq_true ⟨a.declaration,a.directLeft,a.directRight,a.distinct,a.issuerLeft,a.issuerRight⟩

theorem endpoint_tape_exact_direct_receipt {s q d w} :
    acceptsEndpoints s q d w = true ↔ Nonempty (DirectEndpointRead s q d w) := by
  constructor
  · intro ok
    cases ha : q.demand.arguments[w.argumentOrdinal]? with
    | none => simp [acceptsEndpoints,ha] at ok
    | some a =>
      cases hp : d.head[w.argumentOrdinal]? with
      | none => simp [acceptsEndpoints,ha,hp] at ok
      | some p =>
        cases hl : s.origins[w.lowerOrdinal]? with
        | none => simp [acceptsEndpoints,ha,hp,hl] at ok
        | some l =>
          cases hr : s.origins[w.upperOrdinal]? with
          | none => simp [acceptsEndpoints,ha,hp,hl,hr] at ok
          | some r =>
            obtain ⟨ident,directL,directR,diff,origL,origR⟩ :
                w.declarationId = d.id ∧ l.slot = a.lower ∧ r.slot = a.upper ∧
                  l.slot ≠ r.slot ∧ l.issuer = q.occurrence ∧ r.issuer = q.occurrence := by
              exact of_decide_eq_true (by simpa only [acceptsEndpoints,ha,hp,hl,hr] using ok)
            exact ⟨⟨a,p,l,r,ident,ha,hp,hl,hr,directL,directR,diff,origL,origR⟩⟩
  · rintro ⟨a⟩
    exact endpoint_tape_complete_for_direct_original_receipt a

theorem endpoint_tape_injective_positions {s q d w} (a b : DirectEndpointRead s q d w) :
    a.arg = b.arg ∧ a.pat = b.pat ∧ a.left = b.left ∧ a.right = b.right :=
  ⟨Option.some.inj (a.argumentAt.symm.trans b.argumentAt),
   Option.some.inj (a.patternAt.symm.trans b.patternAt),
   Option.some.inj (a.leftAt.symm.trans b.leftAt),
   Option.some.inj (a.rightAt.symm.trans b.rightAt)⟩

theorem endpoint_tape_distinct_ordinals {s q d w} (a : DirectEndpointRead s q d w) :
    w.lowerOrdinal ≠ w.upperOrdinal := by
  intro eq
  have same := Option.some.inj (a.leftAt.symm.trans (eq ▸ a.rightAt))
  exact a.distinct (congrArg Origin.slot same)

theorem endpoint_tape_cannot_swap_its_original_sides {s q d w}
    (a : DirectEndpointRead s q d w) :
    acceptsEndpoints s q d
      {w with lowerOrdinal := w.upperOrdinal, upperOrdinal := w.lowerOrdinal} = false := by
  cases ok : acceptsEndpoints s q d
      {w with lowerOrdinal := w.upperOrdinal, upperOrdinal := w.lowerOrdinal} with
  | false => rfl
  | true =>
    obtain ⟨b⟩ := endpoint_tape_exact_direct_receipt.mp ok
    have args := Option.some.inj (a.argumentAt.symm.trans b.argumentAt)
    have swap := Option.some.inj (b.leftAt.symm.trans a.rightAt)
    have same : a.left.slot = a.right.slot :=
      a.directLeft.trans ((congrArg Capture.lower args).trans
        (b.directLeft.symm.trans (congrArg Origin.slot swap)))
    exact (a.distinct same).elim

def asOriginalSites {s q d w} (a : DirectEndpointRead s q d w)
    (window : ModeWindow s a.arg a.pat)
    (left : window.lower = a.left) (right : window.upper = a.right) :
    TwoDistinctPhysicalOrigins s q d :=
  ⟨w.argumentOrdinal,a.arg,a.pat,a.argumentAt,a.patternAt,window,w.lowerOrdinal,w.upperOrdinal,
    by simpa only [left] using a.leftAt,by simpa only [right] using a.rightAt,
    fun same => a.distinct (a.directLeft.trans (same.trans a.directRight.symm)),
    fun same => a.distinct (by simpa only [left,right] using same),
    by simpa only [left] using a.issuerLeft,by simpa only [right] using a.issuerRight⟩

theorem exact_typed_endpoint_read_in_every_fitted_model {s q d w}
    (a : DirectEndpointRead s q d w) (window : ModeWindow s a.arg a.pat)
    (left : window.lower = a.left) (right : window.upper = a.right)
    (m : Model) (fit : Fits s m) :
    WindowMeaning window m ∧ m.nativeSyntax a.arg.lower = some a.left.endpoint ∧
      m.nativeSyntax a.arg.upper = some a.right.endpoint ∧ w.lowerOrdinal ≠ w.upperOrdinal := by
  have x := mode_window_sound window m fit
  exact ⟨x, by simpa only [left,a.directLeft] using x.lower,
    by simpa only [right,a.directRight] using x.upper,endpoint_tape_distinct_ordinals a⟩

end Yulang.G20OriginalEnd534
