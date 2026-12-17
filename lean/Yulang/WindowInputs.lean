import Yulang.WindowOrigins

/-!
# Signed comparison stacks for the operands of a VM send

Each candidate is surrounded by a path and its exact signed inverse.
This normal form preserves every incoming weight between candidates.
For a fresh send it computes the VM's visibility with no premise about
agreement of a measured mask. A nonzero incoming weight instead follows
the signed balance law. A VM send alone cannot recover source-level debt.

The operation-specific stack is a comparison object. The implementation
does not build it at runtime. Clause bodies remain parameters: the
selection theorem does not identify an instruction address with a body.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Origins

open Directed OperationalTyping
open SignedHandler (cross back)
open Bridge (Site)
open CallbackDenial (GrantSource allows)

variable {n : Nat} {Atom : Type} {s : Shape}

private theorem permit (i : Fin n) (m : Occurrence n Nat) : protect i allowAll m = m := by
  refine Occurrence.ext ?_ ?_
  · rfl
  · intro j; simp [protect, shift, allowAll]

def protections (coord : Nat → Fin n) (causes : List Nat) : SignedHandler.Path n Nat :=
  causes.map (fun i => .protect (coord i) allowNone)

theorem protected_raw (coord : Nat → Fin n) (causes : List Nat) (op : Nat) :
    cross (protections coord causes) (raw op) = ofBarriers op (causes.map coord) := by
  induction causes with
  | nil =>
    refine Occurrence.ext ?_ ?_
    · rfl
    intro i
    simp [cross, protections, raw, ofBarriers]
  | cons x xs ih =>
    change protect (coord x) allowNone (cross (protections coord xs) (raw op)) = _
    rw [ih]
    refine Occurrence.ext ?_ ?_
    · rfl
    intro i
    by_cases eq : i = coord x
    · subst i
      simp [protect, shift, allowNone, ofBarriers]
    · simp [protect, shift, allowNone, ofBarriers, List.count_cons, eq, Ne.symm eq]

/-- At the point of emission, use the original grants and the selected
parent. This identity is valid even for an already signed occurrence. -/
theorem at_source (coord : Nat → Fin n) (src : Source) (links : List GrantSource)
    (owner : Nat) (m : Occurrence n Nat) :
    cross (protections coord ((origin src links).causes owner)) m =
      if owner ∈ src.active ++ src.callers then
        protect (coord owner) (fun _ => src.accepts owner) m
      else m := by
  by_cases here : owner ∈ src.active ++ src.callers
  · rw [ite_eq_left here]
    cases yes : src.accepts owner with
    | false => simp only [origin, here, yes, and_self, ite_true]; rfl
    | true =>
      simp only [origin, here, yes, Bool.true_eq_false, and_false, ite_false]
      exact (permit (coord owner) m).symm
  · simp only [origin, here, false_and, ite_false]
    rfl

theorem guards (coord : Nat → Fin n) (src : Source) (m : Occurrence n Nat) :
    cross (src.guards.map (fun p => .protect (coord p.1) (fun _ => allows src.parent p.2))) m =
      cross (protections coord src.scopes) m := by
  unfold Source.scopes
  induction src.guards with
  | nil => rfl
  | cons p ps ih =>
    cases yes : allows src.parent p.2 <;>
      simp only [List.map_cons, List.filterMap_cons, yes, Bool.false_eq_true, ite_false, ite_true,
        cross, Boundary.transform, ih]
    · rfl
    · exact permit _ _

theorem balance (coord : Nat → Fin n) (m : Occurrence n Nat) (causes : List Nat) :
    Capturable [m.key] (cross (protections coord causes) m) ↔
      ∀ i, m.weights i + ((causes.map coord).count i : Int) = 0 := by
  simp only [Capturable, SignedHandler.cross_key, List.mem_singleton, true_and]
  apply forall_congr'; intro i
  rw [SignedHandler.cross_weights, protected_raw]
  rfl

private def shield (bs : SignedHandler.Path n Nat)
    (tail : Stack n Nat Atom s s) : Stack n Nat Atom s s :=
  bs.foldl (fun xs b => .block .empty (.boundary b) xs) tail

private def undo : SignedHandler.Path n Nat → Stack n Nat Atom s s → Stack n Nat Atom s s
  | [], tail => tail
  | .protect i g :: bs, tail => .block .empty (.boundary (.release i g)) (undo bs tail)
  | .release i g :: bs, tail => .block .empty (.boundary (.protect i g)) (undo bs tail)

private theorem shield_exact (bs : SignedHandler.Path n Nat)
    (tail : Stack n Nat Atom s s) (m : Occurrence n Nat) :
    Bridge.signed m (shield bs tail) = Bridge.signed (cross bs m) tail := by
  induction bs generalizing tail with
  | nil => rfl
  | cons b bs ih =>
    change Bridge.signed m (shield bs (.block .empty (.boundary b) tail)) = _
    rw [ih]
    rfl

private theorem undo_exact (bs : SignedHandler.Path n Nat)
    (tail : Stack n Nat Atom s s) (m : Occurrence n Nat) :
    Bridge.signed m (undo bs tail) = Bridge.signed (back bs m) tail := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih _

/-- An arbitrary choice of bodies. The comparison concerns one
operation and one search. A handler without that operation receives
a distinct key, which cannot be selected by this search. -/
structure Body (n : Nat) (Atom : Type) (s : Shape) where
  gamma : List Shape
  window : Window n Nat Atom s s
  onReturn : Expr n Nat Atom (s :: gamma) s
  onRequest : Expr n Nat Atom (.atom :: .arrow .atom s :: gamma) s
  locals : Locals n Nat Atom gamma

def Route.key (op : Nat) (r : Route) := if r.handles then op else op+1

def assemble (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (op : Nat) : List Route → Stack n Nat Atom s s
  | [] => .last .empty
  | r :: rs =>
    let path := protections coord r.causes
    let code := body r
    shield path (.block code.window
      (.handle (r.key op) code.onReturn code.onRequest code.locals)
      (undo path (assemble coord body op rs)))

/-- Every position sees the original signed request plus its own
unrepaid protections. Even repeated coordinates can be used. -/
theorem signed (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (m : Occurrence n Nat) (rs : List Route) :
    Bridge.signed m (assemble coord body m.key rs) =
      rs.map fun r => Bridge.visible (cross (protections coord r.causes) m) (r.key m.key) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [assemble, shield_exact, Bridge.signed, undo_exact, SignedHandler.back_cross, ih]
    rfl

theorem fresh (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (op : Nat) (rs : List Route) :
    Bridge.signed (raw op) (assemble coord body op rs) = rs.map Route.project := by
  refine (signed coord body (raw op) rs).trans ?_
  apply List.map_congr_left
  intro r _
  rw [protected_raw]
  have key : (ofBarriers op (r.causes.map coord)).key = op := rfl
  cases h : r.handles <;>
    simp [Route.key, Route.project, h, Bridge.visible, raw, key, ofBarriers_zero_iff]
  cases r.causes <;> rfl

/-- Construct the signed stack without reading the VM's current state,
the visited prefix, or the selected clause. -/
def build (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (src : Source) (links : List GrantSource) (prior : List RequestCrossing.Frame)
    (op cursor : Nat) (fs : List RequestCrossing.Frame) : Stack n Nat Atom s s :=
  assemble coord body op (derive src links prior op cursor fs)

def before (src : Source) (links : List GrantSource) (prior : List RequestCrossing.Frame)
    (op : Nat) : RequestCrossing.State :=
  prior.foldl (RequestCrossing.advance op) (start src links)

theorem aligned (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (src : Source) (links : List GrantSource) (prior : List RequestCrossing.Frame)
    (op cursor : Nat) (fs : List RequestCrossing.Frame) :
    Bridge.align op cursor (before src links prior op) fs (raw op)
      (build coord body src links prior op cursor fs) = true := by
  rw [Bridge.align, Bool.and_eq_true, decide_eq_true_eq, build, fresh, projection]
  exact ⟨beq_self_eq_true op, rfl⟩

/-- No alignment or measurement hypothesis. The VM loop instantiated
on the derived operands selects exactly the sequential continuation
of the comparison stack. This includes retries and an exhausted search. -/
theorem kernel (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (src : Source) (links : List GrantSource) (prior : List RequestCrossing.Frame)
    (op cursor : Nat) (fs : List RequestCrossing.Frame) :
    let stop := DispatchKernel.seek op cursor (Bridge.activate (before src links prior op)) 0 fs
    let stack := build coord body src links prior op cursor fs
    ∀ k, Bridge.cut (Bridge.selected fs stop.seen stop.choice) (raw op) k stack =
      some (dispatch (raw op) k stack) :=
  (Bridge.resolve (state := Bridge.activate (before src links prior op))
    (aligned coord body src links prior op cursor fs)).2.2

/-- Compare the unfiltered compiler inputs with the send operands.
The final test recomputes every candidate, even beyond the visited
prefix, directly from those inputs and the raw crossing records. -/
def check (src : Source) (slots : List Slot) (links : List GrantSource)
    (prior : List RequestCrossing.Frame) (op : Nat) (initial guards : List Nat)
    (current : RequestCrossing.State) (cursor : Nat)
    (fs : List RequestCrossing.Frame) (answer : RequestSearch.Answer) (active : List Bool) : Bool :=
  decide (src.selected = slots ∧ slots.map Prod.fst = links.map Prod.fst ∧
    src.denied = initial ∧ src.scopes = guards) &&
  Bridge.checkVisits src.parent links prior op initial guards current cursor fs answer active &&
  decide ((derive src links prior op cursor fs).map Route.project =
    Bridge.masked op cursor current fs)

variable {src : Source} {slots : List Slot} {links : List GrantSource}
  {prior fs : List RequestCrossing.Frame} {op cursor : Nat}
  {hidden masks : List Nat} {current : RequestCrossing.State}
  {actual : RequestSearch.Answer} {active : List Bool}

private theorem before_eq
    (visits : Bridge.checkVisits src.parent links prior op src.denied src.scopes
      current cursor fs actual active = true) :
    current = before src links prior op := by
  have request := (Bridge.visits visits).1
  simp only [MeasuredRequest.checkAfter, Bool.and_eq_true, decide_eq_true_eq] at request
  exact request.1.2.symm

/-- The extra comparison of every position cannot exclude a valid send.
In particular no condition on an unvisited clause body is needed. -/
theorem check_iff :
    check src slots links prior op hidden masks current cursor fs actual active = true ↔
      (src.selected = slots ∧ slots.map Prod.fst = links.map Prod.fst ∧
        src.denied = hidden ∧ src.scopes = masks) ∧
      Bridge.checkVisits src.parent links prior op hidden masks current cursor fs actual active =
        true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨⟨_,_,rfl,rfl⟩,visits⟩ := h
  rw [before_eq visits]
  exact projection ..

theorem inputs
    (ok : check src slots links prior op hidden masks current cursor fs actual active = true) :
    src.selected = slots ∧ slots.map Prod.fst = links.map Prod.fst ∧
    src.denied = hidden ∧ src.scopes = masks ∧
    current = before src links prior op ∧
    Bridge.checkVisits src.parent links prior op hidden masks current cursor fs actual active =
      true := by
  obtain ⟨⟨first,second,rfl,rfl⟩,visits⟩ := check_iff.mp ok
  exact ⟨first, second, rfl, rfl, before_eq visits, visits⟩

/-- A measured search can be replayed against the signed comparison
stack. The only hypothesis is the actual VM test output. -/
theorem measured (coord : Nat → Fin n) (body : Route → Body n Atom s)
    (ok : check src slots links prior op hidden masks current cursor fs actual active = true) :
    let stack := build coord body src links prior op cursor fs
    Bridge.observed active actual.2 = Bridge.ordinal (Bridge.signed (raw op) stack) ∧
    ∀ k d, Bridge.cut (Bridge.observed active actual.2) (raw op) k stack =
        some (dispatch (raw op) k stack) ∧
      Refines (stack.wrap (.ask (raw op) d k.cont)) ((dispatch (raw op) k stack).act d) := by
  obtain ⟨_,_,_,_,eq,test⟩ := inputs ok
  subst current
  exact Bridge.visits_aligned test (aligned coord body src links prior op cursor fs)

end Yulang.UnifiedInference.SequentialExecution.Windows.Origins
