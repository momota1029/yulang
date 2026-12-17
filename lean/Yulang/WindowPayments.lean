import Yulang.WindowPermissions

/-!
# Local cancellation at Callback::transfer

Track both the identity and the *actual* grant of every crossing. The
Rust algorithm uses the newest matching identity. The checker verifies
agreement of the two grants precisely where the algorithm erases them.
No global map from identities to grants is assumed. Untouched occurrences
of the same identity can carry different permissions.

The invariant covers arbitrary signed requests and latent value actions
at all simple shapes. Histories and credits are newest first. The Rust
credit vector is read in reverse.
-/
namespace Yulang.WindowPermissions

open Directed OperationalTyping
open UnifiedInference.SignedHandler (cross back Path)

def compatible (a b : Grant) : Bool :=
  match a.mask, b.mask with
  | none, none => true
  | some xs, some ys => xs.all ys.contains && ys.all xs.contains
  | _, _ => false

theorem compatible_exact {a b : Grant} (ok : compatible a b = true) :
    a.allows = b.allows := by
  funext p
  unfold compatible at ok
  simp only [Grant.allows, CallbackDenial.allows]
  cases ha : a.mask <;> cases hb : b.mask <;> simp [ha, hb, List.all_eq_true] at ok ⊢
  exact ⟨ok.1 p, ok.2 p⟩

structure State where
  windows : History
  credits : History
deriving DecidableEq

/-- Search for a single rightmost credit in Rust vector order. A mismatch
of grants at the point of erasure is reported as a failed certificate. -/
def pay (w : Entry) (gs : History) : History → Option State
  | [] => some ⟨w :: gs, []⟩
  | c :: cs =>
    if w.1 = c.1 then
      if compatible w.2 c.2 then some ⟨gs, cs⟩ else none
    else (pay w gs cs).map fun next => {next with credits := c :: next.credits}

def guard : History → State → Option State
  | [], st => some st
  | w :: ws, st => (guard ws st).bind fun t => pay w t.windows t.credits

def credit (cs : History) (st : State) : State :=
  {st with credits := cs.reverse ++ st.credits}

def transfer (isArg : Bool) (ws cs : History) (st : State) : Option State :=
  if isArg then guard cs.reverse (credit ws st)
  else guard ws (credit cs.reverse st)

variable {A : Type}

structure Action (A : Type) where
  push : Entry → A → A
  pop : Entry → A → A
  undo : ∀ x y, x.1 = y.1 → x.2.allows = y.2.allows → ∀ v, push x (pop y v) = v
  commute : ∀ x y v, push x (pop y v) = pop y (push x v)

namespace Action

variable (a : Action A)

def inwards (ws : History) (v : A) := ws.foldr a.push v
def outwards (cs : History) (v : A) := cs.foldr a.pop v

def apply (st : State) (v : A) := a.outwards st.credits (a.inwards st.windows v)

theorem pay_exact {w : Entry} {gs cs : History} {t : State}
    (ok : pay w gs cs = some t) (v : A) :
    a.apply t v = a.push w (a.apply ⟨gs,cs⟩ v) := by
  induction cs generalizing t with
  | nil =>
    rw [pay, Option.some.injEq] at ok
    subst t
    rfl
  | cons c cs ih =>
    rw [pay] at ok
    split at ok
    · rename_i same
      split at ok
      · rename_i agree
        obtain rfl := Option.some.inj ok
        exact (a.undo w c same (compatible_exact agree) _).symm
      contradiction
    obtain ⟨prev,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    change a.pop c (a.apply prev v) = a.push w (a.pop c (a.apply ⟨gs,cs⟩ v))
    rw [ih h, a.commute]

theorem guard_exact {ws : History} {s t : State} (ok : guard ws s = some t) (v : A) :
    a.apply t v = a.inwards ws (a.apply s v) := by
  induction ws generalizing t with
  | nil =>
    obtain rfl := Option.some.inj ok
    rfl
  | cons w ws ih =>
    obtain ⟨prev,h,paid⟩ := Option.bind_eq_some_iff.mp ok
    exact (a.pay_exact paid v).trans (congrArg (a.push w) (ih h))

theorem credit_exact (cs : History) (st : State) (v : A) :
    a.apply (credit cs st) v = a.outwards cs.reverse (a.apply st v) := by
  simp [apply, credit, outwards]

private theorem slide (w : Entry) (cs : History) (v : A) :
    a.push w (a.outwards cs v) = a.outwards cs (a.push w v) := by
  induction cs with
  | nil => rfl
  | cons c _ ih =>
    simp only [outwards, List.foldr_cons] at *
    rw [a.commute, ih]

private theorem swap (ws cs : History) (v : A) :
    a.inwards ws (a.outwards cs v) = a.outwards cs (a.inwards ws v) := by
  unfold inwards
  induction ws with
  | nil => rfl
  | cons w _ ih => rw [List.foldr_cons, ih, List.foldr_cons, a.slide]

def rewind (st : State) (v : A) :=
  a.outwards st.windows.reverse (a.inwards st.credits.reverse v)

theorem outgoing {ws cs : History} {s t : State}
    (ok : transfer false ws cs s = some t) (v : A) :
    a.apply t v = a.apply ⟨ws,cs⟩ (a.apply s v) := by
  change guard ws (credit cs.reverse s) = some t at ok
  rw [a.guard_exact ok, credit_exact, List.reverse_reverse, a.swap]
  rfl

theorem incoming {ws cs : History} {s t : State}
    (ok : transfer true ws cs s = some t) (v : A) :
    a.apply t v = a.rewind ⟨ws,cs⟩ (a.apply s v) := by
  change guard cs.reverse (credit ws s) = some t at ok
  rw [a.guard_exact ok, credit_exact, a.swap]
  rfl

variable {n : Nat} {Atom : Type} {s : Shape} (coord : Nat → Fin n)

def request : Action (Occurrence n Nat) where
  push w := protect (coord w.1) w.2.allows
  pop c := release (coord c.1) c.2.allows
  undo := by intro x y same eq v; simp [same, eq]
  commute _ _ _ := shifts_commute _ _ _ _ _ _ _

def latent : Action (Value n Nat Atom s) where
  push w := OperationalTransport.value (coord w.1) w.2.allows s .guard
  pop c := OperationalTransport.value (coord c.1) c.2.allows s .release
  undo := by
    intro x y same eq v
    rw [same, eq]
    exact OperationalTransport.value_opposite _ _ _ .release _
  commute _ _ _ := ReturnedVisibility.Transfer.value_commute _ _ _ _ _ _ _

end Action

variable {n : Nat} {Atom : Type} {s a b : Shape} (coord : Nat → Fin n)

def transport (st : State) : Path n Nat :=
  st.credits.map (fun w => .release (coord w.1) w.2.allows) ++ forward coord st.windows

theorem apply_exact (st : State) (o : Occurrence n Nat) :
    (Action.request coord).apply st o = cross (transport coord st) o := by
  obtain ⟨ws,cs⟩ := st
  induction cs with
  | nil =>
    induction ws with
    | nil => rfl
    | cons w _ ih => exact congrArg (protect (coord w.1) w.2.allows) ih
  | cons c _ ih => exact congrArg (release (coord c.1) c.2.allows) ih

theorem rewind_exact (st : State) (o : Occurrence n Nat) :
    (Action.request coord).rewind st o = back (transport coord st) o := by
  obtain ⟨ws,cs⟩ := st
  induction cs generalizing o with
  | nil =>
    induction ws generalizing o with
    | nil => rfl
    | cons w _ ih =>
      simp only [Action.rewind, Action.outwards, List.reverse_cons, List.foldr_append,
        List.foldr_cons, List.foldr_nil]
      exact ih (release (coord w.1) w.2.allows o)
  | cons c _ ih =>
    simp only [Action.rewind, Action.inwards, List.reverse_cons, List.foldr_append,
      List.foldr_cons, List.foldr_nil]
    exact ih (protect (coord c.1) c.2.allows o)

open DirectedHigherOrder (mapBoth mapBoth_comp mapBoth_identity)
open OperationalTransport (value value_arrow tree)

def deliver (st : State) (t : Tree n Nat Atom s) :=
  mapBoth ((Action.request coord).apply st) ((Action.latent coord).apply st) t

def receive (st : State) (t : Tree n Nat Atom s) :=
  mapBoth ((Action.request coord).rewind st) ((Action.latent coord).rewind st) t

private theorem rewind_eq (a : Action A) (st : State) :
    a.rewind st = fun v => st.windows.reverse.foldr a.pop
      (st.credits.reverse.foldr a.push v) := rfl

private theorem call_windows (ws : History) (f : Value n Nat Atom (.arrow a b))
    (t : Tree n Nat Atom a) :
    (Action.latent coord).apply ⟨ws,[]⟩ f t =
      deliver coord ⟨ws,[]⟩ (f (receive coord ⟨ws,[]⟩ t)) := by
  induction ws generalizing t with
  | nil =>
    change f t = mapBoth id id (f (mapBoth id id t))
    simp only [mapBoth_identity]
  | cons w ws ih =>
    change value (coord w.1) w.2.allows (.arrow a b) .guard
      ((Action.latent coord).apply ⟨ws,[]⟩ f) t = _
    rw [value_arrow, ih]
    simp only [tree, deliver, receive, mapBoth_comp, rewind_eq,
      List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rfl

/-- Arbitrary higher-order calls, without uniqueness or coherence
assumptions on stored grants. Every actual crossing is retained. -/
theorem call (st : State) (f : Value n Nat Atom (.arrow a b)) (t : Tree n Nat Atom a) :
    (Action.latent coord).apply st f t = deliver coord st (f (receive coord st t)) := by
  obtain ⟨ws,cs⟩ := st
  induction cs generalizing t with
  | nil => exact call_windows _ _ _ _
  | cons c cs ih =>
    change value (coord c.1) c.2.allows (.arrow a b) .release
      ((Action.latent coord).apply ⟨ws,cs⟩ f) t = _
    rw [value_arrow, ih]
    simp only [tree, deliver, receive, mapBoth_comp, rewind_eq,
      List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rfl

variable {before after : State} {ws cs : History}

/-- Both transfer loops composed with an arbitrary incoming signed state.
This statement does not assume zero weight at any coordinate. -/
theorem transfer_exact {isArg : Bool} (ok : transfer isArg ws cs before = some after)
    (o : Occurrence n Nat) :
    cross (transport coord after) o =
      (if isArg then back else cross) (transport coord ⟨ws,cs⟩)
        (cross (transport coord before) o) := by
  rw [← apply_exact, ← apply_exact]
  cases isArg with
  | false => exact ((Action.request coord).outgoing ok o).trans (apply_exact ..)
  | true => exact ((Action.request coord).incoming ok o).trans (rewind_exact ..)

/-- The same algorithm acts on latent values, including on both
contravariant arguments and covariant nested results. -/
theorem transfer_tree {isArg : Bool} (ok : transfer isArg ws cs before = some after)
    (t : Tree n Nat Atom s) :
    deliver coord after t =
      (if isArg then receive else deliver) coord ⟨ws,cs⟩ (deliver coord before t) := by
  cases isArg with
  | false =>
    simp only [Bool.false_eq_true, ite_false, deliver, mapBoth_comp]
    congr 1 <;> exact funext (Action.outgoing _ ok)
  | true =>
    simp only [ite_true, receive, deliver, mapBoth_comp]
    congr 1 <;> exact funext (Action.incoming _ ok)

theorem transfer_roundtrip {during : State}
    (input : transfer true ws cs before = some during)
    (output : transfer false ws cs during = some after) (o : Occurrence n Nat) :
    cross (transport coord after) o = cross (transport coord before) o := by
  rw [transfer_exact coord output, transfer_exact coord input]
  exact UnifiedInference.SignedHandler.cross_back _ _

/-- Collapse the unspent inverse crossings to the *incoming* signed
weight. Keep all positive crossings whose scopes enclose the selected
delimiter. -/
theorem candidate (live installed : List Nat) (hs : History) (offer : Grant)
    (cs : History) (o : Occurrence n Nat) :
    let incoming := (Action.request coord).outwards cs o
    let current := cross (transport coord ⟨kept live installed hs,cs⟩) o
    (offer.allows o.key ∧ Capturable [o.key] current) ↔
      offer.allows o.key ∧ ∀ i, incoming.weights i +
        (((denials live installed hs o.key).map coord).count i : Int) = 0 := by
  dsimp only
  rw [← apply_exact, Action.apply, ← Action.swap]
  let m := (Action.request coord).outwards cs o
  have hk : m.key = o.key := by
    unfold m Action.outwards
    induction cs with
    | nil => rfl
    | cons c _ ih => exact ih
  have h := signed coord live installed hs offer m
  rw [eligible, hk, ← forward_exact] at h
  have eq := apply_exact coord ⟨kept live installed hs,[]⟩ m
  change (Action.request coord).inwards (kept live installed hs) m =
    cross (forward coord (kept live installed hs)) m at eq
  rw [← eq] at h
  exact h

/-- Only the value transfer omits nonlive and Glob layers. The caller
offer calculation keeps the full history, including inactive scopes. -/
def barriers (live : List Nat) (history : History) :=
  history.filter fun w => RustVisibility.active.eval #v[live.contains w.1, w.2 == .glob]

def allLive (live : List Nat) (history : History) :=
  history.filter fun w => live.contains w.1

theorem Action.selected (a : Action A)
    (neutral : ∀ i, a.push (i, .glob) = id) (live : List Nat) (hs cs : History) (v : A) :
    a.apply ⟨barriers live hs,cs⟩ v = a.apply ⟨allLive live hs,cs⟩ v := by
  apply congrArg (a.outwards cs)
  unfold inwards
  induction hs with
  | nil => rfl
  | cons w hs ih =>
    obtain ⟨i,g⟩ := w
    by_cases h : i ∈ live <;> cases g <;>
      simp [allLive, barriers, RustVisibility.active, RustVisibility.Guard.eval, h, neutral] at ih ⊢
      <;> rw [ih]

/-- Both directions preserve arbitrary signed input under the filter.
The actual grant, rather than a tag indexed by the owner, decides whether
a particular occurrence can be skipped. -/
theorem selected (live : List Nat) (hs cs : History) (o : Occurrence n Nat) :
    let chosen := transport coord ⟨barriers live hs,cs⟩
    let full := transport coord ⟨allLive live hs,cs⟩
    cross chosen o = cross full o ∧ back chosen o = back full o := by
  intro chosen full
  have eq (x : Occurrence n Nat) : cross chosen x = cross full x := by
    unfold chosen full
    rw [← apply_exact, ← apply_exact]
    exact (Action.request coord).selected
      (fun i => BoundarySelection.glob_request (coord i) .guard) live hs cs x
  refine ⟨eq o, ?_⟩
  rw [← UnifiedInference.SignedHandler.back_cross full (back chosen o), ← eq,
    UnifiedInference.SignedHandler.cross_back]

/-- Use the actual selected history and the credit entries to call an
arbitrary higher-order function. No well-formedness premise on a map
from identities to grants is needed. -/
theorem selected_call (live : List Nat) (hs cs : History)
    (f : Value n Nat Atom (.arrow a b)) (t : Tree n Nat Atom a) :
    let selectedState : State := ⟨barriers live hs,cs⟩
    (Action.latent coord).apply ⟨allLive live hs,cs⟩ f t =
      deliver coord selectedState (f (receive coord selectedState t)) := by
  rw [← (Action.latent coord).selected
      (fun i => BoundarySelection.glob_value (coord i) .guard)]
  exact call _ _ _ _

theorem selected_transfer {isArg : Bool} {live : List Nat} {hs : History}
    (sel : barriers live hs = ws)
    (ok : transfer isArg ws cs before = some after) (o : Occurrence n Nat) :
    cross (transport coord after) o =
      (if isArg then back else cross) (transport coord ⟨allLive live hs,cs⟩)
        (cross (transport coord before) o) := by
  subst ws
  rw [transfer_exact coord ok]
  cases isArg with
  | false => exact (selected coord live hs cs _).1
  | true => exact (selected coord live hs cs _).2

/-- An arbitrary erasure with unequal grants is observable even on
fresh input. This justifies validating each erased pair. -/
theorem erasure_iff (i : Nat) (g h : Grant) :
    (∀ o : Occurrence n Nat, protect (coord i) g.allows
      (release (coord i) h.allows o) = o) ↔ g.allows = h.allows := by
  constructor
  · intro undo
    funext p
    have eq := congrArg (fun o => o.weights (coord i)) (undo (raw p))
    cases hg : g.allows p <;> cases hh : h.allows p <;>
      simp [hg, hh, protect, release, shift, raw] at eq ⊢
  · intro eq o
    simp [eq]

end Yulang.WindowPermissions
