import Yulang.PathBounds

/-!
# Solving on one copy of each declaration

A graph point names its definition and local port. A frame identifies an
individual application, not merely its callee. The explicit semantics copies
points by the whole stack, including repeated sites in recursion. The finite
rules use just pairs of points. No bound on stack depth is needed.
-/
namespace Yulang.MatchedPaths
open PathBounds

universe u w
structure System (V : Type u) (C : Type w) where
  flow : V → V → Prop
  enter : C → V → V → Prop
  leave : C → V → V → Prop

variable {V : Type u} {C : Type w} (g : System V C)

inductive Step : List C × V → List C × V → Prop
  | flow {s x y} : g.flow x y → Step (s,x) (s,y)
  | enter {s c x y} : g.enter c x y → Step (s,x) (c::s,y)
  | leave {s c x y} : g.leave c x y → Step (c::s,x) (s,y)

inductive Summary : V → V → Prop
  | refl {x} : Summary x x
  | flow {x y} : g.flow x y → Summary x y
  | seq {x y z} : Summary x y → Summary y z → Summary x z
  | call {c x a b y} : g.enter c x a → Summary a b → g.leave c b y → Summary x y

/-- An already derived fact can be used at any call depth. -/
theorem resume {x y} (h : Summary g x y) (s : List C) {root}
    (p : Path (Step g) root (s,x)) : Path (Step g) root (s,y) := by
  induction h generalizing s with
  | refl => exact p
  | flow e => exact .snoc p (.flow e)
  | seq _ _ left right => exact right s (left s p)
  | call start _ stop ih => exact .snoc (ih _ (.snoc p (.enter start))) (.leave stop)

/-- A partial run has one unmatched entry per stack frame, separated by
complete subqueries. No assumption about the first later return. -/
private inductive Trail (root : V) : List C × V → Prop
  | bottom {y} : Summary g root y → Trail root ([],y)
  | pushed {s c x a y} : Trail root (s,x) → g.enter c x a → Summary g a y →
      Trail root (c::s,y)

private theorem trail {x y} (p : Path (Step g) ([],x) y) : Trail g x y := by
  induction p with
  | nil => exact .bottom .refl
  | snoc _ e ih =>
    cases e with
    | flow f =>
      cases ih with
      | bottom q => exact .bottom (.seq q (.flow f))
      | pushed prev start q => exact .pushed prev start (.seq q (.flow f))
    | enter start => exact .pushed ih start .refl
    | leave stop =>
      cases ih with
      | pushed prev start inner =>
        have segment := Summary.call start inner stop
        cases prev with
        | bottom q => exact .bottom (.seq q segment)
        | pushed rest e q => exact .pushed rest e (.seq q segment)

theorem exact_iff (x y : V) :
    Summary g x y ↔ Path (Step g) ([],x) ([],y) := by
  constructor
  · intro h
    exact resume g h [] .nil
  · intro p
    cases trail g p with
    | bottom q => exact q

structure ClosedUnder (r : V → V → Prop) : Prop where
  refl : ∀ x, r x x
  flow : ∀ {x y}, g.flow x y → r x y
  seq : ∀ {x y z}, r x y → r y z → r x z
  call : ∀ {c x a b y}, g.enter c x a → r a b → g.leave c b y → r x y

theorem least {r} (hr : ClosedUnder g r) {x y} (h : Summary g x y) : r x y := by
  induction h with
  | refl => exact hr.refl _
  | flow e => exact hr.flow e
  | seq _ _ left right => exact hr.seq left right
  | call e _ f ih => exact hr.call e ih f

/-- Every true pair needs a derivation, but the finite table's closure
suffices to certify that no reachable pair was missed. -/
theorem certificate {r} (hr : ClosedUnder g r)
    (derived : ∀ x y, r x y → Summary g x y) (x y : V) :
    r x y ↔ Path (Step g) ([],x) ([],y) :=
  (Iff.intro (derived x y) (least g hr)).trans (exact_iff g x y)

/-- Erasing the call-site distinction equates two unrelated occurrences. -/
theorem erased_counterexample :
    (∃ h : Bool → Bool, ∀ i, (i = true → h i = true) ∧ (h i = true → i = true)) ∧
    ¬ (∃ h : Bool, ∀ i : Bool, (i = true → h = true) ∧ (h = true → i = true)) := by
  refine ⟨⟨id, fun _ => ⟨id, id⟩⟩, ?_⟩
  rintro ⟨_, q⟩
  exact Bool.false_ne_true ((q false).2 ((q true).1 rfl))

end Yulang.MatchedPaths
