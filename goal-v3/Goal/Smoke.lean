import Goal.Impl

/-! # Ground copies in the pure core

These declarative checks of handwritten outputs build with `Goal.Impl`
and use hypotheses for any inference results.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MonoSmoke

private abbrev identity : Expr := .lam (.var 0)
private abbrev targetId : MonoExpr := .lam (.var 0)

private abbrev source : Expr :=
  .letE identity (.record
    [(0, .app (.var 0) (.lit (.int 1))), (1, .app (.var 0) (.lit (.bool true)))])

private abbrev intFn : MonoTy := .arrow .int .int
private abbrev boolFn : MonoTy := .arrow .bool .bool
private abbrev pairTy : MonoTy := .record (.cons 0 .int (.cons 1 .bool .nil))

private abbrev copies : List (MonoTy × MonoExpr) := [(intFn, targetId), (boolFn, targetId)]
private abbrev calls : MonoExpr := .record
  [(0, .app (.var 0) (.lit (.int 1))), (1, .app (.var 1) (.lit (.bool true)))]
private abbrev target : MonoExpr := .letE copies calls

private theorem intRead : ∀ c, Guarantees c (Ty.int : Demand) (Ty.int : MonoTy) := by
  intro c n q h
  cases n <;> cases q <;> exact h

private theorem boolRead : ∀ c, Guarantees c (Ty.bool : Demand) (Ty.bool : MonoTy) := by
  intro c n q h
  cases n <;> cases q <;> exact h

private theorem intArg : Accepts CastTable.empty .int .int := by
  refine ⟨trivial, trivial, ?_⟩
  intro n q h
  cases n <;> cases q <;> exact h

private theorem boolArg : Accepts CastTable.empty .bool .bool := by
  refine ⟨trivial, trivial, ?_⟩
  intro n q h
  cases n <;> cases q <;> exact h

/-- The original program admits the intended v2 type by reopening the value. -/
theorem sourceTyped : Typing ⟨[], []⟩ source pairTy := by
  have hi : LocalTyping [] [] identity intFn := .lam trivial (.var rfl (.parameter trivial intRead))
  have hb : LocalTyping [] [] identity boolFn := .lam trivial (.var rfl (.parameter trivial boolRead))
  -- Check the binding once, then independently at each reference.
  refine .letValue rfl hi (.record (.cons ?_ (.cons ?_ .nil)))
  · exact .app (.var rfl (.poly hi)) (.check .lit intArg)
  · exact .app (.var rfl (.poly hb)) (.check .lit boolArg)

private theorem different : ¬ Subtype intFn boolFn := by
  intro sub
  -- A boolean result is observable even at comparison depth zero.
  have ok : Accepts CastTable.empty boolFn (.arrow .bool .bool) := by
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
    intro n q h
    cases n with
    | zero =>
      cases q <;> try exact h
      rename_i arg result
      cases result <;> exact h
    | succ n =>
      cases q <;> try exact h
      rename_i arg result
      -- At positive depth transfer the domain test at the preceding depth.
      refine ⟨fun test ht => h.1 test (boolArg.2.2 n test ht), ?_⟩
      cases result <;> exact h.2
  have bad := (sub.2.2 _ _ ok).2.2 0 (.call .bool .bool) ⟨trivial, Or.inl rfl⟩
  exact bad.2.elim (by intro eq; cases eq) id

/-- Both calls still refer to the original let and use distinct live copies. -/
theorem faithful : Copy [] source target := by
  refine .letE ?_ ?_ (.record (.cons (.app (.var rfl) .lit)
    (.cons (.app (.var rfl) .lit) .nil)))
  · -- The two arrows are distinguishable by a demand, and both slots occur.
    refine Or.inr ⟨rfl, by decide, ?_, ?_⟩
    · simp only [copies, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
      exact fun h => different h.1
    · intro i hi
      change i < 2 at hi
      have alts : i = 0 ∨ i = 1 := by omega
      rcases alts with rfl | rfl
      · exact .record (List.Mem.head _) (.fn .var)
      · exact .record (List.Mem.tail _ (List.Mem.head _)) (.fn .var)
  · -- Neither copy can mention a sibling.
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .lam (.var rfl)
    obtain rfl := List.mem_singleton.mp mem
    exact .lam (.var rfl)

/-- The result has two fixed function slots and two concrete record fields. -/
theorem targetTyped : MonoTyping [] target pairTy := by
  refine .letE (by simp [copies]) ?_ (.record (.cons ?_ (.cons ?_ .nil)))
  · -- Type each identity in the empty outer context.
    intro b mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .lam trivial (.parameter rfl trivial intRead)
    obtain rfl := List.mem_singleton.mp mem
    exact .lam trivial (.parameter rfl trivial boolRead)
  · exact .app (d := .int) (.var rfl) (.check .lit intArg)
  · exact .app (d := .bool) (.var rfl) (.check .lit boolArg)

/-- Typability of a constant alone cannot witness faithfulness. -/
theorem noConstant (v : Literal) : ¬ Copy [] source (.lit v) := by
  intro h
  cases h

/-- The newly bound parameter cannot be replaced by a captured outer slot. -/
theorem noCapture : ¬ Copy [0, 0] identity (.lam (.var 1)) := by
  intro h
  cases h with
  | lam body =>
    cases body with
    | var found => cases found

/-! ## One invariant center

The constructor holds x and a function consuming x. Its two arguments
use opposite polar views of the same name. Construct a cell at int and
open it in the only arm, whose body calls the stored function on x.
-/

private abbrev payload : List (AnnotationTy (Fin 1)) :=
  [.param 0, .arrow (.param 0) .unit]
private abbrev cell : EnumDecl := ⟨[.invariant], [payload]⟩
private def center : Assignment 1 := fun _ _ => .int
private abbrev mk : GroundTag := ⟨0, 0, 1, center⟩
private abbrev point : MonoTy := .tycon 0 (.inv .int .int .nil)
private abbrev consume : MonoTy := .arrow .int .unit
private abbrev make : MonoTy := .arrow .int (.arrow (.arrow .int .unit) point)

private theorem lookup : GroundTag.Lookup [cell] mk make [.int, consume] point :=
  .decl (d := cell) (payload := payload) (a := center) rfl rfl
    (fun _ => ⟨trivial, trivial, intRead⟩)

private theorem pointValid : point.Valid := by
  refine ⟨trivial, trivial, ?_, trivial⟩
  intro c n q h
  cases n <;> cases q <;> exact h

private theorem consumeArg : Accepts CastTable.empty consume (.arrow .int .unit) := by
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro n q h
  cases n with
  | zero =>
    cases q <;> try exact h
    rename_i arg result
    cases result <;> exact h
  | succ n =>
    cases q <;> try exact h
    rename_i arg result
    refine ⟨fun test ht => h.1 test (intArg.2.2 n test ht), ?_⟩
    cases result <;> exact h.2

private abbrev build : MonoExpr :=
  .app (.app (.ctor mk) (.lit (.int 7))) (.lam (.lit .unit))

private theorem built : MonoTyping [cell] build point :=
  .app (.app (.ctor lookup ⟨trivial, ⟨⟨trivial, trivial⟩, pointValid⟩⟩)
    (.check .lit intArg)) (.check (.lam (d := .int) trivial .lit) consumeArg)

private abbrev openCell : MonoExpr :=
  .caseE build [(.ctor mk 2, .app (.var 1) (.var 0))]

/-- Erasure preserves both tags, the payload order, and the argument references. -/
theorem cellCopy : Copy []
    (.caseE (.app (.app (.ctor 0 0) (.lit (.int 7))) (.lam (.lit .unit)))
      [(.ctor 0 0 2, .app (.var 1) (.var 0))]) openCell :=
  .caseE (.app (.app (.ctor (c := mk)) .lit) (.lam .lit))
    (.cons (pat := .ctor mk 2) (.app (.var rfl) (.var rfl)) .nil)

/-- The single int center supplies both the stored value and the function input. -/
theorem cellTyped : MonoTyping [cell] openCell .unit := by
  refine .caseE built (by simp) ?_ (.cons (locals := [.int, consume]) ?_ ?_ .nil)
  · -- The declaration has exactly one tag and this arm covers it.
    refine Or.inr ⟨0, cell, .inv .int .int .nil, rfl, rfl, rfl, ?_⟩
    intro tag lt
    have eq : tag = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst tag
    exact ⟨_, List.Mem.head _, rfl⟩
  · -- The pattern exposes the point and both its payload types are valid.
    refine ⟨rfl, make, point, lookup, ⟨pointValid, rfl, ?_⟩, ?_⟩
    · change TyArgs.Exposes (.inv .int .int .nil) (.inv .int .int .nil)
      simp [TyArgs.Exposes]
    intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · trivial
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨trivial, trivial⟩
  · exact .app (d := .int) (.var rfl) (.check (.var rfl) intArg)

/-! ## Unused bindings and the value restriction -/

private abbrev unused : MonoExpr :=
  .letE [(.arrow .unit .unit, targetId)] (.lit (.int 9))

/-- An unused identity may be retained at unit → unit. Its RHS is still checked. -/
theorem unusedTyped :
    Copy [] (.letE identity (.lit (.int 9))) unused ∧ MonoTyping [] unused .int := by
  constructor
  · refine .letE (.inl rfl) ?_ .lit
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact .lam (.var rfl)
  · refine .letE (by simp) ?_ .lit
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    refine .lam trivial (.parameter rfl trivial ?_)
    intro c n q h
    cases n <;> cases q <;> exact h

/-- Even an application returning the identity cannot take the duplication path. -/
theorem computedShared (bs : List (MonoTy × MonoExpr)) (body : MonoExpr)
    (h : CopyBlock (.app identity identity) bs body) : bs.length = 1 := by
  rcases h with one | ⟨value, _⟩
  · exact one
  · cases value

/-! ## Ground typing alone accepts a shared top type -/

private abbrev shared : MonoExpr :=
  .letE [(.arrow .any .any, targetId)] (.record
    [(0, .app (.var 0) (.lit (.int 1))), (1, .app (.var 0) (.lit (.bool true)))])

private theorem acceptsAny (t : MonoTy) (valid : t.Valid) :
    Accepts CastTable.empty t .any := by
  refine ⟨valid, trivial, ?_⟩
  intro n q h
  cases n <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

/-- A faithful one-slot translation exists when both results may be forgotten. -/
theorem sharedGround : Copy [] source shared ∧
    MonoTyping [] shared (.record (.cons 0 .any (.cons 1 .any .nil))) := by
  constructor
  · -- Both references designate the one unchanged binder.
    refine .letE (.inl rfl) ?_ (.record (.cons (.app (.var rfl) .lit)
      (.cons (.app (.var rfl) .lit) .nil)))
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact .lam (.var rfl)
  · -- The one fixed domain accepts both arguments.
    refine .letE (by simp) ?_ (.record (.cons ?_ (.cons ?_ .nil)))
    · intro b mem
      obtain rfl := List.mem_singleton.mp mem
      refine .lam trivial (.parameter rfl trivial ?_)
      intro c n q h
      cases n <;> cases q <;> exact h
    · exact .app (d := .any) (.var rfl) (.check .lit (acceptsAny .int trivial))
    · exact .app (d := .any) (.var rfl) (.check .lit (acceptsAny .bool trivial))

/-! ## Reading back a call through weakening

A trial may introduce arbitrary subsumption steps. Strip them at the
block and record, and transfer a call observation back to the fresh slot.
-/

private def base : Literal → MonoTy
  | .int _ => .int | .bool _ => .bool | .unit => .unit

private def First (Γ : List MonoBinding) (t : MonoTy) : MonoExpr → Prop
  | .var i => ∀ u, Γ[i]? = some (.value u) →
      ∀ q, Accepts CastTable.empty t q → Accepts CastTable.empty u q
  | .lit v => ∀ q, Accepts CastTable.empty t q → Accepts CastTable.empty (base v) q
  | .app f a => ∃ (d : Demand) (u : MonoTy),
      MonoLocal [] Γ f (Ty.arrow (p := .producer) d u) ∧ MonoLocal [] Γ a d
  | .letE bs b => ∃ u : MonoTy,
      MonoLocal [] (bs.map (fun a => MonoBinding.value a.1) ++ Γ) b u
  | .record fs => ∃ ts, MonoFields [] Γ fs ts
  | _ => True

private def Inversion (Γ : List MonoBinding) (e : MonoExpr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, t => First Γ t e
  | .demand, _ => True

private theorem peel {Γ e p} {t : Ty Empty p} (h : MonoLocal [] Γ e t) :
    Inversion Γ e t := by
  induction h using MonoLocal.rec
    (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True) with
  | var eq => intro u hu q ok; rw [eq] at hu; cases hu; exact ok
  | @parameter _ _ _ p _ eq _ _ =>
    cases p
    · intro u hu; rw [eq] at hu; cases hu
    · trivial
  | @lit _ v => intro q ok; cases v <;> exact ok
  | app f a _ _ => exact ⟨_, _, f, a⟩
  | @letE _ _ p _ _ _ _ body _ _ =>
    cases p
    · exact ⟨_, body⟩
    · trivial
  | record fs _ => exact ⟨_, fs⟩
  | @subsume _ e t u _ sub ih =>
    change First _ t e at ih
    cases e <;> try exact ih
    · exact fun v hv q ok => ih v hv q (sub.2.2 _ _ ok)
    · exact fun q ok => ih q (sub.2.2 _ _ ok)
  | @probe _ _ _ _ p _ _ _ _ _ => cases p <;> trivial
  | @field p _ _ _ _ _ _ => cases p <;> trivial
  | _ => intros; trivial

private theorem callFits {Γ i v t d u}
    (h : MonoLocal [] Γ (.app (.var i) (.lit v)) (p := .producer) t)
    (atSlot : Γ[i]? = some (.value (.arrow d u))) (vu : u.Valid) :
    Accepts CastTable.empty (base v) d := by
    obtain ⟨input, output, fn, arg⟩ := peel h
    -- The literal must pass the domain chosen by the application.
    let a := base v
    have argOk : Accepts CastTable.empty a input := by
      cases arg with
      | check h ok => exact peel h input ok
    have valid : (Ty.arrow (p := .producer) input output).Valid := by
      cases fn with
      | var eq => rw [atSlot] at eq; cases eq; exact ⟨argOk.2.1, vu⟩
      | parameter eq _ _ => rw [atSlot] at eq; cases eq
      | subsume _ sub => exact sub.2.1
    -- This one demand observes applicability and ignores the result.
    have ok : Accepts CastTable.empty (.arrow input output) (.arrow a .any) := by
      refine ⟨valid, ⟨argOk.1, trivial⟩, ?_⟩
      intro n q hq
      cases n with
      | zero =>
        cases q <;> try exact hq
        rename_i x r
        exact ⟨trivial, (acceptsAny output valid.2).2.2 0 r hq.2⟩
      | succ n =>
        cases q <;> try exact hq
        rename_i x r
        exact ⟨fun z hz => hq.1 z (argOk.2.2 n z hz),
          (acceptsAny output valid.2).2.2 (n+1) r hq.2⟩
    have back := peel fn _ atSlot _ ok
    exact ⟨argOk.1, back.1.1, fun n =>
      (back.2.2 (n+1) (.call a .trivial) ⟨fun _ hz => hz, trivial⟩).1⟩

private def inputOf : Literal → Demand
  | .int _ => .int | .bool _ => .bool | .unit => .unit

private theorem splitInter (c : CastTable) (n : Nat) (q : Probe) (x y : Demand) :
    Probe.holdsAt c n (.inter x y) q ↔
      Probe.holdsAt c n x q ∨ Probe.holdsAt c n y q := by
  cases n <;> cases q <;> simp [Probe.holdsAt, Probe.step]

-- A literal can meet only its own head, top, or intersections of these.
private theorem literalBound (v : Literal) (d : Demand)
    (h : Accepts CastTable.empty (base v) d) (c : CastTable) :
    Guarantees c (inputOf v) d := by
  cases d with
  | param x => exact nomatch x
  | inter x y =>
    have hx : Accepts CastTable.empty (base v) x :=
      ⟨h.1, h.2.1.1, fun n q k => h.2.2 n q ((splitInter _ _ _ _ _).2 (.inl k))⟩
    have hy : Accepts CastTable.empty (base v) y :=
      ⟨h.1, h.2.1.2, fun n q k => h.2.2 n q ((splitInter _ _ _ _ _).2 (.inr k))⟩
    intro n q k
    exact ((splitInter _ _ _ _ _).1 k).elim
      (literalBound v x hx c n q) (literalBound v y hy c n q)
  | any =>
    intro n q k
    cases v <;> cases n <;> cases q <;> first | exact k | exact False.elim k
  | never | record _ =>
    have bad := h.2.2 0 .records trivial
    cases v <;> exact False.elim bad
  | arrow _ out =>
    have bad := h.2.2 0 (.call .unit .trivial) ⟨trivial, by cases out <;> trivial⟩
    cases v <;> exact False.elim bad
  | tycon f args =>
    cases args with
    | nil =>
      have bad := h.2.2 0 (.nominal f) (.inl rfl)
      cases v <;> simp [base, Probe.holdsAt, Probe.step, CastTable.empty] at bad
    | _ =>
      have bad := h.2.2 0 (.applied f _) ⟨rfl, rfl⟩
      cases v <;> exact False.elim bad
  | int | bool | unit =>
    first
    | have hv := h.2.2 0 .int (.inl rfl)
    | have hv := h.2.2 0 .bool (.inl rfl)
    | have hv := h.2.2 0 .unit (.inl rfl)
    cases v <;> simp [base, Probe.holdsAt, Probe.step, CastTable.empty] at hv
    intro n q k
    cases n <;> cases q <;> exact k
termination_by sizeOf d

/-! ## The principal identity shape used by these trials -/

private abbrev ids : Scheme := ⟨1, [], .arrow (.param 0) (.param 0)⟩

private def atLit (v : Literal) : Assignment 1
  | .producer, _ => base v
  | .demand, _ => inputOf v

private abbrev specAt (v : Literal) : Specialization := ⟨ids, atLit v⟩

private theorem allowed (v : Literal) : ids.Allows (atLit v) := by
  refine ⟨?_, ?_, by simp [ids]⟩
  · cases v <;> exact ⟨trivial, trivial⟩
  · intro i
    refine ⟨by cases v <;> trivial, by cases v <;> trivial, ?_⟩
    intro c n q h
    cases v <;> cases n <;> cases q <;> exact h

private abbrev trial (bs : List (MonoTy × MonoExpr)) (fs : List (Nat × MonoExpr)) :=
  MonoExpr.letE bs (.record fs)

private abbrev works (b : MonoExpr) (a : Assignment 1) :=
  ids.Allows a ∧ ∃ t : MonoTy, MonoLocal [] [.value (ids.body.subst a)] b t

private theorem firstCall {bs f g a} (h : works (trial bs [(0, f), (1, g)]) a) :
    ∃ t : MonoTy, MonoLocal []
      (bs.map (fun b => MonoBinding.value b.1) ++ [.value (ids.body.subst a)]) f t := by
  obtain ⟨_, ht⟩ := h.2
  obtain ⟨_, hb⟩ := peel ht
  obtain ⟨_, fields⟩ := peel hb
  cases fields with
  | cons left _ => exact ⟨_, left⟩

private theorem secondCall {bs f g a} (h : works (trial bs [(0, f), (1, g)]) a) :
    ∃ t : MonoTy, MonoLocal []
      (bs.map (fun b => MonoBinding.value b.1) ++ [.value (ids.body.subst a)]) g t := by
  obtain ⟨_, ht⟩ := h.2
  obtain ⟨_, hb⟩ := peel ht
  obtain ⟨_, fields⟩ := peel hb
  cases fields with
  | cons _ rest => cases rest with
    | cons right _ => exact ⟨_, right⟩

private theorem leastLiteral {b v} (a : Assignment 1) (h : works b a)
    (ok : Accepts CastTable.empty (base v) (a .demand 0)) :
    Below 0 (atLit v) a := by
  -- Transfer the argument observation through both views of the same name.
  have lower := literalBound v _ ok
  refine ⟨⟨ok.1, (h.1.2.1 0).2.1, ?_⟩, lower⟩
  intro c d accept
  refine ⟨ok.1, accept.2.1, ?_⟩
  intro n q test
  have seen := lower c n q ((h.1.2.1 0).2.2 c n q (accept.2.2 n q test))
  cases v <;> cases n <;> cases q <;> exact seen

private theorem inflow {b v}
    (arg : ∀ a, works b a → Accepts CastTable.empty (base v) (a .demand 0)) :
    ¬ ∃ a, works b a ∧ a .producer 0 = .never := by
  rintro ⟨a, ha, eq⟩
  have sub := (leastLiteral a ha (arg a ha)).1
  change Subtype (base v) (a .producer 0) at sub
  rw [eq] at sub
  have ok : Accepts CastTable.empty .never (.record .nil) := by
    refine ⟨trivial, trivial, ?_⟩
    intro n q _
    cases n <;> cases q <;> trivial
  have bad := (sub.2.2 _ _ ok).2.2 0 .records trivial
  cases v <;> exact bad

private theorem exactLiteral {b v} (ok : works b (atLit v))
    (arg : ∀ a, works b a → Accepts CastTable.empty (base v) (a .demand 0)) :
    (specAt v).Precise [] b := by
  refine ⟨ok, ?_⟩
  intro i
  have eq : i = 0 := Subsingleton.elim _ _
  subst i
  exact ⟨fun _ a h => leastLiteral a h (arg a h), fun h => (inflow arg h).elim⟩

private abbrev intCall (i : Nat) : MonoExpr := .app (.var i) (.lit (.int 1))
private abbrev boolCall (i : Nat) : MonoExpr := .app (.var i) (.lit (.bool true))

private theorem copiesOk (Γ : List MonoBinding) :
    ∀ b ∈ copies, MonoLocal [] Γ b.2 b.1 := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .lam trivial (.parameter rfl trivial intRead)
  obtain rfl := List.mem_singleton.mp mem
  exact .lam trivial (.parameter rfl trivial boolRead)

private theorem leftPrecise : (specAt (.int 1)).Precise []
    (trial copies [(0, intCall 2), (1, boolCall 1)]) := by
  apply exactLiteral
  · refine ⟨allowed _, pairTy, .letE (by simp [copies]) (copiesOk _) (.record
      (.cons ?_ (.cons ?_ .nil)))⟩
    · exact .app (d := .int) (.var rfl) (.check .lit intArg)
    · exact .app (d := .bool) (.var rfl) (.check .lit boolArg)
  · intro a h
    obtain ⟨_, hf⟩ := firstCall h
    exact callFits hf (u := a .producer 0) rfl (h.1.2.1 0).2.1

private theorem rightPrecise : (specAt (.bool true)).Precise []
    (trial copies [(0, intCall 0), (1, boolCall 2)]) := by
  apply exactLiteral
  · refine ⟨allowed _, pairTy, .letE (by simp [copies]) (copiesOk _) (.record
      (.cons ?_ (.cons ?_ .nil)))⟩
    · exact .app (d := .int) (.var rfl) (.check .lit intArg)
    · exact .app (d := .bool) (.var rfl) (.check .lit boolArg)
  · intro a h
    obtain ⟨_, hf⟩ := secondCall h
    exact callFits hf (u := a .producer 0) rfl (h.1.2.1 0).2.1

variable {I : Env → Expr → Except InferError Scheme}

/-- Given the one-name identity scheme, each of the two slots has the
least admissible instance at its own reference. -/
theorem twoPrecise (hi : I ⟨[], []⟩ identity = .ok ids) :
    Precision I [] source target := by
  refine .letE (slots := [some (specAt (.int 1)), some (specAt (.bool true))])
    (.cons ?_ (.cons ?_ .nil))
    (.cons (.lam (.var ?_)) (.cons (.lam (.var ?_)) .nil))
    (.record (.cons (.app (.var ?_) .lit) (.cons (.app (.var ?_) .lit) .nil)))
  · exact ⟨specAt (.int 1), rfl, rfl, allowed _, hi⟩
  · exact ⟨specAt (.bool true), rfl, rfl, allowed _, hi⟩
  · intro x hx; cases hx
  · intro x hx; cases hx
  · intro x hx; cases hx; exact leftPrecise
  · intro x hx; cases hx; exact rightPrecise

/-- There are no contextual bounds to check on an unused unit instance. -/
theorem unusedPrecise (hi : I ⟨[], []⟩ identity = .ok ids) :
    Precision I [] (.letE identity (.lit (.int 9))) unused := by
  refine .letE (slots := [some (specAt .unit)]) (.cons ?_ .nil)
    (.cons (.lam (.var ?_)) .nil) .lit
  · exact ⟨specAt .unit, rfl, rfl, allowed _, hi⟩
  · intro x hx; cases hx

private abbrev sharedTrial := trial [(.arrow .any .any, targetId)]
  [(0, intCall 1), (1, boolCall 0)]

private theorem narrower : works sharedTrial (atLit (.int 1)) := by
  refine ⟨allowed _, .record (.cons 0 .int (.cons 1 .any .nil)),
    .letE (by simp) ?_ (.record (.cons ?_ (.cons ?_ .nil)))⟩
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    refine .lam trivial (.parameter rfl trivial ?_)
    intro c n q h
    cases n <;> cases q <;> exact h
  · exact .app (d := .int) (.var rfl) (.check .lit intArg)
  · exact .app (d := .any) (.var rfl) (.check .lit (acceptsAny .bool trivial))

private theorem tooWide (a : Assignment 1) (wide : a .producer 0 = .any)
    (precise : Extreme (works sharedTrial) a) : False := by
  -- A real input rules out the free-choice and upper-only branches.
  have lower : ¬ ∃ b, works sharedTrial b ∧ b .producer 0 = .never := by
    apply inflow (v := .int 1)
    intro b hb
    obtain ⟨_, hf⟩ := firstCall hb
    exact callFits hf (u := b .producer 0) rfl (hb.1.2.1 0).2.1
  -- Leastness would make top satisfy an integer observation.
  have sub := ((precise.2 0).1 lower _ narrower).1
  rw [wide] at sub
  exact (sub.2.2 _ _ intArg).2.2 0 .int (.inl rfl)

/-- For the identity scheme even the first reference rules out a single
any → any slot, despite the ground derivation in sharedGround. -/
theorem sharedAny (hi : I ⟨[], []⟩ identity = .ok ids) :
    ¬ Precision I [] source shared := by
  intro h
  cases h with
  | letE slots _ body =>
    cases slots with
    | cons entry rest =>
      cases rest
      obtain ⟨⟨s, a⟩, rfl, eq, _, hs⟩ := entry
      change I ⟨[], []⟩ identity = .ok s at hs
      rw [hi] at hs
      cases hs
      change Ty.arrow (p := .producer) (a .demand 0) (a .producer 0) = .arrow .any .any at eq
      cases body with
      | record fields =>
        cases fields with
        | cons left _ =>
          cases left with
          | app fn _ =>
            cases fn with
            | var check => exact tooWide a (Ty.arrow.inj eq).2 (check _ rfl)

/-! ## A branch join and the limit of the v2 negative grammar -/

private abbrev both : MonoTy := .union .int .bool

private theorem unionObs (c : CastTable) (n : Nat) (q : Probe) :
    Probe.holdsAt c n both q ↔
      Probe.holdsAt c n (Ty.int : MonoTy) q ∧ Probe.holdsAt c n (Ty.bool : MonoTy) q := by
  cases n <;> cases q <;> simp [Probe.holdsAt, Probe.step]

/-- The union is a least common producer for the two branch values. -/
theorem branchJoin : Subtype .int both ∧ Subtype .bool both ∧
    ∀ t, Subtype .int t → Subtype .bool t → Subtype both t := by
  have valid : both.Valid := ⟨trivial, trivial⟩
  refine ⟨⟨trivial, valid, ?_⟩, ⟨trivial, valid, ?_⟩, ?_⟩
  · exact fun c d h => ⟨trivial, h.2.1, fun n q k =>
      ((unionObs c n q).1 (h.2.2 n q k)).1⟩
  · exact fun c d h => ⟨trivial, h.2.1, fun n q k =>
      ((unionObs c n q).1 (h.2.2 n q k)).2⟩
  · intro t l r
    exact ⟨valid, l.2.1, fun c d h => ⟨valid, h.2.1, fun n q k =>
      (unionObs c n q).2 ⟨(l.2.2 c d h).2.2 n q k, (r.2.2 c d h).2.2 n q k⟩⟩⟩

private abbrev flag : EnumDecl := ⟨[], [[], []]⟩
private abbrev tag (i : Nat) : GroundTag := ⟨0, i, 0, fun _ j => Fin.elim0 j⟩
private abbrev choice : MonoExpr :=
  .caseE (.ctor (tag 0)) [(.ctor (tag 0) 0, .lit (.int 1)), (.ctor (tag 1) 0, .lit (.bool true))]

private theorem flagLookup (i : Nat) (h : flag.constructors[i]? = some []) :
    GroundTag.Lookup [flag] (tag i) (.nominal 0) [] (.nominal 0) :=
  .decl (d := flag) (payload := []) (a := (tag i).actual) rfl h (fun j => Fin.elim0 j)

/-- The argument of the proposed identity call can itself produce int | bool. -/
theorem unionArgument : MonoTyping [flag] choice both := by
  refine .caseE (.ctor (flagLookup 0 rfl) trivial) (by simp) ?_
    (.cons (locals := []) ?_ (.subsume .lit branchJoin.1)
      (.cons (locals := []) ?_ (.subsume .lit branchJoin.2.1) .nil))
  · refine Or.inr ⟨0, flag, .nil, rfl, rfl, rfl, ?_⟩
    intro i hi
    change i < 2 at hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨_, List.Mem.head _, rfl⟩
    · exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl⟩
  · exact ⟨rfl, _, _, flagLookup 0 rfl, ⟨trivial, rfl, by simp [TyArgs.Exposes]⟩, by simp⟩
  · exact ⟨rfl, _, _, flagLookup 1 rfl, ⟨trivial, rfl, by simp [TyArgs.Exposes]⟩, by simp⟩

private def common : CastTable := fun x y => (x = .int ∨ x = .bool) ∧ y = .unit

private theorem noCommonHead (d : Demand) (ok : Accepts CastTable.empty both d) :
    ¬ Probe.holdsAt common 0 d .unit := by
  cases d with
  | param x => exact nomatch x
  | inter x y =>
    intro h
    rcases (splitInter _ _ _ _ _).1 h with l | r
    · exact noCommonHead x ⟨ok.1, ok.2.1.1, fun n q k =>
        ok.2.2 n q ((splitInter _ _ _ _ _).2 (.inl k))⟩ l
    · exact noCommonHead y ⟨ok.1, ok.2.1.2, fun n q k =>
        ok.2.2 n q ((splitInter _ _ _ _ _).2 (.inr k))⟩ r
  | int | bool | unit | never =>
    first
    | have bad := ok.2.2 0 .int (.inl rfl)
    | have bad := ok.2.2 0 .bool (.inl rfl)
    | have bad := ok.2.2 0 .unit (.inl rfl)
    | have bad := ok.2.2 0 .records trivial
    simp [Probe.holdsAt, Probe.step, CastTable.empty] at bad
  | tycon _ args => cases args <;> simp [Probe.holdsAt, Probe.step, common]
  | _ => simp [Probe.holdsAt, Probe.step]
termination_by sizeOf d

/-- No v2 demand can admit the join and give the identity's coherent
producer view at that join. The two heads can share a cast to unit. -/
theorem noUnionDomain (d : Demand) (ok : Accepts CastTable.empty both d) :
    ¬ ∀ c, Guarantees c d both := by
  intro read
  exact noCommonHead d ok (read common 0 .unit
    ⟨.inr ⟨.inl rfl, rfl⟩, .inr ⟨.inr rfl, rfl⟩⟩)

/-! ## Remaining branches of the precision rule -/

/-- A feasible bottom and an infeasible top force the greatest admissible
specialization of a single name, even if other smaller ones also work. -/
theorem upperOnly (fits : Assignment 1 → Prop) (a : Assignment 1)
    (lo : ∃ b, fits b ∧ b .producer 0 = .never)
    (hi : ¬ ∃ b, fits b ∧ b .demand 0 = .any) :
    Extreme fits a ↔ fits a ∧ ∀ b, fits b → Below 0 b a := by
  constructor
  · exact fun h => ⟨h.1, (h.2 0).2 lo hi⟩
  · rintro ⟨ok, greatest⟩
    refine ⟨ok, fun i => ?_⟩
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨fun h => (h lo).elim, fun _ _ => greatest⟩

/-- If a use leaves every name free, any feasible ground substitution works. -/
theorem freeChoice {n : Nat} (fits : Assignment n → Prop) (a : Assignment n)
    (ok : fits a) (lo : ∀ i, ∃ b, fits b ∧ b .producer i = .never)
    (hi : ∀ i, ∃ b, fits b ∧ b .demand i = .any) : Extreme fits a :=
  ⟨ok, fun i => ⟨fun h => (h (lo i)).elim, fun _ h => (h (hi i)).elim⟩⟩

/-- Neither payload slot is polymorphic. The ground cell needs no let scheme. -/
theorem cellPrecise : Precision I [cell]
    (.caseE (.app (.app (.ctor 0 0) (.lit (.int 7))) (.lam (.lit .unit)))
      [(.ctor 0 0 2, .app (.var 1) (.var 0))]) openCell := by
  refine .caseE (.app (.app (.ctor (c := mk)) .lit) (.lam .lit))
    (.cons (p := .ctor mk 2) (.app (.var ?_) (.var ?_)) .nil)
  · intro x hx; cases hx
  · intro x hx; cases hx

/-- On a successful input with the displayed RHS scheme, a monomorphizer
returning the shared top slot violates the fourth obligation. -/
theorem sharedNotMono (M : Env → Expr → MonoExpr) (s : Scheme)
    (hi : I ⟨[], []⟩ identity = .ok ids) (success : I ⟨[], []⟩ source = .ok s)
    (out : M ⟨[], []⟩ source = shared) : ¬ Mono I M := by
  intro mono
  have precise := (mono [] source s success).2.1
  rw [out] at precise
  exact sharedAny hi precise

end Yulang.Goal.MonoSmoke
