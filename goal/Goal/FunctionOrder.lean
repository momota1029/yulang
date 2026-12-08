import Goal.Order

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FunctionOrder

theorem neverProbe {p : Polarity} (casts : CastTable) (depth : Nat) (probe : Probe) :
    probe.holdsAt casts depth (Ty.never (α := Empty) (p := p)) := by
  cases depth <;> cases probe <;> trivial

theorem acceptsAny (casts : CastTable) (p : MonoTy) : Accepts casts p .any := by
  intro k q h
  cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

theorem subtype_of_probes {source target : MonoTy}
    (inc : ∀ (casts : CastTable) (depth : Nat) (probe : Probe), probe.holdsAt casts depth target →
      probe.holdsAt casts depth source) :
    Subtype source target := by
  intro casts d h k q test
  exact inc casts k q (h k q test)

/-- The argument-side test for producer arrows reads the domain without casts.
Consequently this contravariance premise uses the empty table without changing
the all-cast comparison of the resulting producer arrows. -/
theorem arrow_domain {weak strong : Demand} (result : MonoTy)
    (inc : ∀ (depth : Nat) (probe : Probe), probe.holdsAt CastTable.empty depth weak →
      probe.holdsAt CastTable.empty depth strong) :
    Subtype (.arrow weak result) (.arrow strong result) := by
  apply subtype_of_probes
  intro casts depth probe h
  cases depth with
  | zero => cases probe <;> exact h
  | succ depth =>
    cases probe <;> try exact h
    case call argument q =>
      exact ⟨fun test hw => h.1 test (inc depth test hw), h.2⟩

/-- A `never` probe argument is admissible at every depth, so checking
a function demand always tests its full codomain demand. -/
theorem arrow_output (casts : CastTable) (input : Demand) (output : MonoTy)
    (requiredInput : MonoTy) (requiredOutput : Demand)
    (h : Accepts casts (.arrow input output) (.arrow requiredInput requiredOutput)) :
    Accepts casts output requiredOutput := by
  intro n obs wanted
  cases n with
  | zero =>
    exact (h 0 (.call .never obs) ⟨True.intro, wanted⟩).2
  | succ n =>
    exact (h (n+1) (.call .never obs)
      ⟨fun test _ => neverProbe CastTable.empty n test, wanted⟩).2

/-- Codomain covariance for the actual all-cast-table order, not an assumed
pointwise strengthening of producer subtyping. -/
theorem arrow_result_one {source target : MonoTy} (h : Subtype source target)
    (input : Demand) (casts : CastTable) (demand : Demand)
    (approve : Accepts casts (.arrow input target) demand) :
    Accepts casts (.arrow input source) demand := by
  cases demand with
  | param x => exact nomatch x
  | any => exact acceptsAny _ _
  | never => exact False.elim (approve 0 .int True.intro)
  | int => exact False.elim (approve 0 .int (Or.inl rfl))
  | bool => exact False.elim (approve 0 .bool (Or.inl rfl))
  | unit => exact False.elim (approve 0 .unit (Or.inl rfl))
  | record fs => exact False.elim (approve 0 .records True.intro)
  | nominal n => exact False.elim (approve 0 (.nominal n) (Or.inl rfl))
  | inter left right =>
    have both := (Order.accepts_inter_iff _ _ _ _).mp approve
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨arrow_result_one h input casts left both.1, arrow_result_one h input casts right both.2⟩
  | arrow requiredInput requiredOutput =>
    have out := h casts requiredOutput
      (arrow_output casts input target requiredInput requiredOutput approve)
    intro k probe obs
    cases k <;> cases probe <;> try exact approve _ _ obs
    case zero.call argument test =>
      exact ⟨(approve 0 (.call argument test) obs).1, out 0 test obs.2⟩
    case succ.call k argument test =>
      exact ⟨(approve (k+1) (.call argument test) obs).1, out (k+1) test obs.2⟩
termination_by sizeOf demand

theorem arrow_result {source target : MonoTy} (h : Subtype source target) (input : Demand) :
    Subtype (.arrow input source) (.arrow input target) :=
  fun casts demand approve => arrow_result_one h input casts demand approve

/-- Increasing the cast table (and the interpretation of call arguments)
cannot destroy an observation, at either polarity. -/
private theorem step_cast_mono {c d : CastTable}
    (includes : ∀ i j, c i j → d i j)
    {F G : {p : Polarity} → MonoTy → Ty Empty p → Prop}
    (larger : ∀ {p : Polarity} arg (need : Ty Empty p), F arg need → G arg need)
    {p : Polarity} (ty : Ty Empty p) (probe : Probe)
    (held : Probe.step c F ty probe) : Probe.step d G ty probe := by
  revert probe
  apply Ty.rec (motive_1 := fun _ t =>
    ∀ q, Probe.step c F t q → Probe.step d G t q)
    (motive_2 := fun _ fields =>
      ∀ label q, Probe.step c F (.record fields) (.field label q) →
        Probe.step d G (.record fields) (.field label q))
    (t := ty)
  case param => intro mode no; exact nomatch no
  case never => intro mode q h; cases q <;> exact h
  case any => intro mode q h; cases q <;> exact h
  case int =>
    intro mode q h
    cases q <;> simp [Probe.step] at h ⊢
    all_goals first | exact includes _ _ h | exact h.elim Or.inl (fun edge => Or.inr (includes _ _ edge))
  case bool =>
    intro mode q h
    cases q <;> simp [Probe.step] at h ⊢
    all_goals first | exact includes _ _ h | exact h.elim Or.inl (fun edge => Or.inr (includes _ _ edge))
  case unit =>
    intro mode q h
    cases q <;> simp [Probe.step] at h ⊢
    all_goals first | exact includes _ _ h | exact h.elim Or.inl (fun edge => Or.inr (includes _ _ edge))
  case nominal =>
    intro mode i q h
    cases q <;> simp [Probe.step] at h ⊢
    all_goals first | exact includes _ _ h | exact h.elim Or.inl (fun edge => Or.inr (includes _ _ edge))
  case arrow =>
    intro mode input output _ ih q h
    cases q <;> try exact h
    case call arg test => exact ⟨larger arg input h.1, ih test h.2⟩
  case union =>
    intro a b la lb q h
    cases q <;> try exact True.intro
    all_goals exact ⟨la _ h.1, lb _ h.2⟩
  case inter =>
    intro a b la lb q h
    cases q <;> try exact True.intro
    all_goals exact h.elim (fun x => .inl (la _ x)) (fun y => .inr (lb _ y))
  case record =>
    intro mode fields ih q h
    cases q <;> try exact h
    case field label obs => exact ih label obs h
  case nil => intro mode label q h; exact h
  case cons =>
    intro mode label value rest v r requested q h
    change (if label = requested then Probe.step c F value q
      else Probe.step c F (Ty.record rest) (.field requested q)) at h
    change (if label = requested then Probe.step d G value q
      else Probe.step d G (Ty.record rest) (.field requested q))
    by_cases same : label = requested
    · simp [same] at h ⊢
      exact v q h
    · simp [same] at h ⊢
      exact r requested q h

theorem holds_cast_mono {c d : CastTable} (includes : ∀ i j, c i j → d i j)
    (depth : Nat) {p : Polarity} (ty : Ty Empty p) (probe : Probe)
    (held : probe.holdsAt c depth ty) : probe.holdsAt d depth ty := by
  induction depth generalizing p ty probe with
  | zero => exact step_cast_mono includes (fun _ _ h => h) ty probe held
  | succ depth ih =>
    refine step_cast_mono includes (fun arg _ h test needed => ?_) ty probe held
    exact ih arg test (h test needed)

theorem holds_from_empty (casts : CastTable) (depth : Nat) {p : Polarity}
    (ty : Ty Empty p) (probe : Probe) (held : probe.holdsAt CastTable.empty depth ty) :
    probe.holdsAt casts depth ty :=
  holds_cast_mono (fun _ _ impossible => False.elim impossible) depth ty probe held

/-- Build a function-demand check compositionally. The requirement's argument
is a producer type, which is read using the empty table by a call probe. -/
theorem arrow_accepts_intro (casts : CastTable) (input : Demand) (output : MonoTy)
    (requiredInput : MonoTy) (requiredOutput : Demand)
    (fit : Accepts CastTable.empty requiredInput input)
    (result : Accepts casts output requiredOutput) :
    Accepts casts (.arrow input output) (.arrow requiredInput requiredOutput) := by
  intro k probe held
  cases k <;> cases probe <;> try exact held
  case zero.call argument test =>
    exact ⟨True.intro, result 0 test held.2⟩
  case succ.call k argument test =>
    exact ⟨fun q standard => holds_from_empty casts k argument q (held.1 q (fit k q standard)), result (k+1) test held.2⟩

/-- If the subsumed arrow can take a given producer, so can the principal
arrow under the core's application check. -/
theorem sub_arrow_accepts_argument {d₁ d₂ : Demand} {o₁ o₂ arg : MonoTy}
    (small : Subtype (.arrow d₁ o₁) (.arrow d₂ o₂))
    (fit : Accepts CastTable.empty arg d₂) : Accepts CastTable.empty arg d₁ := by
  have observed := small CastTable.empty (.arrow arg .any)
    (arrow_accepts_intro _ _ _ _ _ fit (acceptsAny _ _))
  intro depth probe required
  have watch := observed (depth+1) (.call arg .trivial) ⟨fun _ held => held, True.intro⟩
  exact watch.1 probe required

/-- The arrow subsumption relation also orders codomains in the same all-cast
sense; probing with the bottom producer isolates the codomain. -/
theorem sub_arrow_result {d₁ d₂ : Demand} {o₁ o₂ : MonoTy}
    (small : Subtype (.arrow d₁ o₁) (.arrow d₂ o₂)) : Subtype o₁ o₂ := by
  intro casts demand known
  have accepts := small casts (.arrow .never demand) (arrow_accepts_intro _ _ _ _ _
    (Order.never_accepts_all_demands _ _) known)
  exact arrow_output _ _ _ _ _ accepts

end Yulang.Goal.FunctionOrder
