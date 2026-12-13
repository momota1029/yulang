import Fresh.UnionTailRun

/-! Interpret caller methods directly on the producer trace. Selection
    happens once on a union of exits. An individual exit need not have
    the operations that justified a particular handler. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary Run Valid Reply)
open Fresh.Effect.Branch.Method.Mixed (Pick)
open Fresh.Effect.Branch.Machine renaming emit → emitTerm
open Fresh.Effect.Branch.Machine renaming simulation → simulatesTerm
open Fresh.Effect.Branch.Machine.Seg (start tick)
open Fresh.Effect.Branch.Machine.Seg renaming run → runStack
variable {n : Nat}

def applyMethod (u : Run n) : Pick n → Run n
  | .act h => h.rules.run {} u
  | .role i => u.bind fun
    | none => .ret none
    | some v => Reply.run {vars := [v]} i.body

def interpret (hs : List (Pick n)) (t : Term n) :=
  hs.foldl applyMethod (t.run {})

theorem interpret_wrap (hs : List (Pick n)) (t) : (wrap hs t).run {} = interpret hs t := by
  induction hs generalizing t with
  | nil => rfl
  | cons h hs ih =>
    have step : (h.wrap t).run {} = applyMethod (t.run {}) h := by
      cases h with
      | act => rfl
      | role i => exact Pick.continuation t i {}
    change (wrap hs (h.wrap t)).run {} = _
    rw [ih,interpret,step]
    rfl

theorem Gathers.safe {ts : List (Term n)} {s} (h : Gathers ts s) {t} (mem : t ∈ ts) :
    s.OK (t.run {}) := by
  induction ts generalizing s with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨_,_,ty,tail,rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | m
    · exact (Term.safety _ ty (by simp [Valid])).left _
    · exact (ih tail m).right _

theorem apply_safe {w : Roles n} {h : Pick n} {s t u}
    (step : h.Typing w.catalog s t) (fit : s.OK u) : t.OK (applyMethod u h) := by
  cases h with
  | act h =>
    exact h.rules.inferred ((h.rules.exact ..).mpr step) (by simp [Valid]) fit
  | role i =>
    obtain ⟨v,body,_,_,rfl⟩ := step
    apply fit.seq
    intro x mem
    exact Reply.safe _ body ((show Valid {} {} by simp [Valid]).put mem)

theorem Selects.closed {w : Roles n} {ks s hs} (ty : Selects w ks s hs)
    {u} (fit : s.OK u) :
    ∃ v a, hs.foldl applyMethod u = .ret (some v) ∧
      Action.kind (Fresh.Effect.Branch.point v) = some a := by
  induction ks generalizing hs s u with
  | nil =>
    obtain ⟨⟨pure,ok⟩,rfl⟩ := ty
    obtain ⟨v,eq,m⟩ := fit.closed pure
    obtain ⟨a,e⟩ := ok _ m
    exact ⟨v,a,eq,e⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,_,step,rest,rfl⟩ := ty
    exact ih rest (apply_safe (w := w) step fit)

private theorem enough {q : Fresh.Effect.Branch.Machine.Seg.Config n} {v b}
    (hit : runStack b q = some v) {f} (h : b ≤ f) : runStack f q = some v := by
  induction b generalizing q f with
  | zero => contradiction
  | succ b ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      rw [runStack] at hit ⊢
      cases e : tick q <;> rw [e] at hit
      · exact hit
      · exact ih hit (Nat.le_of_succ_le_succ h)

/-- A finite threshold per exit, independent of recursion depth. -/
def Realizes (hs : List (Pick n)) (t : Term n) :=
  let code := emitTerm (wrap hs t)
  Action.instructions code ≤ Action.nodes t + (hs.map added).sum ∧
  ∃ v x, interpret hs t = .ret (some v) ∧ Payload.convert v = .ok x ∧
    (∀ f, (Payload.mk n code f).execute = .timeout ∨ (Payload.mk n code f).execute = .ok x) ∧
    ∃ b, ∀ f ≥ b, (Payload.mk n code f).execute = .ok x

theorem realizes {w : Roles n} {ks s hs} (ty : Selects w ks s hs)
    {t : Term n} (fit : s.OK (t.run {})) : Realizes hs t := by
  obtain ⟨v,a,eq,k⟩ := ty.closed fit
  obtain ⟨x,val,_⟩ := Action.converted k
  have sim : Fresh.Effect.Branch.Machine.Seg.Models (start (emitTerm (wrap hs t))) (.ret (some v)) := by
    rw [← eq]
    change Fresh.Effect.Branch.Machine.Seg.Models _ (interpret hs t)
    rw [← interpret_wrap]
    exact simulatesTerm _
  refine ⟨wrap_size hs t,v,x,eq,val,?_,?_⟩
  · intro f
    simp only [Payload.execute]
    cases h : runStack f (start (emitTerm (wrap hs t))) with
    | none => exact .inl rfl
    | some r => cases sim.observe h; exact .inr val
  · obtain ⟨b,c,hit,obs⟩ := sim.finite
    cases obs
    refine ⟨b,fun f h => ?_⟩
    simp only [Payload.execute,enough hit h,Option.map_some]
    exact val

namespace Package
variable (p : Package n)

def Methods (c : Choices n) := ∀ r ∈ p.roots, ∃ s,
  Gathers (p.exits r) s ∧ Selects p.roles (p.steps r) s (lookup c r) ∧
    ∀ t ∈ p.exits r, Realizes (lookup c r) t

theorem methods {c} (h : p.Selected c) : p.Methods c := by
  intro r m
  obtain ⟨s,g,ty⟩ := p.chosen h.2 m
  exact ⟨s,g,ty,fun _ mem => realizes ty (g.safe mem)⟩

end Package
end Fresh.Interval.UnionFlow.Tail
