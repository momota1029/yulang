import Fresh.EffectFromInferred

/-! In the closed scalar fragment the raw node for the body cannot
    be another arrow of the same function. A variable may still be
    unresolved, in which case over-application can be deferred. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {ns : Nodes 0 k} {le : Order k}

def Terminal (ns : Nodes 0 k) (z : Ref k) :=
  ∀ a ri b ro, layout ns z ≠ .arrow a ri b ro

def BaseScope (ns : Nodes 0 k) (Γ : Context k) :=
  ∀ i t, Γ i = some t → Terminal ns t

theorem BaseScope.put_one {Γ x t} (ctx : BaseScope ns Γ) (endAt : Terminal ns t) :
    BaseScope ns (put Γ x t) := by
  intro i v e
  by_cases same : x = i
  · simp [put,overlay,single,same] at e
    exact e ▸ endAt
  · simp [put,overlay,single,same] at e
    exact ctx i v e

theorem BaseScope.positional {Γ xs} {a : Slots k (List.length xs)}
    (ctx : BaseScope ns Γ) (h : ∀ j, layout ns (addr (a j false)) = .var) :
    BaseScope ns (locals Γ xs a) := by
  induction xs generalizing Γ with
  | nil => exact ctx
  | cons x xs ih =>
    have term : Terminal ns (addr (a 0 false)) := by
      intro _ _ _ _
      rw [h]
      exact fun bad => by contradiction
    exact ih (a := shift a) (ctx.put_one (x := x) term) fun j => h j.succ

theorem Term.terminal {Γ t} {e : Term} (ctx : BaseScope ns Γ) (ty : e.Types le Γ t) :
    Terminal ns t := by
  have i : Terminal ns int := by intro _ _ _ _ h; cases h
  have b : Terminal ns bool := by intro _ _ _ _ h; cases h
  induction e generalizing Γ t with
  | num => cases ty; exact i
  | bit => cases ty; exact b
  | var => exact ctx _ _ ty
  | add => obtain ⟨_,_,_,_,_,_,rfl⟩ := ty; exact i
  | zero => obtain ⟨_,_,_,rfl⟩ := ty; exact b
  | bind x _ _ il ir =>
    obtain ⟨u,h,g⟩ := ty
    exact ir (ctx.put_one (x := x) (il ctx h)) g

theorem Spine.limit {t xs a f us z} (shape : Spine ns t xs a f) (endAt : Terminal ns t)
    (app : Applied ns le f us z) : us.length ≤ xs.length := by
  induction xs generalizing us f with
  | nil =>
    cases app with
    | stop => exact Nat.le_refl _
    | step edge _ _ =>
      change _ = t at shape
      rw [shape] at edge
      exact False.elim (endAt _ _ _ _ edge)
  | cons x xs ih =>
    cases app with
    | stop => exact Nat.zero_le _
    | step edge _ next =>
      obtain ⟨_,node,tail⟩ := shape
      cases node.symm.trans edge
      exact Nat.succ_le_succ (ih tail next)

theorem Defines.limit {xs body Γ ps a sig us z} (h : Defines le xs body Γ ps a sig)
    (u : Unique a) (ctx : BaseScope sig.fn.nodes Γ)
    (app : Applied sig.fn.nodes le sig.fn.root us z) : us.length ≤ xs.length := by
  induction ps generalizing Γ sig with
  | nil =>
    obtain ⟨t,b,rfl⟩ := h
    exact (curry_exact t xs a u).limit
      (Term.terminal (ctx.positional (variable_input t xs a u)) b) app
  | cons p ps ih =>
    obtain ⟨_,_,tail,rest,rfl⟩ := h
    have term : Terminal tail.fn.nodes (addr (a 0 true)) := by
      intro i ri j ro edge
      rw [layout_addr] at edge
      have used : tail.fn.nodes (a 0 true) ≠ .var := by rw [edge]; exact fun bad => by contradiction
      obtain ⟨idx,eq⟩ := rest.owned _ used
      exact u.separate idx true true eq
    exact ih (sig := tail) rest u.shifted (ctx.put_one term) app

theorem Program.limit (p : Program) {S : Type} {z} {m : Graph 0 S} {v} (h : p.Typing z m v) :
    p.args.arity ≤ p.positional.length := by
  obtain ⟨_,_,_,defn,actual,sup,_,_,app⟩ := h
  rw [← Arguments.used_length actual sup]
  exact defn.limit (unique _) (fun _ _ bad => by cases bad) app

end Fresh.Effect.Branch.Regular.Nested.Args.Source
