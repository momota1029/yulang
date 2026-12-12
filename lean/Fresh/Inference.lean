import Std

namespace Fresh

inductive Base where
  | int | str | bool
  deriving DecidableEq, Repr

/-- Closed parameter types in the pure fragment. -/
inductive Input where
  | any
  | atom (b : Base)
  | field (label : String) (value : Input)
  | arr (input output : Input)
  deriving Repr

inductive Ty where
  | top
  | arr (input : Input) (output : Ty)
  | never
  | atom (b : Base)
  | field (label : String) (value : Ty)
  | join (left right : Ty)
  deriving Repr

inductive Demand where
  | any
  | atom (b : Base)
  | field (label : String) (value : Demand)

  | call (arg : Ty) (result : Demand)

def Input.ty : Input → Ty
  | .any => .top
  | .atom b => .atom b
  | .field l a => .field l a.ty
  | .arr a b => .arr a b.ty

def Input.test : Input → Demand
  | .any => .any
  | .atom b => .atom b
  | .field l a => .field l a.test
  | .arr a b => .call a.ty b.test

private theorem ty_size (a : Input) : sizeOf a.ty = sizeOf a := by
  induction a <;> simp_all [Input.ty]

private theorem test_size (a : Input) : sizeOf a.test = sizeOf a := by
  induction a <;> simp_all [Input.test, ty_size]

/-- One observation at a time. A union must pass on both sides. -/
def accepts : Ty → Demand → Bool
  | .never, _ => true
  | .join s t, d => accepts s d && accepts t d
  | .arr a b, .call u d => accepts u a.test && accepts b d
  | .arr .., .any | .top, .any | .atom _, .any | .field .., .any => true
  | .atom b, .atom c => decide (b = c)
  | .field l t, .field k d => decide (l = k) && accepts t d
  | _, _ => false

termination_by t d => sizeOf t + sizeOf d
decreasing_by all_goals simp [test_size] <;> omega

theorem any_ok (t : Ty) : accepts t .any = true := by
  induction t <;> simp_all [accepts]

def Below (s t : Ty) : Prop :=
  ∀ d, accepts t d = true → accepts s d = true

theorem Below.refl (s : Ty) : Below s s := fun _ h => h

theorem call_mono {u v : Ty} (le : Below u v) (s : Ty) (d : Demand)
    (h : accepts s (.call v d) = true) : accepts s (.call u d) = true := by
  induction s with
  | arr a b =>
    simp [accepts] at h ⊢
    exact ⟨le _ h.1, h.2⟩
  | join a b ia ib =>
    simp [accepts] at h ⊢
    exact ⟨ia h.1, ib h.2⟩
  | _ => simp_all [accepts]

theorem input_exact (a : Input) (s : Ty) :
    accepts s a.test = true ↔ Below s a.ty := by
  induction a generalizing s with
  | any =>
    simp [Input.test, Input.ty, any_ok]
    intro d h
    cases d <;> simp_all [accepts, any_ok]
  | atom b =>
    simp only [Input.test, Input.ty]
    constructor
    · intro h d hd
      cases d <;> simp_all [accepts, any_ok]
    · exact fun h => h _ (by simp [accepts])
  | field l a ih =>
    simp only [Input.test, Input.ty]
    constructor
    · intro h d hd
      cases d with
      | field k e =>
        simp [accepts] at hd
        obtain ⟨rfl, he⟩ := hd
        induction s <;> simp_all [accepts, Below]
      | _ => simp_all [accepts, any_ok]
    · exact fun h => h _ (by simp [accepts, ih, Below.refl])
  | arr a b ia ib =>
    simp only [Input.test, Input.ty]
    constructor
    · intro h d hd
      cases d with
      | call u e =>
        simp [accepts] at hd
        apply call_mono ((ia u).mp hd.1)
        induction s <;> simp_all [accepts, Below]
      | _ => simp_all [accepts, any_ok]
    · exact fun h => h _ (by simp [accepts, ia, ib, Below.refl])

inductive Expr where
  | lam (input : Input) (body : Expr)
  | app (fn arg : Expr)
  | var (i : Nat)
  | lit (kind : Base)
  | branch (cond yes no : Expr)
  | record (label : String) (value : Expr)
  | get (source : Expr) (label : String)

abbrev Env := List Ty

/-- Declarative rules. Projection permits any result justified by the source. -/
inductive Typing : Env → Expr → Ty → Prop where
  | lam {i : Input} : Typing (i.ty :: Γ) body t → Typing Γ (.lam i body) (.arr i t)
  | app : Typing Γ f s → Typing Γ a u →
      (∀ d, accepts t d = true → accepts s (.call u d) = true) →
      Typing Γ (.app f a) t
  | var {Γ : Env} : Γ[i]? = some t → Typing Γ (.var i) t
  | lit : Typing Γ (.lit b) (.atom b)
  | branch : Typing Γ c u → accepts u (.atom .bool) = true →
      Typing Γ a s → Typing Γ b t → Typing Γ (.branch c a b) (.join s t)
  | record : Typing Γ a t → Typing Γ (.record k a) (.field k t)
  | get : Typing Γ a s → Below s (.field k t) → Typing Γ (.get a k) t
  | widen : Typing Γ a s → Below s t → Typing Γ a t

def project (k : String) : Ty → Option Ty
  | .never => some .never
  | .atom _ | .top | .arr .. => none
  | .field l t => if l = k then some t else none
  | .join s t => return .join (← project k s) (← project k t)

theorem project_ok (k : String) (s : Ty) :
    match project k s with
    | none => accepts s (.field k .any) = false
    | some t => ∀ d, accepts s (.field k d) = accepts t d := by
  induction s with
  | never | atom | top | arr => simp [project, accepts]
  | field l t => by_cases h : l = k <;> simp [project, accepts, h]
  | join a b ha hb =>
    cases ea : project k a <;> cases eb : project k b <;>
      simp_all [project, accepts, Option.bind_eq_bind, any_ok]

def invoke (u : Ty) : Ty → Option Ty
  | .never => some .never
  | .arr a b => if accepts u a.test then some b else none
  | .join s t => return .join (← invoke u s) (← invoke u t)
  | _ => none

theorem invoke_ok (u s : Ty) :
    match invoke u s with
    | none => accepts s (.call u .any) = false
    | some t => ∀ d, accepts s (.call u d) = accepts t d := by
  induction s with
  | arr a b => cases h : accepts u a.test <;> simp [invoke, accepts, h]
  | join a b ha hb =>
    cases ea : invoke u a <;> cases eb : invoke u b <;>
      simp_all [invoke, accepts, Option.bind_eq_bind, any_ok]
  | _ => simp [invoke, accepts]

def infer (Γ : Env) : Expr → Option Ty
  | .lam i b => return .arr i (← infer (i.ty :: Γ) b)
  | .app f a => do
    let s ← infer Γ f
    invoke (← infer Γ a) s
  | .var i => Γ[i]?
  | .lit b => some (.atom b)
  | .record k a => return .field k (← infer Γ a)
  | .get a k => do project k (← infer Γ a)
  | .branch c a b => do
    guard (accepts (← infer Γ c) (.atom .bool))
    return .join (← infer Γ a) (← infer Γ b)

theorem sound {Γ : Env} {e : Expr} {t : Ty} (h : infer Γ e = some t) :
    Typing Γ e t := by
  induction e generalizing Γ t with
  | lam i b ih =>
    simp [infer, Option.bind_eq_some_iff] at h
    obtain ⟨_, hb, rfl⟩ := h
    exact .lam (ih hb)
  | app f a fi ai =>
    simp [infer, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, u, hu, ht⟩ := h
    have p := invoke_ok u s
    rw [ht] at p
    exact .app (fi hs) (ai hu) (fun d hd => (p d).trans hd)
  | var => exact .var h
  | lit => simp [infer] at h; subst t; exact .lit
  | record k a ih =>
    simp [infer, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact .record (ih hu)
  | branch c a b ic ia ib =>
    simp [infer, Option.bind_eq_some_iff, guard] at h
    obtain ⟨_, hc, ok, _, ha, _, hb, rfl⟩ := h
    exact .branch (ic hc) ok (ia ha) (ib hb)
  | get a k ih =>
    simp [infer, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, ht⟩ := h
    have p := project_ok k s
    rw [ht] at p
    apply Typing.get (ih hs)
    intro d hd
    cases d with
    | any => exact any_ok _
    | atom | call => simp [accepts] at hd
    | field l d =>
      simp [accepts] at hd
      obtain ⟨rfl, hd⟩ := hd
      exact (p d).trans hd

theorem complete {Γ : Env} {e : Expr} {t : Ty} (h : Typing Γ e t) :
    ∃ s, infer Γ e = some s ∧ Below s t := by
  induction h with
  | @lam _ b t i _ ih =>
    obtain ⟨v, hv, le⟩ := ih
    refine ⟨.arr i v, by simp [infer, hv], ?_⟩
    intro d hd
    cases d <;> simp_all [accepts, Below]
  | @app _ f s a u t _ _ ok fi ai =>
    obtain ⟨r, hr, rs⟩ := fi
    obtain ⟨v, hv, vu⟩ := ai
    have pass : ∀ d, accepts t d = true → accepts r (.call v d) = true :=
      fun d hd => call_mono vu r d (rs _ (ok d hd))
    have p := invoke_ok v r
    cases he : invoke v r with
    | none => simp [he, pass .any (any_ok t)] at p
    | some w =>
      rw [he] at p
      exact ⟨w, by simp [infer, hr, hv, he], fun d hd => (p d).symm.trans (pass d hd)⟩
  | var h => exact ⟨_, h, .refl _⟩
  | lit => exact ⟨_, rfl, .refl _⟩
  | widen _ le ih =>
    obtain ⟨s, hs, sub⟩ := ih
    exact ⟨s, hs, fun d hd => sub d (le d hd)⟩
  | @record _ a t k _ ih =>
    obtain ⟨s, hs, sub⟩ := ih
    refine ⟨.field k s, by simp [infer, hs], ?_⟩
    intro d hd
    cases d <;> simp_all [accepts, Below]
  | branch _ ok _ _ ic ia ib =>
    obtain ⟨u, hu, cu⟩ := ic
    obtain ⟨s, hs, sa⟩ := ia
    obtain ⟨t, ht, tb⟩ := ib
    refine ⟨.join s t, by simp [infer, hu, cu _ ok, hs, ht, guard], ?_⟩
    intro d hd
    simp [accepts] at hd ⊢
    exact ⟨sa d hd.1, tb d hd.2⟩
  | @get _ a s k t _ le ih =>
    obtain ⟨u, hu, sub⟩ := ih
    have p := project_ok k u
    cases hp : project k u with
    | none =>
      have ok := sub (.field k .any) (le _ (by simp [accepts, any_ok]))
      simp [hp, ok] at p
    | some v =>
      rw [hp] at p
      refine ⟨v, by simp [infer, hu, hp], ?_⟩
      intro d hd
      exact (p d).symm.trans (sub _ (le _ (by simp [accepts, hd])))

theorem principal (Γ : Env) (e : Expr) (t : Ty) :
    Typing Γ e t ↔ ∃ s, infer Γ e = some s ∧ Below s t :=
  ⟨complete, fun ⟨_, h, le⟩ => .widen (sound h) le⟩

theorem rejection (Γ : Env) (e : Expr) :
    infer Γ e = none ↔ ¬ ∃ t, Typing Γ e t := by
  constructor
  · rintro h ⟨t, ht⟩
    obtain ⟨_, hs, _⟩ := complete ht
    simp [h] at hs
  · intro h
    cases he : infer Γ e with
    | none => rfl
    | some s => exact False.elim (h ⟨s, sound he⟩)

theorem arrow_order (a b : Input) (s t : Ty) :
    Below (.arr a s) (.arr b t) ↔ Below b.ty a.ty ∧ Below s t := by
  have self := (input_exact b b.ty).mpr (.refl _)
  constructor
  · intro le
    constructor
    · apply (input_exact a b.ty).mp
      have h := le (.call b.ty .any) (by simp [accepts, self, any_ok])
      simpa [accepts, any_ok] using h
    · intro d hd
      have h := le (.call b.ty d) (by simp [accepts, self, hd])
      simp [accepts] at h
      exact h.2
  · rintro ⟨ab, st⟩ d hd
    cases d with
    | call u r =>
      simp [accepts] at hd ⊢
      exact ⟨((input_exact b u).mp hd.1) _ ((input_exact a b.ty).mpr ab), st _ hd.2⟩
    | _ => simp_all [accepts]

end Fresh
