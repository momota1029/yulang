import Fresh.Inference

namespace Fresh

inductive Raw where
  | lam (body : Raw)
  | app (fn arg : Raw)
  | var (i : Nat)
  | lit (kind : Base)
  | branch (cond yes no : Raw)
  | record (label : String) (value : Raw)
  | get (source : Raw) (label : String)

/-- Each binder chooses its own input, shared by all uses of that binder. -/
inductive Derives (allow : Input → Prop) : Env → Raw → Ty → Prop where
  | lam : allow i → Derives allow (i.ty :: Γ) body t →
      Derives allow Γ (.lam body) (.arr i t)
  | app : Derives allow Γ f s → Derives allow Γ a u →
      (∀ d, accepts t d = true → accepts s (.call u d) = true) →
      Derives allow Γ (.app f a) t
  | var {Γ : Env} : Γ[i]? = some t → Derives allow Γ (.var i) t
  | lit : Derives allow Γ (.lit b) (.atom b)
  | branch : Derives allow Γ c u → accepts u (.atom .bool) = true →
      Derives allow Γ a s → Derives allow Γ b t → Derives allow Γ (.branch c a b) (.join s t)
  | record : Derives allow Γ a t → Derives allow Γ (.record k a) (.field k t)
  | get : Derives allow Γ a s → Below s (.field k t) → Derives allow Γ (.get a k) t
  | widen : Derives allow Γ a s → Below s t → Derives allow Γ a t

def choices (p : List Input) : Raw → List Expr
  | .lam b => p.flatMap fun i => (choices p b).map (.lam i)
  | .app f a => (choices p f).flatMap fun g => (choices p a).map (.app g)
  | .var i => [.var i]
  | .lit b => [.lit b]
  | .record k a => (choices p a).map (.record k)
  | .get a k => (choices p a).map (fun x => .get x k)
  | .branch c a b => (choices p c).flatMap fun g =>
      (choices p a).flatMap fun x => (choices p b).map (.branch g x)

def search (p : List Input) (Γ : Env) (e : Raw) : List Ty :=
  (choices p e).filterMap (infer Γ)

theorem erase {Γ x t} (h : Typing Γ x t) {p : List Input} {e : Raw}
    (mem : x ∈ choices p e) {allow : Input → Prop} (okP : ∀ i ∈ p, allow i) : Derives allow Γ e t := by
  induction h generalizing e with
  | widen _ le ih => exact .widen (ih mem) le
  | var h =>
    cases e <;> simp [choices] at mem
    subst_vars
    exact .var h
  | lit =>
    cases e <;> simp [choices] at mem
    subst_vars
    exact .lit
  | lam _ ih =>
    cases e <;> simp [choices] at mem
    exact .lam (okP _ mem.1) (ih mem.2)
  | app _ _ ok fi ai =>
    cases e <;> simp [choices] at mem
    exact .app (fi mem.1) (ai mem.2) ok
  | branch _ ok _ _ ci ai bi =>
    cases e <;> simp [choices] at mem
    obtain ⟨_, hc, _, ha, _, hb, rfl, rfl, rfl⟩ := mem
    exact .branch (ci hc) ok (ai ha) (bi hb)
  | record _ ih =>
    cases e <;> simp [choices] at mem
    obtain ⟨ha, rfl⟩ := mem
    exact .record (ih ha)
  | get _ le ih =>
    cases e <;> simp [choices] at mem
    obtain ⟨_, ha, rfl, rfl⟩ := mem
    exact .get (ih ha) le

private theorem splitSubset {a b c : List Input} (h : a ++ b ⊆ c) : a ⊆ c ∧ b ⊆ c :=
  ⟨fun _ hx => h (List.mem_append_left _ hx), fun _ hx => h (List.mem_append_right _ hx)⟩

/-- A finite derivation needs only finitely many parameter types. -/
theorem elaborate {allow Γ e t} (h : Derives allow Γ e t) :
    ∃ q : List Input, (∀ i ∈ q, allow i) ∧
      ∀ p : List Input, q ⊆ p → ∃ x ∈ choices p e, Typing Γ x t := by
  induction h with
  | var h => exact ⟨[], by simp, fun _ _ => ⟨_, by simp [choices], .var h⟩⟩
  | lit => exact ⟨[], by simp, fun _ _ => ⟨_, by simp [choices], .lit⟩⟩
  | widen _ le ih =>
    obtain ⟨q, ok, gen⟩ := ih
    refine ⟨q, ok, fun p sub => ?_⟩
    obtain ⟨x, hx, ht⟩ := gen p sub
    exact ⟨x, hx, .widen ht le⟩
  | lam hi _ ih =>
    obtain ⟨q, ok, gen⟩ := ih
    refine ⟨_ :: q, List.forall_mem_cons.mpr ⟨hi, ok⟩, fun p sub => ?_⟩
    obtain ⟨h, sub⟩ := List.cons_subset.mp sub
    obtain ⟨x, hx, ht⟩ := gen p sub
    exact ⟨_, by simp [choices, h, hx], .lam ht⟩
  | app _ _ pass fi ai =>
    obtain ⟨q, oq, gq⟩ := fi
    obtain ⟨r, or', gr⟩ := ai
    refine ⟨q ++ r, fun i h => (List.mem_append.mp h).elim (oq i) (or' i), fun p sub => ?_⟩
    obtain ⟨hq, hr⟩ := splitSubset sub
    obtain ⟨x, hx, tx⟩ := gq p hq
    obtain ⟨y, hy, ty⟩ := gr p hr
    exact ⟨_, by simp [choices, hx, hy], .app tx ty pass⟩
  | branch _ pass _ _ ci ai bi =>
    obtain ⟨q, oq, gq⟩ := ci
    obtain ⟨r, or', gr⟩ := ai
    obtain ⟨s, os, gs⟩ := bi
    refine ⟨q ++ (r ++ s), fun i h => (List.mem_append.mp h).elim (oq i)
      (fun h' => (List.mem_append.mp h').elim (or' i) (os i)), fun p sub => ?_⟩
    obtain ⟨hq, hrs⟩ := splitSubset sub
    obtain ⟨hr, hs⟩ := splitSubset hrs
    obtain ⟨x, hx, tx⟩ := gq p hq
    obtain ⟨y, hy, ty⟩ := gr p hr
    obtain ⟨z, hz, tz⟩ := gs p hs
    exact ⟨_, by simp [choices]; exact ⟨x, hx, y, hy, z, hz, rfl, rfl, rfl⟩, .branch tx pass ty tz⟩
  | record _ ih =>
    obtain ⟨q, ok, gen⟩ := ih
    refine ⟨q, ok, fun p sub => ?_⟩
    obtain ⟨x, hx, ht⟩ := gen p sub
    exact ⟨_, by simp [choices, hx], .record ht⟩
  | get _ le ih =>
    obtain ⟨q, ok, gen⟩ := ih
    refine ⟨q, ok, fun p sub => ?_⟩
    obtain ⟨x, hx, ht⟩ := gen p sub
    exact ⟨_, by simp [choices, hx], .get ht le⟩

theorem search_sound {p Γ e s} (h : s ∈ search p Γ e)
    {allow : Input → Prop} (ok : ∀ i ∈ p, allow i) : Derives allow Γ e s := by
  obtain ⟨_, mem, ht⟩ := List.mem_filterMap.mp h
  exact erase (sound ht) mem ok

theorem search_exact (p Γ e t) :
    Derives (· ∈ p) Γ e t ↔ ∃ s ∈ search p Γ e, Below s t := by
  constructor
  · intro h
    obtain ⟨_, sub, gen⟩ := elaborate h
    obtain ⟨x, hx, tx⟩ := gen p (fun {_} hi => sub _ hi)
    obtain ⟨s, hs, le⟩ := complete tx
    exact ⟨s, List.mem_filterMap.mpr ⟨x, hx, hs⟩, le⟩
  · rintro ⟨_, h, le⟩
    exact .widen (search_sound h (fun _ hi => hi)) le

theorem search_rejection (p Γ e) :
    search p Γ e = [] ↔ ¬ ∃ t, Derives (· ∈ p) Γ e t := by
  constructor
  · rintro h ⟨t, ht⟩
    obtain ⟨_, mem, _⟩ := (search_exact p Γ e t).mp ht
    simp [h] at mem
  · intro h
    cases he : search p Γ e with
    | nil => rfl
    | cons s ss =>
      have mem : s ∈ search p Γ e := by simp [he]
      exact False.elim (h ⟨s, search_sound mem (fun _ hi => hi)⟩)

theorem unbounded_exact (Γ e t) :
    Derives (fun _ => True) Γ e t ↔ ∃ p, ∃ s ∈ search p Γ e, Below s t := by
  constructor
  · intro h
    obtain ⟨p, _, gen⟩ := elaborate h
    obtain ⟨x, hx, tx⟩ := gen p (fun _ hi => hi)
    obtain ⟨s, hs, le⟩ := complete tx
    exact ⟨p, s, List.mem_filterMap.mpr ⟨x, hx, hs⟩, le⟩
  · rintro ⟨_, _, h, le⟩
    exact .widen (search_sound h (fun _ _ => trivial)) le

/-- No single derivable monotype covers even the int and str uses of identity. -/
theorem identity_no_least :
    ¬ ∃ s, Derives (fun _ => True) [] (.lam (.var 0)) s ∧
      ∀ t, Derives (fun _ => True) [] (.lam (.var 0)) t → Below s t := by
  rintro ⟨s, hs, least⟩
  have specializes (b : Base) : accepts s (.call (.atom b) (.atom b)) = true :=
    least (.arr (.atom b) (.atom b)) (.lam trivial (.var rfl)) _ (by
      simp [accepts, Input.test])
  obtain ⟨p, _, gen⟩ := elaborate hs
  obtain ⟨x, hx, tx⟩ := gen p (fun _ hi => hi)
  simp [choices] at hx
  obtain ⟨i, _, rfl⟩ := hx
  obtain ⟨u, hu, le⟩ := complete tx
  simp [infer] at hu
  subst u
  have hi := le _ (specializes .int)
  have hs' := le _ (specializes .str)
  cases i <;> simp [accepts, Input.ty, Input.test] at hi hs'
  cases hi.1.trans hs'.2

end Fresh
