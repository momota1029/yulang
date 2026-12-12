import Fresh.EffectVisibility

/-! Derive origin for a caller fragment at any coordinate outside
    its own lexical sites. The invariant includes unevaluated function bodies,
    suspended arguments, and resumptions passed to operation arms. -/
namespace Fresh.Effect
variable {n : Nat}

def Own (row : Row n) : (s : Shape) → Val n s → Prop
  | .atom, _ => True
  | .pair a b, pair => Own row a pair.1 ∧ Own row b pair.2
  | .plain a b, f => ∀ x, Own row a x → (f x).Fits row (Own row b)
  | .handler a b, f => ∀ t, t.Fits row (Own row a) → (f t).Fits row (Own row b)

def Home (row : Row n) {Γ : List Shape} (σ : Env n Γ) :=
  ∀ a i, (σ a i).Fits row (Own row a)

variable {row : Row n} {Γ : List Shape} {σ : Env n Γ} {a b : Shape}

theorem Home.put (h : Home row σ) {t : Run n a} (ok : t.Fits row (Own row a)) :
    Home row (Env.put σ t) := by
  intro _ i
  cases i with
  | here => exact ok
  | next j => exact h _ j

theorem Home.value (h : Home row σ) {x : Val n a} (ok : Own row a x) :
    Home row (Env.put σ (.ret x)) := h.put ok

theorem Trace.Fits.same {α β : Type} {P : α → Prop} {Q : β → Prop}
    {t : Trace n α} {f : α → Trace n β} {r : Row n} (h : t.Fits r P)
    (ok : ∀ x, P x → (f x).Fits r Q) : (t.bind f).Fits r Q :=
  (h.bind ok).mono (fun _ m => m.elim id id) (fun _ => id)

theorem Trace.Fits.handleSame {t : Run n a} (h : t.Fits row (Own row a))
    (target : Mark n) (test : Nat → Bool) (arm)
    (ok : ∀ x k, Own row (.plain .atom a) k → (arm x k).Fits row (Own row a)) :
    (t.handle target test .ret arm).Fits row (Own row a) := by
  induction t with
  | ret => exact h
  | ask o x k ih =>
    rw [Trace.handle]
    split
    · exact ok x k (fun y _ => h.2 y)
    · exact ⟨h.1,fun i => ih i (h.2 i)⟩

def Based (p : Zone n) (site : Fin n) : Row n := fun o => o.weight site = p o.key site

def Outside (s : Layout i n) (site : Fin n) := ∀ j, s j ≠ site

variable {site : Fin n}

theorem Outside.l {s : Layout (i+j) n} (h : Outside s site) :
    Outside (left s : Layout i n) site := fun _ => h _

theorem Outside.r {s : Layout (i+j) n} (h : Outside s site) :
    Outside (right s : Layout j n) site := fun _ => h _

theorem Outside.inside {s : Layout (i+1) n} (h : Outside s site) :
    Outside (nested s) site := fun _ => h _

theorem Based.apart {p : Zone n} {mask : Permission} {key : Key}
    (no : mask.allows key = false) {o} (h : Based p site o) :
    o ≠ origin (enter p site mask) key := by
  rintro rfl
  simp [Based,origin,enter,no] at h
  omega

theorem Expr.local_origin {p z : Zone n} (e : Expr Γ a i) (s : Layout i n)
    (outside : Outside s site) (same : ∀ k, z k site = p k site)
    (env : Home (Based p site) σ) :
    (e.reference s z σ).Fits (Based p site) (Own (Based p site) a) := by
  induction e generalizing z with
  | var i => exact env _ i
  | lit => trivial
  | send key x ih =>
    exact (ih _ outside same env).same fun _ _ => ⟨same _,fun _ => trivial⟩
  | branch test x yes no hx hy hn =>
    simp only [reference]
    apply (hx _ outside.l same env).same
    intro v _
    split
    · exact hy _ outside.r.l same env
    · exact hn _ outside.r.r same env
  | pair x y hx hy =>
    simp only [reference]
    exact (hx _ outside.l same env).same fun _ a =>
      (hy _ outside.r same env).same fun _ b => ⟨a,b⟩
  | fst x ih => exact (ih _ outside same env).same fun _ h => h.1
  | snd x ih => exact (ih _ outside same env).same fun _ h => h.2
  | bind x y hx hy =>
    exact (hx _ outside.l same env).same fun _ h => hy _ outside.r same (env.value h)
  | fn body ih => exact fun _ h => ih _ outside same (env.value h)
  | consumer body ih => exact fun _ h => ih _ outside same (env.put h)
  | call f x hf hx =>
    exact (hf _ outside.l same env).same fun _ h => h _ (hx _ outside.r same env)
  | pipe x f hx hf =>
    exact (hf _ outside.r same env).same fun _ h => (hx _ outside.l same env).same h
  | pass use f hu hf =>
    exact (hu _ outside.l same env).same fun _ h =>
      (hf _ outside.r same env).same fun _ g => h _ (fun _ t => t.same g)
  | region mask body ih =>
    apply ih (nested s) outside.inside _ env
    intro k
    have ne := outside 0
    simp [enter,Ne.symm ne,same]
  | handle key test x arm hx ha =>
    exact (hx _ outside.l same env).handleSame _ _ _ fun _ _ h =>
      ha _ outside.r same ((env.value h).value (a := .atom) trivial)

theorem Expr.caller (e : Expr [] a i) (s : Layout i n) (p : Zone n) (outside : Outside s site) :
    (e.reference s p Env.empty).Fits (Based p site) (Own (Based p site) a) :=
  e.local_origin s outside (fun _ => rfl) (by intro _ i; cases i)

end Fresh.Effect
