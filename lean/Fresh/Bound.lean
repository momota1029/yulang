import Fresh.Transport

namespace Fresh.Small

def names : Raw → List String
  | .var _ | .lit _ => []
  | .lam b => names b
  | .app f a => names f ++ names a
  | .record l a | .get a l => l :: names a
  | .branch c a b => names c ++ names a ++ names b

def cost : Raw → Nat
  | .var _ | .lit _ => 0
  | .lam b | .record _ b | .get b _ => cost b + 1
  | .app f a => cost f + cost a + 1
  | .branch c a b => cost c + cost a + cost b + 1

def EnvRel (A : List Input) (L : List String) (g k : Nat) (Γ Δ : Env) :=
  ∀ (i : Nat) t, Γ[i]? = some t → ∃ u, Δ[i]? = some u ∧ Rel A L g k t u

variable {A P Q : List Input} {L : List String} {g k : Nat}

/-- Transfer a successful derivation to a new pool. Each access spends one level
    of observation. The output type itself is allowed to change. -/
theorem transport (seen : ∀ x ∈ P, Seen A L k x) (range : ∀ x ∈ P, shrink A x ∈ Q)
    {e : Raw} {x : Expr} {Γ Δ : Env} {t : Ty} (env : EnvRel A L g k Γ Δ)
    (labs : names e ⊆ L) (enough : g + 2 * cost e + 1 ≤ k)
    (mem : x ∈ choices P e) (ok : infer Γ x = some t) :
    ∃ y ∈ choices Q e, ∃ u, infer Δ y = some u ∧ Rel A L (g + cost e) (k - cost e) t u := by
  induction e generalizing x Γ Δ t with
  | var i =>
    simp [choices] at mem; subst x
    obtain ⟨u, hu, h⟩ := env i t ok
    exact ⟨.var i, by simp [choices], u, hu, h⟩
  | lit b =>
    simp [choices] at mem; subst x
    simp [infer] at ok; subst t
    exact ⟨.lit b, by simp [choices], _, rfl, .atom⟩
  | lam b ih =>
    simp [choices] at mem
    obtain ⟨i, hi, z, hz, rfl⟩ := mem
    simp [infer, Option.bind_eq_some_iff] at ok
    obtain ⟨_, ht, rfl⟩ := ok
    simp only [cost] at enough ⊢
    have ext : EnvRel A L g k (i.ty :: Γ) ((shrink A i).ty :: Δ) := by
      intro n u h
      cases n with
      | zero => simp at h; subst u; exact ⟨_, rfl, .opaqueTy (seen _ hi)⟩
      | succ n => exact env n u h
    obtain ⟨y, hy, u, hu, r⟩ := ih ext labs (by omega) hz ht
    refine ⟨.lam (shrink A i) y, by simp [choices, range _ hi, hy], .arr (shrink A i) u, by simp [infer, hu], ?_⟩
    exact .arr ((seen _ hi).less (by omega)) (r.weaken (Nat.le_refl _) (by omega))
  | record l a ih =>
    simp [choices] at mem
    obtain ⟨_, hx, rfl⟩ := mem
    simp [infer, Option.bind_eq_some_iff] at ok
    obtain ⟨_, ht, rfl⟩ := ok
    simp only [cost] at enough ⊢
    obtain ⟨y, hy, u, hu, r⟩ := ih env (fun _ z => labs (by simp [names, z])) (by omega) hx ht
    refine ⟨.record l y, by simp [choices, hy], .field l u, by simp [infer, hu], ?_⟩
    exact .field (labs (by simp [names])) (r.weaken (Nat.le_refl _) (by omega))
  | get a l ih =>
    simp [choices] at mem
    obtain ⟨_, hx, rfl⟩ := mem
    simp [infer, Option.bind_eq_some_iff] at ok
    obtain ⟨_, ht, hp⟩ := ok
    simp only [cost] at enough ⊢
    obtain ⟨y, hy, u, hu, r⟩ := ih env (fun _ z => labs (by simp [names, z])) (by omega) hx ht
    obtain ⟨v, hv, rv⟩ := r.project_ok (j := k - (cost a + 1)) (l := l)
      (labs (by simp [names])) (by omega) hp
    exact ⟨.get y l, by simp [choices, hy], v, by simp [infer, hu, hv], rv.weaken (by omega) (by omega)⟩
  | app f a fi ai =>
    simp [choices] at mem
    obtain ⟨_, hf, _, ha, rfl⟩ := mem
    simp [infer, Option.bind_eq_some_iff] at ok
    obtain ⟨_, hs, _, ht, hp⟩ := ok
    simp only [cost] at enough ⊢
    obtain ⟨y, hy, u, hu, r⟩ := fi env (fun _ z => labs (by simp [names, z])) (by omega) hf hs
    obtain ⟨z, hz, v, hv, q⟩ := ai env (fun _ z => labs (by simp [names, z])) (by omega) ha ht
    have qa := q.weaken (Nat.le_refl _) (show k - (cost f + cost a + 1) ≤ _ by omega)
    obtain ⟨w, hw, rw⟩ := r.invoke_ok qa (by omega) (by omega) hp
    exact ⟨.app y z, by simp [choices, hy, hz], w, by simp [infer, hu, hv, hw],
      rw.weaken (by omega) (by omega)⟩
  | branch c a b ci ai bi =>
    simp [choices] at mem
    obtain ⟨_, hc, _, ha, _, hb, rfl⟩ := mem
    simp [infer, Option.bind_eq_some_iff, guard] at ok
    obtain ⟨_, hs, pass, _, ht, _, hp, rfl⟩ := ok
    simp only [cost] at enough ⊢
    obtain ⟨y, hy, u, hu, r⟩ := ci env (fun _ z => labs (by simp [names, z])) (by omega) hc hs
    obtain ⟨z, hz, v, hv, q⟩ := ai env (fun _ z => labs (by simp [names, z])) (by omega) ha ht
    obtain ⟨w, hw, d, hd, p⟩ := bi env (fun _ z => labs (by simp [names, z])) (by omega) hb hp
    refine ⟨.branch y z w, ?_, .join v d, ?_, .join (q.weaken (by omega) (by omega))
      (p.weaken (by omega) (by omega))⟩
    · simp only [choices, List.mem_flatMap, List.mem_map]
      exact ⟨y, hy, z, hz, w, hw, rfl⟩
    · simp [infer, hu, hv, hd, guard, r.bool_ok (by omega) pass]

def label : Input → List String
  | .field l _ => [l]
  | _ => []

def alphabet (Γ : Env) (e : Raw) :=
  names e ++ Γ.flatMap labels ++ (Γ.flatMap anchors).flatMap label

def envHeight (Γ : Env) := (Γ.map height).sum

def observations (Γ : Env) (e : Raw) := envHeight Γ + 2 * cost e + 1

def bound (Γ : Env) (e : Raw) :=
  4 ^ (1 + (Γ.flatMap anchors).length + e.slots * width (observations Γ e))

def candidates (Γ : Env) (e : Raw) := pool (alphabet Γ e) (bound Γ e)

def keep (L : List String) : Input → Bool
  | .field l _ => decide (l ∈ L)
  | _ => true

theorem keep_iff (a : Input) : keep L a = true ↔ Legal L a := by
  cases a <;> simp [keep, Legal]

theorem prefixes_length (n) (p : List Input) :
    (p.flatMap (prefixNodes n)).length = p.length * width n := by
  induction p with
  | nil => simp
  | cons a p ih => simp [prefix_length, ih, Nat.add_mul, Nat.add_comm]

theorem height_le (Γ : Env) (u : Ty) (m : u ∈ Γ) : height u ≤ envHeight Γ := by
  unfold envHeight
  induction Γ with
  | nil => contradiction
  | cons a Γ ih =>
    simp at m ⊢
    rcases m with rfl | h
    · omega
    · have := ih h; omega

/-- The pool depends only on the source and environment, never on the derivation. -/
theorem finite_witness {Γ e t} (h : Derives (fun _ => True) Γ e t) :
    ∃ u, u ∈ search (candidates Γ e) Γ e := by
  obtain ⟨p, len, x, mem, t, ok⟩ := small_choices h
  let L := alphabet Γ e
  let n := observations Γ e
  let B := Γ.flatMap anchors
  let A := Input.any :: (B ++ (p.flatMap (prefixNodes n)).filter (keep L))
  have seen : ∀ a ∈ p, Seen A L n a := by
    intro a ha b hb leg
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨a, ha, hb⟩, (keep_iff b).mpr leg⟩))
  have legal : ∀ a ∈ A, Legal L a := by
    intro a ha
    simp only [A, List.mem_cons, List.mem_append, List.mem_filter] at ha
    rcases ha with rfl | hb | hf
    · trivial
    · cases a with
      | field l v => exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨_, hb, by simp [label]⟩)
      | _ => trivial
    · exact (keep_iff _).mp hf.2
  have range : ∀ a ∈ p, shrink A a ∈ candidates Γ e := by
    intro a _
    apply shrink_mem A L legal
    have le := List.length_filter_le (keep L) (p.flatMap (prefixNodes n))
    rw [prefixes_length, len] at le
    simp only [A, List.length_cons, List.length_append, B]
    unfold n at le ⊢
    omega
  have env : EnvRel A L (envHeight Γ) n Γ Γ := by
    intro i u hu
    have m := List.mem_of_getElem? hu
    refine ⟨u, hu, ground ?_ ?_ (by simp [A]) ?_⟩
    · exact fun _ hv => List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨u, m, hv⟩))
    · exact fun _ hv => List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨u, m, hv⟩))
    · exact height_le Γ u m
  have labs : names e ⊆ L := fun _ z => List.mem_append_left _ (List.mem_append_left _ z)
  obtain ⟨y, hy, u, hu, _⟩ := transport seen range env labs (Nat.le_refl _) mem ok
  exact ⟨u, List.mem_filterMap.mpr ⟨y, hy, hu⟩⟩

end Fresh.Small
