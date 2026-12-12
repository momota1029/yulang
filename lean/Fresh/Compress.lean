import Fresh.Scheme

namespace Fresh.Small
deriving instance DecidableEq for Input

abbrev Sub (a b : Input) := Below a.ty b.ty

theorem sub_trans {a b c} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun d hd => h d (k d hd)

@[simp] theorem sub_any (x) : Sub x .any := by
  rw [Sub, ← input_exact]
  exact any_ok _

@[simp] theorem sub_field (k j a b) :
    Sub (.field k a) (.field j b) ↔ k = j ∧ Sub a b := by
  unfold Sub
  rw [← input_exact]
  simp [Input.ty, Input.test, accepts, input_exact]

@[simp] theorem sub_arr (a b c d) :
    Sub (.arr a b) (.arr c d) ↔ Sub c a ∧ Sub b d := arrow_order _ _ _ _

def out : Input → Input
  | .field _ a | .arr _ a => a
  | _ => .any

def arg : Input → Input
  | .arr a _ => a
  | _ => .any

def head : Input → Input
  | .field k _ => .field k .any
  | .arr .. => .arr .any .any
  | x => x

theorem align {x y} (h : Sub x y) (ne : y ≠ .any) :
    head x = head y ∧ Sub (out x) (out y) ∧ Sub (arg y) (arg x) := by
  rw [Sub, ← input_exact] at h
  cases x <;> cases y <;> simp_all [head, out, arg, Input.ty, Input.test, accepts, input_exact, Sub, Below.refl]
  all_goals first | exact ⟨h.2, h.1⟩ | assumption

/-- The two sets contain only observable constructor roots. -/
abbrev State := List Input × List Input

def Fit (s : State) (t : Input) :=
  (∀ x ∈ s.1, Sub x t) ∧ (∀ y ∈ s.2, Sub t y)


def Inc (s r : State) := s.1 ⊆ r.1 ∧ r.2 ⊆ s.2

variable (A : List Input)

def lower (x y : Input) := accepts y.ty x.test

theorem lower_iff (x y) : lower x y = true ↔ Sub y x := input_exact _ _

def live : Input → Bool | .any => false | _ => true
theorem live_iff (x) : live x = true ↔ x ≠ .any := by cases x <;> simp [live]

def root (t : Input) : State :=
  (A.filter (lower t), A.filter (fun x => live x && lower x t))

/-- Close the child bounds against the same finite list. Function inputs reverse the order. -/
def step (s : State) (neg : Bool) : State :=
  let l := if neg then s.2 else s.1
  let u := if neg then s.1 else s.2
  let f := if neg then arg else out
  (A.filter (fun x => l.any (fun a => lower (f a) x)),
   A.filter (fun x => live x && u.any (fun a => lower x (f a))))

theorem root_fit (x) : Fit (root A x) x := by
  simp [Fit, root, lower_iff]

theorem root_inc {x y} (h : Sub x y) : Inc (root A x) (root A y) := by
  simp [Inc, root, List.subset_def, lower_iff]
  exact ⟨fun ha hx => ⟨ha, sub_trans hx h⟩, fun ha hn hy => ⟨ha, hn, sub_trans h hy⟩⟩

theorem step_inc {s r} (h : Inc s r) :
    Inc (step A s false) (step A r false) ∧ Inc (step A r true) (step A s true) := by
  simp [Inc, step, List.subset_def]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ hm x hx le; exact ⟨hm, x, h.1 hx, le⟩
  · rintro _ hm hl x hx le; exact ⟨hm, hl, x, h.2 hx, le⟩
  · rintro _ hm x hx le; exact ⟨hm, x, h.2 hx, le⟩
  · rintro _ hm hl x hx le; exact ⟨hm, hl, x, h.1 hx, le⟩

def Valid (s : State) := ∀ y ∈ s.2, y ≠ Input.any

theorem root_valid (x) : Valid (root A x) := by simp [Valid, root, live_iff]; intros; assumption

theorem step_valid (s n) : Valid (step A s n) := by simp [Valid, step, live_iff]; intros; assumption

theorem step_fit {s t} (f : Fit s t) (v : Valid s) (ne : t ≠ .any) :
    Fit (step A s false) (out t) ∧ Fit (step A s true) (arg t) := by
  simp [Fit, step, lower_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ _ x hx le
    exact sub_trans le (align (f.1 x hx) ne).2.1
  · rintro _ _ _ x hx le
    exact sub_trans (align (f.2 x hx) (v x hx)).2.1 le
  · rintro _ _ x hx le
    exact sub_trans le (align (f.2 x hx) (v x hx)).2.2
  · rintro _ _ _ x hx le
    exact sub_trans (align (f.1 x hx) ne).2.2 le

theorem step_root {t} (mem : t ∈ A) (ne : t ≠ .any) (n : Bool) :
    step A (root A t) n = root A (if n then arg t else out t) := by
  have lo : t ∈ (root A t).1 := by simp [root, mem, lower_iff, Sub, Below.refl]
  have hi : t ∈ (root A t).2 := by simp [root, mem, live_iff, ne, lower_iff, Sub, Below.refl]
  cases n <;> apply Prod.ext <;> apply List.filter_congr <;> intro x hx <;>
    apply Bool.eq_iff_iff.mpr
  all_goals simp only [List.any_eq_true, Bool.and_eq_true, lower_iff]
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fun ⟨y, hy, h⟩ => sub_trans h (align ((root_fit A t).1 y hy) ne).2.1,
      fun h => ⟨t, lo, h⟩⟩
  · exact and_congr_right fun _ => ⟨fun ⟨y, hy, h⟩ =>
      sub_trans (align ((root_fit A t).2 y hy) (root_valid A t y hy)).2.1 h,
      fun h => ⟨t, hi, h⟩⟩
  · exact ⟨fun ⟨y, hy, h⟩ =>
      sub_trans h (align ((root_fit A t).2 y hy) (root_valid A t y hy)).2.2,
      fun h => ⟨t, hi, h⟩⟩
  · exact and_congr_right fun _ => ⟨fun ⟨y, hy, h⟩ =>
      sub_trans (align ((root_fit A t).1 y hy) ne).2.2 h, fun h => ⟨t, lo, h⟩⟩

def trim (s : State) (t : Input) : Input :=
  if s.2.isEmpty then .any else
    match t with
    | .field k x => .field k (trim (step A s false) x)
    | .arr a b => .arr (trim (step A s true) a) (trim (step A s false) b)
    | x => x

def shrink (t : Input) := trim A (root A t) t

theorem trim_mono {x y} (h : Sub x y) {s r} (i : Inc s r) :
    Sub (trim A s x) (trim A r y) := by
  by_cases er : r.2 = []
  · rw [trim.eq_def A r, er]; exact sub_any _
  have es : s.2 ≠ [] := fun he => er (List.eq_nil_of_subset_nil (he ▸ i.2))
  rw [trim.eq_def A s, trim.eq_def A r]
  simp only [List.isEmpty_iff, er, es, ite_false]
  by_cases ey : y = .any
  · subst y; exact sub_any _
  have eq := (align h ey).1
  cases x <;> cases y <;> simp [head] at eq ey
  all_goals try contradiction
  · exact h
  · rw [sub_field] at h ⊢
    exact ⟨h.1, trim_mono h.2 (step_inc A i).1⟩
  · rw [sub_arr] at h ⊢
    exact ⟨trim_mono h.1 (step_inc A i).2, trim_mono h.2 (step_inc A i).1⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.arr.sizeOf_spec, Input.field.sizeOf_spec] <;> omega

theorem shrink_mono {x y} (h : Sub x y) : Sub (shrink A x) (shrink A y) :=
  trim_mono A h (root_inc A h)

def layer (f : Input → Input) : Input → Input
  | .field l a => .field l (f a)
  | .arr a b => .arr (f a) (f b)
  | t => t

theorem shrink_layer {t} (mem : t ∈ A) : shrink A t = layer (shrink A) t := by
  by_cases ne : t = .any
  · subst t; unfold shrink; rw [trim.eq_def]; simp [layer]
  have hi : t ∈ (root A t).2 := by simp [root, mem, live_iff, ne, lower_iff, Sub, Below.refl]
  have nz : (root A t).2 ≠ [] := by intro h; rw [h] at hi; contradiction
  unfold shrink
  rw [trim.eq_def]
  simp only [List.isEmpty_iff, nz, ite_false, step_root A mem ne]
  cases t <;> simp [layer, out, arg]


def subsets : List Input → List (List Input)
  | [] => [[]]
  | x :: xs => let q := subsets xs; q ++ q.map (x :: ·)

theorem filter_mem (p : Input → Bool) : A.filter p ∈ subsets A := by
  induction A with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases h : p x <;> simp [subsets, List.filter, h, ih]

def states := (subsets A).flatMap fun l => (subsets A).map (l, ·)

theorem state_mem (p q : Input → Bool) : (A.filter p, A.filter q) ∈ states A := by
  exact List.mem_flatMap.mpr ⟨_, filter_mem A p, List.mem_map.mpr ⟨_, filter_mem A q, rfl⟩⟩

theorem state_size : (states A).length = 4 ^ A.length := by
  have card : (subsets A).length = 2 ^ A.length := by
    induction A with
    | nil => rfl
    | cons x xs ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]
  have aux (l : List (List Input)) :
      (l.flatMap fun x => (subsets A).map (x, ·)).length = l.length * (subsets A).length := by
    induction l with
    | nil => simp
    | cons => simp_all [Nat.add_mul, Nat.add_comm]
  rw [states, aux, card, ← Nat.mul_pow]

def Legal (L : List String) : Input → Prop
  | .field k _ => k ∈ L
  | _ => True

def pool (L : List String) : Nat → List Input
  | 0 => [.any]
  | n+1 =>
    let p := pool L n
    [.any, .atom .bool, .atom .int, .atom .str] ++
      (L.flatMap fun k => p.map (.field k)) ++ (p.flatMap fun a => p.map (.arr a))

theorem active_head {s t} (f : Fit s t) (v : Valid s) (ne : s.2 ≠ []) :
    t ≠ .any ∧ ∃ u ∈ s.2, head t = head u := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ ne
  have eq := (align (f.2 u hu) (v u hu)).1
  refine ⟨?_, u, hu, eq⟩
  intro h
  subst t
  have hn := v u hu
  cases u <;> simp_all [head]

theorem subset_mem : ∀ q ∈ subsets A, q ⊆ A := by
  induction A with
  | nil => simp [subsets]
  | cons a as ih =>
    intro q h
    simp [subsets] at h
    rcases h with h | ⟨p,h,rfl⟩
    · exact fun _ z => List.mem_cons_of_mem _ (ih _ h z)
    · exact List.cons_subset_cons _ (ih _ h)

theorem filter_shorter {s : State} {l : List State} (h : s ∈ l) :
    (l.filter (fun r => decide (r ≠ s))).length < l.length := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : x = s
    · subst x; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · rw [List.filter_cons, ite_eq_left (decide_eq_true hx), List.length_cons, List.length_cons]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm hx)))

/-- A repeated interval on a surviving path would admit a smaller witness.
    The extra witness t may differ from the tree x being trimmed. -/
theorem trim_mem (L : List String) (ok : ∀ a ∈ A, Legal L a)
    (t : Input) (x : Input) (s : State) (n : Nat) (remaining : List State)
    (f : Fit s t) (g : Fit s x) (v : Valid s)
    (hs : s ∈ states A) (len : remaining.length ≤ n)
    (cover : ∀ u, sizeOf u ≤ sizeOf t → ∀ r ∈ states A, Fit r u → r ∈ remaining) :
    trim A s x ∈ pool L n := by
  apply Decidable.byContradiction
  intro bad
  have minimal (u : Input) (lt : sizeOf u < sizeOf t) (h : Fit s u) : False :=
    bad (trim_mem L ok u x s n remaining h g v hs len
      (fun z hz => cover z (by omega)))
  have mem := cover t (by omega) s hs f
  cases n with
  | zero => have := List.length_pos_of_mem mem; omega
  | succ n =>
    by_cases empty : s.2 = []
    · apply bad
      rw [trim.eq_def, empty]
      simp [pool]
    obtain ⟨nt, u, hu, et⟩ := active_head f v empty
    obtain ⟨nx, w, hw, ex⟩ := active_head g v empty
    have eq : head x = head t := (align (g.2 u hu) (v u hu)).1.trans et.symm
    have leg : Legal L x := by
      obtain ⟨l, _, he⟩ := List.mem_flatMap.mp hs
      obtain ⟨r, hr, he⟩ := List.mem_map.mp he
      subst s
      have h := ok w (subset_mem A r hr hw)
      cases x <;> cases w <;> simp [head] at ex <;> simp [Legal] at h ⊢
      exact ex ▸ h
    have recChild (b : Bool) (lt : sizeOf (if b then arg t else out t) < sizeOf t) :
        trim A (step A s b) (if b then arg x else out x) ∈ pool L n := by
      apply trim_mem L ok (if b then arg t else out t) _ _ n (remaining.filter (fun r => decide (r ≠ s)))
      · cases b
        · exact (step_fit A f v nt).1
        · exact (step_fit A f v nt).2
      · cases b
        · exact (step_fit A g v nx).1
        · exact (step_fit A g v nx).2
      · exact step_valid A s b
      · unfold step; exact state_mem _ _ _
      · have := filter_shorter mem; omega
      · intro z hz r hr h
        have diff : r ≠ s := by rintro rfl; exact minimal z (by omega) h
        exact List.mem_filter.mpr ⟨cover z (by omega) r hr h, decide_eq_true diff⟩
    apply bad
    rw [trim.eq_def]
    simp only [List.isEmpty_iff, empty, ite_false]
    cases x <;> cases t <;> simp [head] at eq nx nt
    · rename_i b _
      cases b <;> simp [pool]
    · have h := recChild false (by simp [out]; omega)
      simp [Legal] at leg
      simp [out] at h
      simp [pool, leg, h]
    · have h := recChild false (by simp [out]; omega)
      have k := recChild true (by simp [arg]; omega)
      simp [arg, out] at h k
      simp [pool, h, k]
termination_by sizeOf t

theorem shrink_mem (L : List String) (ok : ∀ a ∈ A, Legal L a)
    {m : Nat} (bound : A.length ≤ m) (x : Input) :
    shrink A x ∈ pool L (4 ^ m) := by
  apply trim_mem A L ok x x (root A x) _ (states A) (root_fit A x) (root_fit A x)
    (root_valid A x) (state_mem A _ _)
  · rw [state_size]; exact Nat.pow_le_pow_right (by decide) bound
  · exact fun _ _ _ h _ => h

end Fresh.Small
