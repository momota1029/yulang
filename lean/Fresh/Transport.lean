import Fresh.Compress

namespace Fresh.Small

variable (A : List Input) (L : List String)

/-- Observe a bounded prefix. Unknown field names cannot be demanded by the program. -/
def prefixNodes : Nat → Input → List Input
  | 0, _ => []
  | n+1, x => x :: (prefixNodes n (arg x) ++ prefixNodes n (out x))

def width : Nat → Nat
  | 0 => 0
  | n+1 => width n + width n + 1

theorem prefix_length (n x) : (prefixNodes n x).length = width n := by
  induction n generalizing x <;> simp_all [prefixNodes, width]

def Seen (n : Nat) (x : Input) := ∀ y ∈ prefixNodes n x, Legal L y → y ∈ A

variable {A L} {i j : Nat}

theorem Seen.less {k x} (v : Seen A L k x) (le : i ≤ k) : Seen A L i x := by
  induction i generalizing k x with
  | zero => simp [Seen, prefixNodes]
  | succ i ih =>
    cases k with
    | zero => exfalso; omega
    | succ k =>
      have aux : ∀ z, Seen A L (k+1) z ↔
          (Legal L z → z ∈ A) ∧ Seen A L k (arg z) ∧ Seen A L k (out z) := by
        intro z
        simp [Seen, prefixNodes, or_imp, forall_and]
      obtain ⟨r, a, b⟩ := (aux _).mp v
      intro y hy
      simp [prefixNodes] at hy
      rcases hy with rfl | ha | hb
      · exact r
      · exact ih a (by omega) y ha
      · exact ih b (by omega) y hb

theorem Seen.parts {k x} (v : Seen A L (k+1) x) :
    (Legal L x → x ∈ A) ∧ Seen A L k (arg x) ∧ Seen A L k (out x) :=
  ⟨v x (by simp [prefixNodes]), fun y hy => v y (by simp [prefixNodes, hy]),
    fun y hy => v y (by simp [prefixNodes, hy])⟩

/-- h bounds explicit constructors; k counts observations still available on parameters. -/
inductive Rel (A : List Input) (L : List String) : Nat → Nat → Ty → Ty → Prop where
  | opaqueTy : Seen A L k x → Rel A L h k x.ty (shrink A x).ty
  | never : Rel A L h k .never .never
  | top : Rel A L h k .top .top
  | atom : Rel A L h k (.atom b) (.atom b)
  | field : l ∈ L → Rel A L h k a b → Rel A L (h+1) k (.field l a) (.field l b)
  | arr : Seen A L k x → Rel A L h k a b →
      Rel A L (h+1) k (.arr x a) (.arr (shrink A x) b)
  | join : Rel A L h k a b → Rel A L h k c d →
      Rel A L h k (.join a c) (.join b d)

variable {h k : Nat} {s t u v : Ty}

theorem Rel.weaken (r : Rel A L h k s t) (hi : h ≤ i) (kj : j ≤ k) :
    Rel A L i j s t := by
  induction r generalizing i with
  | opaqueTy p => exact .opaqueTy (p.less kj)
  | never => exact .never
  | top => exact .top
  | atom => exact .atom
  | field m _ ih =>
    cases i with
    | zero => exfalso; omega
    | succ i => exact .field m (ih (by omega) kj)
  | arr p _ ih =>
    cases i with
    | zero => exfalso; omega
    | succ i => exact .arr (p.less kj) (ih (by omega) kj)
  | join _ _ ih jh => exact .join (ih hi kj) (jh hi kj)

theorem shrink_any (A) : shrink A .any = .any := by
  unfold shrink
  rw [trim.eq_def]
  simp

theorem Rel.test (r : Rel A L h k s t) {x} (p : Seen A L (h+1) x)
    (ok : accepts s x.test = true) : accepts t (shrink A x).test = true := by
  induction r generalizing x with
  | opaqueTy =>
    rw [input_exact] at ok ⊢
    exact shrink_mono A ok
  | never => simp [accepts]
  | join _ _ ih jh =>
    simp only [accepts, Bool.and_eq_true] at ok ⊢
    exact ⟨ih p ok.1, jh p ok.2⟩
  | top | atom =>
    cases x <;> simp [Input.test, accepts] at ok
    all_goals try rw [shrink_any]; exact any_ok _
    all_goals rw [shrink_layer A (p.parts.1 trivial)]; simp [layer, Input.test, accepts, ok]
  | field m _ ih =>
    cases x <;> simp [Input.test, accepts] at ok
    · rw [shrink_any]; exact any_ok _
    · obtain ⟨rfl, ok⟩ := ok
      rw [shrink_layer A (p.parts.1 m)]
      simp [layer, Input.test, accepts]; exact ih p.parts.2.2 ok
  | arr _ _ ih =>
    cases x <;> simp [Input.test, accepts] at ok
    · rw [shrink_any]; exact any_ok _
    · rw [shrink_layer A (p.parts.1 trivial)]
      simp only [layer, Input.test, accepts, Bool.and_eq_true]
      exact ⟨(input_exact _ _).mpr (shrink_mono A ((input_exact _ _).mp ok.1)),
        ih p.parts.2.2 ok.2⟩

theorem Rel.bool_ok (r : Rel A L h k s t) (pos : 0 < k)
    (ok : accepts s (.atom .bool) = true) : accepts t (.atom .bool) = true := by
  induction r with
  | opaqueTy p =>
    rename_i _ x _
    cases x <;> simp [Input.ty, accepts] at ok
    rw [shrink_layer A ((p.less (show 1 ≤ _ from pos)).parts.1 trivial)]
    simp [layer, Input.ty, accepts, ok]
  | join _ _ ih jh =>
    simp only [accepts, Bool.and_eq_true] at ok ⊢
    exact ⟨ih pos ok.1, jh pos ok.2⟩
  | _ => simp_all [accepts]

theorem Rel.project_ok (r : Rel A L h k s t) {l} (m : l ∈ L) (pos : j+1 ≤ k)
    (ok : project l s = some u) : ∃ v, project l t = some v ∧ Rel A L h j u v := by
  induction r generalizing u with
  | opaqueTy p =>
    rename_i _ x _
    cases x <;> simp [Input.ty, project] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rw [shrink_layer A ((p.less pos).parts.1 m)]
    exact ⟨_, by simp [layer, Input.ty, project], .opaqueTy (p.less pos).parts.2.2⟩
  | never =>
    simp [project] at ok; subst u; exact ⟨_, rfl, .never⟩
  | field _ r _ =>
    simp [project] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨_, by simp [project], r.weaken (by omega) (by omega)⟩
  | join _ _ ih jh =>
    simp [project, Option.bind_eq_some_iff] at ok
    obtain ⟨_, hx, _, hy, rfl⟩ := ok
    obtain ⟨_, ha, ra⟩ := ih pos hx
    obtain ⟨_, hb, rb⟩ := jh pos hy
    exact ⟨_, by simp [project, ha, hb], .join ra rb⟩
  | _ => simp [project] at ok

theorem Rel.invoke_ok (r : Rel A L h k s t) (a : Rel A L i j u v)
    (pos : j+1 ≤ k) (need : i+1 ≤ j)
    {w} (ok : invoke u s = some w) : ∃ z, invoke v t = some z ∧ Rel A L h j w z := by
  induction r generalizing w with
  | opaqueTy p =>
    rename_i _ x _
    cases x <;> simp [Input.ty, invoke] at ok
    obtain ⟨ha, rfl⟩ := ok
    have parts := (p.less pos).parts
    rw [shrink_layer A (parts.1 trivial)]
    have hv := a.test (parts.2.1.less need) ha
    simp [arg] at hv
    exact ⟨_, by simp [layer, Input.ty, invoke, hv], .opaqueTy parts.2.2⟩
  | never =>
    simp [invoke] at ok; subst w; exact ⟨_, rfl, .never⟩
  | arr p r _ =>
    simp [invoke] at ok
    obtain ⟨ha, rfl⟩ := ok
    have hv := a.test (p.less (Nat.le_trans need (by omega))) ha
    exact ⟨_, by simp [invoke, hv], r.weaken (by omega) (by omega)⟩
  | join _ _ ih jh =>
    simp [invoke, Option.bind_eq_some_iff] at ok
    obtain ⟨_, hx, _, hy, rfl⟩ := ok
    obtain ⟨_, ha, ra⟩ := ih pos hx
    obtain ⟨_, hb, rb⟩ := jh pos hy
    exact ⟨_, by simp [invoke, ha, hb], .join ra rb⟩
  | _ => simp [invoke] at ok

def pins : Input → List Input
  | .field l a => .field l a :: pins a
  | .arr a b => .arr a b :: (pins a ++ pins b)
  | x => [x]

theorem fixed {x} (p : pins x ⊆ A) : shrink A x = x := by
  induction x with
  | any => exact shrink_any _
  | atom => exact shrink_layer A (p (by simp [pins]))
  | field l a ih =>
    rw [shrink_layer A (p (by simp [pins])), layer, ih (by simp [pins, List.cons_subset] at p; exact p.2)]
  | arr a b ia ib =>
    rw [shrink_layer A (p (by simp [pins])), layer]
    rw [ia (fun _ h => p (by simp [pins, h])), ib (fun _ h => p (by simp [pins, h]))]

theorem pinned_seen {x} (p : pins x ⊆ A) (m : Input.any ∈ A) : Seen A L k x := by
  induction k generalizing x with
  | zero => simp [Seen, prefixNodes]
  | succ k ih =>
    intro y hy
    simp [prefixNodes] at hy
    rcases hy with rfl | h | h
    · exact fun _ => p (by cases y <;> simp [pins])
    · apply ih _ y h
      cases x <;> simp [pins, arg, List.subset_def] at p ⊢ <;> first | assumption | (intro z hz; apply p.2; simp [hz])
    · apply ih _ y h
      cases x <;> simp [pins, out, List.subset_def] at p ⊢ <;> first | assumption | (intro z hz; apply p.2; simp [hz])

def anchors : Ty → List Input
  | .arr a t => pins a ++ anchors t
  | .field _ t => anchors t
  | .join a b => anchors a ++ anchors b
  | _ => []

def labels : Ty → List String
  | .arr _ t => labels t
  | .field l t => l :: labels t
  | .join a b => labels a ++ labels b
  | _ => []

def height : Ty → Nat
  | .arr _ t | .field _ t => height t + 1
  | .join a b => height a + height b
  | _ => 0

theorem ground {x} (p : anchors x ⊆ A) (l : labels x ⊆ L) (m : Input.any ∈ A)
    (b : height x ≤ h) : Rel A L h k x x := by
  induction x generalizing h with
  | never => exact .never
  | top => exact .top
  | atom => exact .atom
  | field j a ih =>
    simp [height] at b
    cases h with
    | zero => exfalso; omega
    | succ h => exact .field (l (by simp [labels])) (ih p
        (fun _ z => l (by simp [labels, z])) (by omega))
  | arr a t ih =>
    simp [height] at b
    have pa : pins a ⊆ A := fun _ z => p (by simp [anchors, z])
    cases h with
    | zero => exfalso; omega
    | succ h =>
      have r := Rel.arr (pinned_seen (L := L) (k := k) pa m)
        (ih (h := h) (fun _ z => p (by simp [anchors, z])) l (by omega))
      rwa [fixed pa] at r
  | join a c ia ic =>
    simp [height] at b
    exact .join (ia (fun _ z => p (by simp [anchors, z])) (fun _ z => l (by simp [labels, z])) (by omega))
      (ic (fun _ z => p (by simp [anchors, z])) (fun _ z => l (by simp [labels, z])) (by omega))

end Fresh.Small
