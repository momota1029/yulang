import StageA

/-!
# 木の構成子と上下限

Stage A の木を五つの形で扱う。
レコードの子は定義域に属する証拠を受け取る。
-/
namespace StageB
open StageA
variable {m : Nat}

/-- 下端。 -/
def bot : Tree m := .mk .bot fun p h => by cases p <;> cases h
/-- 上端。 -/
def top : Tree m := .mk .top fun p h => by cases p <;> cases h
/-- 原子。 -/
def atom (n : Nat) : Tree m := .mk (.atom n) fun p h => by cases p <;> cases h
/-- 矢印。 -/
def arr (a b : Tree m) : Tree m := .mk .arr fun p h =>
  match p with
  | .input => a
  | .output => b
  | .field _ => nomatch h
/-- 有限ラベル集合上の部分写像。 -/
def recd (d : Fin m → Prop) (f : ∀ i, d i → Tree m) : Tree m :=
  .mk (.record d) fun p h =>
    match p with
    | .field i => f i h
    | .input | .output => nomatch h

/-- 木の五つの形についての帰納法。 -/
@[elab_as_elim] theorem byTree {M : Tree m → Prop}
    (bot : M StageB.bot) (top : M StageB.top) (atom : ∀ n, M (StageB.atom n))
    (arr : ∀ a b, M a → M b → M (StageB.arr a b))
    (recd : ∀ d f, (∀ i h, M (f i h)) → M (StageB.recd d f))
    (x : Tree m) : M x := by
  induction x with
  | mk k f ih =>
    cases k with
    | bot =>
      have eq : Tree.mk .bot f = StageB.bot := by
        unfold StageB.bot
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact bot
    | top =>
      have eq : Tree.mk .top f = StageB.top := by
        unfold StageB.top
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact top
    | atom n =>
      have eq : Tree.mk (.atom n) f = StageB.atom n := by
        unfold StageB.atom
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact atom n
    | arr =>
      have e : Tree.mk .arr f = StageB.arr (f .input trivial) (f .output trivial) := by
        unfold StageB.arr
        congr 1
        funext p h
        cases p <;> first | rfl | cases h
      rw [e]
      exact arr _ _ (ih _ _) (ih _ _)
    | record d =>
      have e : Tree.mk (.record d) f = StageB.recd d (fun i => f (.field i)) := by
        unfold StageB.recd
        congr 1
        funext p h
        cases p <;> first | rfl | cases h
      rw [e]
      exact recd _ _ fun i h => ih (.field i) h

variable {a b c e : Tree m}

/-- 下端はすべての木以下。 -/
@[simp] theorem bot_le (x : Tree m) : bot ≤ x := Tree.Le.bot
/-- 上端はすべての木以上。 -/
@[simp] theorem le_top (x : Tree m) : x ≤ top := Tree.Le.top

/-- 原子同士の比較は番号の一致。 -/
@[simp] theorem atom_le {i j : Nat} : (atom i : Tree m) ≤ atom j ↔ i = j := by
  constructor
  · intro h
    cases h with
    | step s _ _ => simpa [Head.tag] using s.tag
  · rintro rfl
    exact tree_refl _

/-- 矢印は入力で反変、出力で共変。 -/
@[simp] theorem arr_le : arr a b ≤ arr c e ↔ c ≤ a ∧ b ≤ e := by
  constructor
  · intro h
    cases h with
    | step _ n p => exact ⟨n trivial trivial, p .output (by simp) trivial trivial⟩
  · rintro ⟨n,p⟩
    refine Tree.Le.step ⟨rfl, fun _ h => h⟩ (fun _ _ => n) ?_
    rintro (_|_|i) h u v
    · exact (h rfl).elim
    · exact p
    · cases u

/-- 右の各欄に対して左の同名欄があり、その子が比較できる。 -/
@[simp] theorem recd_le {d r : Fin m → Prop} {f : ∀ i, d i → Tree m} {g : ∀ i, r i → Tree m} :
    recd d f ≤ recd r g ↔ ∀ i (j : r i), ∃ h : d i, f i h ≤ g i j := by
  constructor
  · intro h
    cases h with
    | step s _ p =>
      intro i j
      exact ⟨s.width (.field i) j, p (.field i) (by simp) _ j⟩
  · intro h
    refine Tree.Le.step ⟨rfl, ?_⟩ (fun i => nomatch i) ?_
    · rintro (_|_|i) j
      · cases j
      · cases j
      · exact (h i j).choose
    · rintro (_|_|i) _ u j
      · cases u
      · cases u
      · exact (h i j).choose_spec

/-- 五つの形による場合分け。 -/
@[elab_as_elim] theorem splitTree {M : Tree m → Prop}
    (bot : M StageB.bot) (top : M StageB.top) (atom : ∀ n, M (StageB.atom n))
    (arr : ∀ a b, M (StageB.arr a b)) (recd : ∀ d f, M (StageB.recd d f))
    (x : Tree m) : M x :=
  byTree bot top atom (fun a b _ _ => arr a b) (fun d f _ => recd d f) x

/-! 上下端の例外を除くと、異なる種類の根は比較できない。 -/

/-- top は bot 以下にならない。 -/
@[simp] theorem top_not_bot :
    ¬ (top : Tree m) ≤ bot := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- top は atom 以下にならない。 -/
@[simp] theorem top_not_atom {i : Nat} :
    ¬ (top : Tree m) ≤ (atom i) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- top は arr 以下にならない。 -/
@[simp] theorem top_not_arr :
    ¬ (top : Tree m) ≤ (arr a b) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- top は recd 以下にならない。 -/
@[simp] theorem top_not_recd {d : Fin m → Prop} {f : ∀ i, d i → Tree m} :
    ¬ (top : Tree m) ≤ (recd d f) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- atom は bot 以下にならない。 -/
@[simp] theorem atom_not_bot {i : Nat} :
    ¬ ((atom i) : Tree m) ≤ bot := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- atom は arr 以下にならない。 -/
@[simp] theorem atom_not_arr {i : Nat} :
    ¬ ((atom i) : Tree m) ≤ (arr a b) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- atom は recd 以下にならない。 -/
@[simp] theorem atom_not_recd {i : Nat} {d : Fin m → Prop} {f : ∀ i, d i → Tree m} :
    ¬ ((atom i) : Tree m) ≤ (recd d f) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- arr は bot 以下にならない。 -/
@[simp] theorem arr_not_bot :
    ¬ ((arr a b) : Tree m) ≤ bot := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- arr は atom 以下にならない。 -/
@[simp] theorem arr_not_atom {i : Nat} :
    ¬ ((arr a b) : Tree m) ≤ (atom i) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- arr は recd 以下にならない。 -/
@[simp] theorem arr_not_recd {d : Fin m → Prop} {f : ∀ i, d i → Tree m} :
    ¬ ((arr a b) : Tree m) ≤ (recd d f) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- recd は bot 以下にならない。 -/
@[simp] theorem recd_not_bot {d : Fin m → Prop} {f : ∀ i, d i → Tree m} :
    ¬ ((recd d f) : Tree m) ≤ bot := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- recd は atom 以下にならない。 -/
@[simp] theorem recd_not_atom {d : Fin m → Prop} {f : ∀ i, d i → Tree m} {i : Nat} :
    ¬ ((recd d f) : Tree m) ≤ (atom i) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-- recd は arr 以下にならない。 -/
@[simp] theorem recd_not_arr {d : Fin m → Prop} {f : ∀ i, d i → Tree m} :
    ¬ ((recd d f) : Tree m) ≤ (arr a b) := by
  intro h
  cases h with
  | step s _ _ => have e := s.tag; simp [Head.tag] at e

/-! ## 二つの普遍性を同時に示す

矢印の入力で上下が入れ替わる。レコードは共通欄でだけ子の帰納法を使う。
-/
private def Bounds (x y : Tree m) : Prop :=
  ∃ j k : Tree m, (∀ z, j ≤ z ↔ x ≤ z ∧ y ≤ z) ∧ (∀ z, z ≤ k ↔ z ≤ x ∧ z ≤ y)

private theorem recordBounds (d r : Fin m → Prop) (f : ∀ i, d i → Tree m)
    (g : ∀ i, r i → Tree m) (ih : ∀ i h y, Bounds (f i h) y) :
    Bounds (recd d f) (recd r g) := by
  classical
  -- 共通欄の上限と下限を選ぶ。
  let J := fun i (h : d i) (k : r i) => (ih i h (g i k)).choose
  let K := fun i (h : d i) (k : r i) => (ih i h (g i k)).choose_spec.choose
  let F := fun i (h : d i ∧ r i) => J i h.1 h.2
  let G := fun i (h : d i ∨ r i) =>
    if u : d i then if v : r i then K i u v else f i u else g i (h.resolve_left u)
  refine ⟨recd _ F, recd _ G, ?_, ?_⟩
  · intro z
    cases z using splitTree <;> simp
    rename_i s l
    constructor
    · intro h
      constructor
      · intro i k
        obtain ⟨u,w⟩ := h i k
        exact ⟨u.1, (((ih i u.1 (g i u.2)).choose_spec.choose_spec.1 _).mp w).1⟩
      · intro i k
        obtain ⟨u,w⟩ := h i k
        exact ⟨u.2, (((ih i u.1 (g i u.2)).choose_spec.choose_spec.1 _).mp w).2⟩
    · rintro ⟨a,b⟩ i k
      obtain ⟨u,v⟩ := a i k
      obtain ⟨w,x⟩ := b i k
      exact ⟨⟨u,w⟩, ((ih i u (g i w)).choose_spec.choose_spec.1 _).mpr ⟨v,x⟩⟩
  · intro z
    cases z using splitTree <;> simp
    rename_i s l
    constructor
    · intro h
      constructor
      · intro i u
        obtain ⟨t,v⟩ := h i (.inl u)
        refine ⟨t, ?_⟩
        simp only [G, dite_eq_left u] at v
        split at v
        · rename_i w
          exact (((ih i u (g i w)).choose_spec.choose_spec.2 _).mp v).1
        · exact v
      · intro i w
        obtain ⟨t,v⟩ := h i (.inr w)
        refine ⟨t, ?_⟩
        simp only [G, dite_eq_left w] at v
        split at v
        · rename_i u
          exact (((ih i u (g i w)).choose_spec.choose_spec.2 _).mp v).2
        · exact v
    · rintro ⟨a,b⟩ i k
      unfold G
      split
      · rename_i u
        split
        · rename_i w
          obtain ⟨t,v⟩ := a i u
          obtain ⟨_,x⟩ := b i w
          exact ⟨t, ((ih i u (g i w)).choose_spec.choose_spec.2 _).mpr ⟨v,x⟩⟩
        · exact a i u
      · exact b i _

private theorem boundsBot (x : Tree m) : Bounds x bot :=
  ⟨x, bot, by simp, by intro z; simp; exact fun h => tree_trans h (bot_le x)⟩

private theorem boundsTop (x : Tree m) : Bounds x top :=
  ⟨top, x, by intro z; simp; exact fun h => tree_trans (le_top x) h, by simp⟩

private theorem arrowBounds {x y c e : Tree m} (ia : ∀ t, Bounds x t)
    (ib : ∀ t, Bounds y t) : Bounds (arr x y) (arr c e) := by
  obtain ⟨j,k,jh,kh⟩ := ia c
  obtain ⟨u,v,uh,vh⟩ := ib e
  exact ⟨arr k u, arr j v,
    by intro z; cases z using splitTree <;> simp [kh, uh, and_assoc, and_left_comm, and_comm],
    by intro z; cases z using splitTree <;> simp [jh, vh, and_assoc, and_left_comm]⟩

private theorem atomBounds (i j : Nat) : Bounds (atom i : Tree m) (atom j) := by
  by_cases h : i = j
  · subst j
    exact ⟨atom i, atom i, by simp, by simp⟩
  · exact ⟨top, bot, by intro z; cases z using splitTree <;> simp; grind,
      by intro z; cases z using splitTree <;> simp; grind⟩

private theorem bounds (x y : Tree m) : Bounds x y := by
  induction x using byTree generalizing y with
  | bot => exact ⟨y, bot, by simp, by intro z; simp; exact fun h => tree_trans h (bot_le y)⟩
  | top => exact ⟨top, y, by intro z; simp; exact fun h => tree_trans (le_top y) h, by simp⟩
  | _ =>
    cases y using splitTree
    case bot =>
      apply boundsBot
    case top => apply boundsTop
    all_goals try apply atomBounds
    all_goals try apply recordBounds <;> assumption
    all_goals try apply arrowBounds <;> assumption
    all_goals exact ⟨top, bot, by intro z; cases z using splitTree <;> simp,
        by intro z; cases z using splitTree <;> simp⟩

/-- 最小上界。 -/
noncomputable def join (x y : Tree m) := (bounds x y).choose
/-- 最大下界。 -/
noncomputable def meet (x y : Tree m) := (bounds x y).choose_spec.choose
/-- 上限からの比較を二つの比較に分ける。 -/
@[simp] theorem join_le : join a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  (bounds a b).choose_spec.choose_spec.1 c
/-- 下限への比較を二つの比較に分ける。 -/
@[simp] theorem le_meet : a ≤ meet b c ↔ a ≤ b ∧ a ≤ c :=
  (bounds b c).choose_spec.choose_spec.2 a

end StageB

/-! ## 公理監査 -/
#print axioms StageA.tree_refl
#print axioms StageA.tree_trans
#print axioms StageB.byTree
#print axioms StageB.bot_le
#print axioms StageB.le_top
#print axioms StageB.atom_le
#print axioms StageB.arr_le
#print axioms StageB.recd_le
#print axioms StageB.splitTree
#print axioms StageB.top_not_bot
#print axioms StageB.top_not_atom
#print axioms StageB.top_not_arr
#print axioms StageB.top_not_recd
#print axioms StageB.atom_not_bot
#print axioms StageB.atom_not_arr
#print axioms StageB.atom_not_recd
#print axioms StageB.arr_not_bot
#print axioms StageB.arr_not_atom
#print axioms StageB.arr_not_recd
#print axioms StageB.recd_not_bot
#print axioms StageB.recd_not_atom
#print axioms StageB.recd_not_arr
#print axioms StageB.recordBounds
#print axioms StageB.boundsBot
#print axioms StageB.boundsTop
#print axioms StageB.arrowBounds
#print axioms StageB.atomBounds
#print axioms StageB.bounds
#print axioms StageB.join_le
#print axioms StageB.le_meet
#print axioms StageB.join
#print axioms StageB.meet
