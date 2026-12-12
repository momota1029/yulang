import Std

set_option warningAsError true


/- Transcribed from the supervisor finite-tree proof: StageA. -/
section
/-!
# 有限木制約の再構成

ラベルの全体を $Fin\ m$ とする。根ごとに子の位置を指定することで、
矢印の出力とレコードの欄を共変な位置として同じ証明で扱える。
入力の位置だけは比較の向きと上下界の役割が逆になる。
-/
namespace Yulang.Goal.FiniteTree.Saturation
variable {m n : Nat}

/-- 子の位置。入力だけが反変。 -/
inductive Port (m : Nat) where
  | input | output | field (label : Fin m)
  deriving DecidableEq

/-- 端点を含む根。レコードの定義域はラベルの述語で表す。 -/
inductive Head (m : Nat) where
  | bot | top | atom (id : Nat) | arr | record (dom : Fin m → Prop)

/-- 定義域を消した根。原子の番号は残す。 -/
def Head.tag : Head m → Head m
  | .record _ => .record (fun _ => False)
  | h => h

/-- その根が持つ子の位置。 -/
def Has : Head m → Port m → Prop
  | .arr, .input | .arr, .output => True
  | .record d, .field l => d l
  | _, _ => False

/-- 同じ種類の根を幅の向きに比較する。 -/
structure Align (h k : Head m) : Prop where
  tag : h.tag = k.tag
  width : ∀ p, Has k p → Has h p

private theorem head_ext {h k : Head m} (e : h.tag = k.tag)
    (w : ∀ p, Has h p ↔ Has k p) : h = k := by
  cases h <;> cases k <;> simp_all [Head.tag]
  funext l
  exact propext (w (.field l))

/-- 有限木。子関数は存在する位置だけに値を持つ。 -/
inductive Tree (m : Nat) where
  | mk (h : Head m) (f : ∀ p, Has h p → Tree m)

/-- 左が下端か右が上端なら無条件、それ以外は幅と位置ごとの深さを比較する。 -/
inductive Tree.Le : Tree m → Tree m → Prop where
  | bot : Le (.mk .bot f) t
  | top : Le t (.mk .top f)
  | step {h k : Head m} {f : ∀ p, Has h p → Tree m} {g : ∀ p, Has k p → Tree m}
      (a : Align h k)
      (neg : ∀ i j, Le (g .input j) (f .input i))
      (pos : ∀ p, p ≠ .input → ∀ i j, Le (f p i) (g p j)) :
      Le (.mk h f) (.mk k g)

instance : LE (Tree m) := ⟨Tree.Le⟩

/-- 木の比較は反射的。 -/
theorem tree_refl (x : Tree m) : x ≤ x := by
  induction x with
  | mk h f ih =>
    exact Tree.Le.step ⟨rfl, fun _ a => a⟩
      (fun i _ => ih _ i) (fun p _ i _ => ih p i)

/-- 中間の木で帰納すると、反変位置でも中間の子に帰納法を使える。 -/
theorem tree_trans {x y z : Tree m} (xy : x ≤ y) (yz : y ≤ z) : x ≤ z := by
  induction y generalizing x z with
  | mk k g ih =>
    cases xy with
    | bot => exact Tree.Le.bot
    | top =>
      cases yz with
      | top => exact Tree.Le.top
      | step b _ _ =>
        have e := b.tag
        rename_i r _ _ _
        cases r <;> simp [Head.tag] at e
        exact Tree.Le.top
    | step a an ap =>
      cases yz with
      | top => exact Tree.Le.top
      | bot =>
        have e := a.tag
        rename_i l _ _
        cases l <;> simp [Head.tag] at e
        exact Tree.Le.bot
      | step b bn bp =>
        refine Tree.Le.step ⟨a.tag.trans b.tag, fun p i => a.width p (b.width p i)⟩ ?_ ?_
        · exact fun i j => ih _ (b.width _ j) (bn _ j) (an i _)
        · exact fun p e i j => ih p (b.width p j) (ap p e i _) (bp p e _ j)

/-! ## 平坦グラフと上下界

自由節点の根と、存在しない位置の子番号は参照しない。
関係 $R$ はすでに飽和したものを受け取る。
-/

/-- 節点数 n、ラベル数 m のグラフと比較関係。 -/
structure Graph (n m : Nat) where
  fixed : Fin n → Prop
  head : Fin n → Head m
  atPort : Fin n → Port m → Fin n
  R : Fin n → Fin n → Prop

variable (g : Graph n m)

/-- 反射・推移と、存在する両端の子への分解。 -/
structure Saturated : Prop where
  refl : ∀ x, g.R x x
  trans : ∀ {x y z}, g.R x y → g.R y z → g.R x z
  neg : ∀ {x y}, g.fixed x → g.fixed y → g.R x y →
    Has (g.head x) .input → Has (g.head y) .input →
    g.R (g.atPort y .input) (g.atPort x .input)
  pos : ∀ {x y}, g.fixed x → g.fixed y → g.R x y →
    ∀ p, p ≠ .input → Has (g.head x) p → Has (g.head y) p →
    g.R (g.atPort x p) (g.atPort y p)

/-- 端点で自明な比較を除き、固定根の種類と幅が合う。 -/
def NoClash : Prop := ∀ {x y}, g.fixed x → g.fixed y → g.R x y →
  g.head x ≠ .bot → g.head y ≠ .top → Align (g.head x) (g.head y)

/-- 状態は二つの節点集合。 -/
structure State (n : Nat) where
  lo : Fin n → Prop
  hi : Fin n → Prop

/-- 下端を除いた固定下界と、上端を除いた固定上界。 -/
def root (x : Fin n) : State n :=
  ⟨fun a => g.fixed a ∧ g.head a ≠ .bot ∧ g.R a x,
   fun b => g.fixed b ∧ g.head b ≠ .top ∧ g.R x b⟩

/-- 下界集合は順方向、上界集合は逆方向に含まれる。 -/
def Incl (s t : State n) : Prop :=
  (∀ x, s.lo x → t.lo x) ∧ (∀ x, t.hi x → s.hi x)

/-- 有効な上下界で、全組が比較可能。 -/
structure Good (s : State n) : Prop where
  lower : ∀ {x}, s.lo x → g.fixed x ∧ g.head x ≠ .bot
  upper : ∀ {x}, s.hi x → g.fixed x ∧ g.head x ≠ .top
  cross : ∀ {x y}, s.lo x → s.hi y → g.R x y

variable {g} {s t : State n}
/-- 飽和関係の初期状態は有効。 -/
theorem root_good (sat : Saturated g) (x) : Good g (root g x) :=
  ⟨fun a => ⟨a.1, a.2.1⟩, fun b => ⟨b.1, b.2.1⟩,
    fun a b => sat.trans a.2.2 b.2.2⟩

private theorem Good.align (v : Good g s) (nc : NoClash g)
    {x y} (a : s.lo x) (b : s.hi y) : Align (g.head x) (g.head y) :=
  nc (v.lower a).1 (v.upper b).1 (v.cross a b) (v.lower a).2 (v.upper b).2

variable (g) (s : State n)

/-- 位置 p の子で下界を供給する親。 -/
def FromLo (p : Port m) := if p = .input then s.hi else s.lo
/-- 位置 p の子で上界を供給する親。 -/
def FromHi (p : Port m) := if p = .input then s.lo else s.hi

/-- 親集合を位置で絞り、像を取ってから下方・上方に閉じる。 -/
def next (p : Port m) : State n :=
  ⟨fun a => ∃ x, FromLo s p x ∧ Has (g.head x) p ∧ (root g (g.atPort x p)).lo a,
   fun b => ∃ y, FromHi s p y ∧ Has (g.head y) p ∧ (root g (g.atPort y p)).hi b⟩

variable {g s}
/-- 飽和関係では各位置への遷移で有効性を保つ。 -/
theorem next_good (sat : Saturated g) (v : Good g s) (p : Port m) :
    Good g (next g s p) := by
  constructor
  · rintro _ ⟨_, _, _, a⟩
    exact ⟨a.1, a.2.1⟩
  · rintro _ ⟨_, _, _, b⟩
    exact ⟨b.1, b.2.1⟩
  -- 子の間の辺に、閉包を取った分の辺を両側から合成する。
  · rintro _ _ ⟨x, l, i, a⟩ ⟨y, u, j, b⟩
    apply sat.trans a.2.2
    refine sat.trans ?_ b.2.2
    by_cases e : p = .input
    · subst p
      simp [FromLo, FromHi] at l u
      exact sat.neg (v.lower u).1 (v.upper l).1 (v.cross u l) j i
    · simp [FromLo, FromHi, e] at l u
      exact sat.pos (v.lower l).1 (v.upper u).1 (v.cross l u) p e i j

/-! ## 根の選択と子への遷移 -/

/-- 上界のどれかが要求する位置。 -/
def Need (g : Graph n m) (s : State n) (p : Port m) :=
  ∃ y, s.hi y ∧ Has (g.head y) p

/-- 両側があるときの根の仕様。 -/
structure Live (g : Graph n m) (s : State n) (h : Head m) : Prop where
  lo : ∃ x, s.lo x
  hi : ∃ y, s.hi y
  tag : ∀ {y}, s.hi y → h.tag = (g.head y).tag
  ports : ∀ p, Has h p ↔ Need g s p

/-- 下界の空判定が先。両側が空なら下端になる。 -/
inductive View (g : Graph n m) (s : State n) : Head m → Prop where
  | bot (e : ¬ ∃ x, s.lo x) : View g s .bot
  | top (l : ∃ x, s.lo x) (e : ¬ ∃ y, s.hi y) : View g s .top
  | live (a : Live g s h) : View g s h

private theorem view_exists (nc : NoClash g) (v : Good g s) : ∃ h, View g s h := by
  by_cases l : ∃ x, s.lo x
  · by_cases u : ∃ y, s.hi y
    · obtain ⟨x, a⟩ := l
      obtain ⟨y, b⟩ := u
      -- 下界 x が全上界の種類を決め、上界 y は矢印の両位置を保証する。
      have eq : ∀ {z}, s.hi z → (g.head x).tag = (g.head z).tag :=
        fun c => (v.align nc a c).tag
      let h := match g.head x with
        | .record _ => Head.record (fun i => Need g s (.field i))
        | k => k
      have tag : h.tag = (g.head x).tag := by
        unfold h
        cases g.head x <;> rfl
      refine ⟨h, .live ⟨⟨x, a⟩, ⟨y, b⟩, fun c => tag.trans (eq c), ?_⟩⟩
      intro p
      have xy := eq b
      have sub : Need g s p → Has (g.head x) p := by
        rintro ⟨z, c, i⟩
        exact (v.align nc a c).width p i
      -- レコードの欄だけは上界の和集合をそのまま用いる。
      constructor
      · intro i
        unfold h at i
        cases ex : g.head x <;> cases p <;> simp [ex, Has] at i
        all_goals first | exact i | (refine ⟨y, b, ?_⟩; cases ey : g.head y <;>
          simp_all [Head.tag, Has])
      · intro i
        have k := sub i
        unfold h
        cases ex : g.head x <;> cases p <;> simp [ex, Has] at k ⊢ <;> assumption
    · exact ⟨_, .top l u⟩
  · exact ⟨_, .bot l⟩

open Classical in
/-- 有効な状態では仕様を満たす根を選ぶ。無効な状態の値は使わない。 -/
noncomputable def shape (g : Graph n m) (s : State n) : Head m :=
  if h : ∃ k, View g s k then h.choose else .bot

/-- 無衝突なら有効な状態で選んだ根は仕様を満たす。 -/
theorem view (nc : NoClash g) (v : Good g s) : View g s (shape g s) := by
  have a := view_exists nc v
  unfold shape
  rw [dite_eq_left a]
  exact a.choose_spec

/-- 子を左に書く。選んだ根にある位置だけをたどる。 -/
def Child (g : Graph n m) (t s : State n) :=
  ∃ p, Has (shape g s) p ∧ t = next g s p

/-- 整礎な部分で葉から組み上げる木。 -/
noncomputable def B (g : Graph n m) (s : State n) (a : Acc (Child g) s) : Tree m :=
  Acc.recOn (motive := fun _ _ => Tree m) a fun r _ ih =>
    .mk (shape g r) (fun p i => ih _ ⟨p, i, rfl⟩)

private theorem unfold_B (a : Acc (Child g) s) :
    B g s a = .mk (shape g s) (fun p i => B g (next g s p) (a.inv ⟨p, i, rfl⟩)) := by
  cases a
  rfl

/-! ## 単調性

一方の状態の整礎性で帰納する。入力で左右が入れ替わるため、
その状態が比較の左にある場合と右にある場合を同時に示す。
-/

private theorem children_incl {p : Port m}
    (l : ∀ x, FromLo s p x → FromLo t p x)
    (u : ∀ x, FromHi t p x → FromHi s p x) :
    Incl (next g s p) (next g t p) := by
  constructor
  · rintro _ ⟨x, a, i, r⟩
    exact ⟨x, l x a, i, r⟩
  · rintro _ ⟨x, a, i, r⟩
    exact ⟨x, u x a, i, r⟩

private theorem layer {h k : Head m} {f : ∀ p, Has h p → Tree m}
    {d : ∀ p, Has k p → Tree m}
    (a : View g s h) (b : View g t k) (w : Incl s t)
    (neg : ∀ i j, Incl (next g t .input) (next g s .input) → d .input j ≤ f .input i)
    (pos : ∀ p, p ≠ .input → ∀ i j, Incl (next g s p) (next g t p) → f p i ≤ d p j) :
    Tree.mk h f ≤ Tree.mk k d := by
  have lo : (∃ x, s.lo x) → ∃ x, t.lo x := fun ⟨x, l⟩ => ⟨x, w.1 x l⟩
  have hi : (∃ y, t.hi y) → ∃ y, s.hi y := fun ⟨y, u⟩ => ⟨y, w.2 y u⟩
  cases a with
  | bot => exact Tree.Le.bot
  | top l e =>
    cases b with
    | bot z => exact False.elim (z (lo l))
    | top => exact Tree.Le.top
    | live r => exact False.elim (e (hi r.hi))
  | live l =>
    cases b with
    | bot z => exact False.elim (z (lo l.lo))
    | top => exact Tree.Le.top
    | live r =>
      -- 右の上界は左にも属する。共通の上界で種類を、個々の上界で幅を示す。
      obtain ⟨y, u⟩ := r.hi
      have tag := (l.tag (w.2 y u)).trans (r.tag u).symm
      refine Tree.Le.step ⟨tag, ?_⟩ (fun i j => neg i j ?_) (fun p e i j => pos p e i j ?_)
      · intro p i
        obtain ⟨z, v, j⟩ := (r.ports p).mp i
        exact (l.ports p).mpr ⟨z, w.2 z v, j⟩
      · apply children_incl <;> simp [FromLo, FromHi] <;> first | exact w.1 | exact w.2
      · apply children_incl <;> simp [FromLo, FromHi, e] <;> first | exact w.1 | exact w.2

/-- 上下界の包含に関する単調性。到達性は有効性と整礎性だけで足りる。 -/
theorem mono (sat : Saturated g) (nc : NoClash g)
    (a : Acc (Child g) s) (b : Acc (Child g) t)
    (v : Good g s) (u : Good g t) (w : Incl s t) : B g s a ≤ B g t b := by
  suffices both : ∀ r (c : Acc (Child g) r), Good g r →
      ∀ q (d : Acc (Child g) q), Good g q →
      (Incl r q → B g r c ≤ B g q d) ∧ (Incl q r → B g q d ≤ B g r c) from
    (both s a v t b u).1 w
  intro r c
  induction c with
  | intro r sub ih =>
    intro vr q d vq
    rw [unfold_B, unfold_B (s := q)]
    constructor
    · intro i
      apply layer (view nc vr) (view nc vq) i
      · exact fun j k => (ih _ ⟨_, j, rfl⟩ (next_good sat vr _) _
          (d.inv ⟨_, k, rfl⟩) (next_good sat vq _)).2
      · exact fun p _ j k => (ih _ ⟨p, j, rfl⟩ (next_good sat vr _) _
          (d.inv ⟨p, k, rfl⟩) (next_good sat vq _)).1
    · intro i
      apply layer (view nc vq) (view nc vr) i
      · exact fun j k => (ih _ ⟨_, k, rfl⟩ (next_good sat vr _) _
          (d.inv ⟨_, j, rfl⟩) (next_good sat vq _)).1
      · exact fun p _ j k => (ih _ ⟨p, k, rfl⟩ (next_good sat vr _) _
          (d.inv ⟨p, j, rfl⟩) (next_good sat vq _)).2

/-! ## 固定節点の再現 -/

private theorem fixed_shape (sat : Saturated g) (nc : NoClash g)
    {x} (fx : g.fixed x) : shape g (root g x) = g.head x := by
  suffices ∀ h, View g (root g x) h → h = g.head x from
    this _ (view nc (root_good sat x))
  intro h a
  cases a with
  | bot e =>
    exact Eq.symm (Classical.byContradiction fun ne => e ⟨x, fx, ne, sat.refl x⟩)
  | top _ e =>
    exact Eq.symm (Classical.byContradiction fun ne => e ⟨x, fx, ne, sat.refl x⟩)
  | live r =>
    -- 両側が非空なら x は端点でなく、自身が上下界に入る。
    obtain ⟨l, a⟩ := r.lo
    obtain ⟨u, b⟩ := r.hi
    have nb : g.head x ≠ .bot := by
      intro e
      have eq := (nc a.1 fx a.2.2 a.2.1 (by simp [e])).tag
      apply a.2.1
      rw [e] at eq
      cases el : g.head l <;> simp_all [Head.tag]
    have nt : g.head x ≠ .top := by
      intro e
      have eq := (nc fx b.1 b.2.2 (by simp [e]) b.2.1).tag
      apply b.2.1
      rw [e] at eq
      cases eu : g.head u <;> simp_all [Head.tag]
    have self : (root g x).hi x := ⟨fx, nt, sat.refl x⟩
    -- 自身が全欄を要求し、他の上界は余分な欄を持たない。
    apply head_ext (r.tag self)
    intro p
    rw [r.ports]
    constructor
    · rintro ⟨y, c, j⟩
      exact (nc fx c.1 c.2.2 nb c.2.1).width p j
    · exact fun i => ⟨x, self, i⟩

/-- 固定節点の既存の子では、遷移後の上下界は子番号の初期状態と一致する。 -/
theorem fixed_next (sat : Saturated g) {x} (fx : g.fixed x)
    {p} (i : Has (g.head x) p) : next g (root g x) p = root g (g.atPort x p) := by
  have l : (root g x).lo x :=
    ⟨fx, by intro e; rw [e] at i; cases p <;> contradiction, sat.refl x⟩
  have u : (root g x).hi x :=
    ⟨fx, by intro e; rw [e] at i; cases p <;> contradiction, sat.refl x⟩
  -- 各像の全要素を x の子と比較する。逆包含には x 自身を使う。
  unfold next root
  congr 1
  · funext z
    apply propext
    constructor
    · rintro ⟨y, a, j, c⟩
      refine ⟨c.1, c.2.1, sat.trans c.2.2 ?_⟩
      by_cases e : p = .input
      · subst p
        simp only [FromLo, ↓reduceIte] at a
        exact sat.neg fx a.1 a.2.2 i j
      · simp only [FromLo, e, ↓reduceIte] at a
        exact sat.pos a.1 fx a.2.2 p e j i
    · exact fun c => ⟨x, by unfold FromLo; split <;> assumption, i, c⟩
  · funext z
    apply propext
    constructor
    · rintro ⟨y, a, j, c⟩
      refine ⟨c.1, c.2.1, sat.trans ?_ c.2.2⟩
      by_cases e : p = .input
      · subst p
        simp only [FromHi, ↓reduceIte] at a
        exact sat.neg a.1 fx a.2.2 j i
      · simp only [FromHi, e, ↓reduceIte] at a
        exact sat.pos fx a.1 a.2.2 p e i j
    · exact fun c => ⟨x, by unfold FromHi; split <;> assumption, i, c⟩

/-- 固定節点で、子番号の値を組み上げた木と等しい。 -/
def RespectsConstructors (g : Graph n m) (v : Fin n → Tree m) : Prop :=
  ∀ x, g.fixed x → v x = .mk (g.head x) (fun p _ => v (g.atPort x p))

private theorem mk_eq {h k : Head m} {f : ∀ p, Has h p → Tree m}
    {d : ∀ p, Has k p → Tree m} (e : h = k)
    (w : ∀ p i j, f p i = d p j) : Tree.mk h f = Tree.mk k d := by
  subst k
  exact congrArg (Tree.mk h) (funext fun p => funext fun i => w p i i)

private theorem B_eq {a : Acc (Child g) s} {b : Acc (Child g) t} (e : s = t) :
    B g s a = B g t b := by subst t; rfl

/-- 全初期状態が整礎なら、再構成した割当てが固定節点の等式を満たす。 -/
theorem reproduce (sat : Saturated g) (nc : NoClash g)
    (a : ∀ x, Acc (Child g) (root g x)) :
    RespectsConstructors g (fun x => B g (root g x) (a x)) := by
  intro x fx
  dsimp
  rw [unfold_B]
  -- 依存する子関数を、根の等式に沿って比較する。
  apply mk_eq (fixed_shape sat nc fx)
  exact fun _ _ j => B_eq (fixed_next sat fx j)

/-! ## 経路上の再訪から整礎性へ

履歴には親から初期状態までを逆順に入れる。兄弟間では共有しない。
有限集合の列挙は証明内だけで用いる。
-/

/-- ある節点から現在の状態までの経路と、現在の状態を除く履歴。 -/
inductive Path (g : Graph n m) : State n → List (State n) → Prop where
  | start (x) : Path g (root g x) []
  | step {s t : State n} {xs} : Path g s xs → Child g t s → Path g t (s :: xs)

/-- どの初期状態から始めても経路上で再訪しない。 -/
def AcyclicFromRoots (g : Graph n m) : Prop :=
  ∀ {s xs}, Path g s xs → s ∉ xs

private theorem allSets (n : Nat) : ∃ l : List (Fin n → Prop), ∀ p, p ∈ l := by
  induction n with
  | zero =>
    refine ⟨[fun _ => False], fun p => List.mem_singleton.mpr ?_⟩
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨l, cover⟩ := ih
    let add (b : Prop) (q : Fin n → Prop) : Fin (n+1) → Prop :=
      Fin.cases (motive := fun _ => Prop) b q
    refine ⟨[True, False].flatMap (fun b => l.map (add b)), fun p => ?_⟩
    have mem : p 0 ∈ [True, False] := by
      by_cases e : p 0 <;> simp [e]
    refine List.mem_flatMap.mpr ⟨p 0, mem, List.mem_map.mpr
      ⟨fun i => p i.succ, cover _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [add]

/-- 状態の有限性により、再訪禁止だけで各根での再帰が正当化できる。 -/
theorem accessible (ac : AcyclicFromRoots g) (x) : Acc (Child g) (root g x) := by
  obtain ⟨l, cover⟩ := allSets n
  let states := l.flatMap (fun a => l.map (State.mk a))
  have all : ∀ r : State n, r ∈ states := fun r =>
    List.mem_flatMap.mpr ⟨r.lo, cover _, List.mem_map.mpr ⟨r.hi, cover _, rfl⟩⟩
  -- 履歴を一つ延ばすたびに、残りの状態数の上界が一つ減る。
  suffices ∀ k {r xs}, Path g r xs → states.length < xs.length + k →
      Acc (Child g) r from this (states.length + 1) (.start x) (by simp)
  intro k
  induction k with
  | zero =>
    intro r xs path lt
    have nd : xs.Nodup := by
      clear lt
      induction path with
      | start => exact .nil
      | step prev _ ih => exact List.nodup_cons.mpr ⟨ac prev, ih⟩
    have := nd.length_le_of_subset (l₂ := states) (fun {a} _ => all a)
    omega
  | succ k ih =>
    intro r xs path lt
    exact Acc.intro _ fun _ e => ih (.step path e) (by simp; omega)

/-- 任意の飽和・無衝突グラフで再訪がなければ、全固定根と全辺を満たす割当てがある。 -/
theorem realize (sat : Saturated g) (nc : NoClash g) (ac : AcyclicFromRoots g) :
    ∃ v : Fin n → Tree m, RespectsConstructors g v ∧ ∀ x y, g.R x y → v x ≤ v y := by
  refine ⟨fun x => B g (root g x) (accessible ac x), reproduce sat nc (accessible ac), ?_⟩
  intro x y e
  apply mono sat nc _ _ (root_good sat x) (root_good sat y)
  exact ⟨fun _ a => ⟨a.1, a.2.1, sat.trans a.2.2 e⟩,
         fun _ b => ⟨b.1, b.2.1, sat.trans e b.2.2⟩⟩

/-! ## モデルからの降下

現在の木は上下界の間にあればよい。同じ状態で再び同じ木を選ぶとは仮定しない。
-/

/-- 状態の下界像と上界像の間にある木。 -/
def Between (v : Fin n → Tree m) (s : State n) (z : Tree m) : Prop :=
  (∀ x, s.lo x → v x ≤ z) ∧ (∀ y, s.hi y → z ≤ v y)

/-- 根から一段下の部分木。 -/
inductive ProperChild : Tree m → Tree m → Prop where
  | atPos {h : Head m} {f : ∀ p, Has h p → Tree m} (p) (i) :
      ProperChild (f p i) (.mk h f)

private theorem no_bot {h k : Head m} {f : ∀ p, Has h p → Tree m}
    {d : ∀ p, Has k p → Tree m} (le : Tree.mk h f ≤ Tree.mk k d)
    (a : h ≠ .bot) : k ≠ .bot := by
  intro e
  subst k
  cases le with
  | bot => exact a rfl
  | step b _ _ =>
    have eq := b.tag
    apply a
    cases h <;> simp_all [Head.tag]

private theorem has_left {h k : Head m} {f : ∀ p, Has h p → Tree m}
    {d : ∀ p, Has k p → Tree m} (le : Tree.mk h f ≤ Tree.mk k d)
    (a : h ≠ .bot) {p} (j : Has k p) : Has h p := by
  cases le with
  | bot => exact False.elim (a rfl)
  | top => cases p <;> contradiction
  | step b _ _ => exact b.width p j

/-- 比較できる木の共通の子は、入力だけ向きを逆にして比較できる。 -/
theorem project {h k : Head m} {f : ∀ p, Has h p → Tree m}
    {d : ∀ p, Has k p → Tree m} (le : Tree.mk h f ≤ Tree.mk k d)
    {p} (i : Has h p) (j : Has k p) :
    if p = .input then d p j ≤ f p i else f p i ≤ d p j := by
  cases le with
  | bot => cases p <;> contradiction
  | top => cases p <;> contradiction
  | step _ neg pos =>
    split
    · subst p
      exact neg i j
    · exact pos p (by assumption) i j

variable {v : Fin n → Tree m}

private theorem forced (nc : NoClash g) (good : Good g s)
    (fix : RespectsConstructors g v) {h : Head m} {f : ∀ p, Has h p → Tree m}
    (bt : Between v s (.mk h f)) {p} (i : Has (shape g s) p) : Has h p := by
  suffices ∀ k, View g s k → Has k p → Has h p from this _ (view nc good) i
  intro k vw j
  cases vw with
  | bot => cases p <;> contradiction
  | top => cases p <;> contradiction
  | live r =>
    -- 下界が下端を排除し、要求を出した上界が位置を強制する。
    obtain ⟨x, a⟩ := r.lo
    obtain ⟨y, b, u⟩ := (r.ports p).mp j
    have l := bt.1 x a
    have w := bt.2 y b
    rw [fix x (good.lower a).1] at l
    rw [fix y (good.upper b).1] at w
    exact has_left w (no_bot l (good.lower a).2) u

/-- モデルの上下界の間にある木から、強制される子状態ごとに一段降りられる。 -/
theorem descend (nc : NoClash g) (good : Good g s)
    (fix : RespectsConstructors g v) (ord : ∀ x y, g.R x y → v x ≤ v y)
    {z : Tree m} (bt : Between v s z) (c : Child g t s) :
    ∃ w, ProperChild w z ∧ Between v t w := by
  obtain ⟨p, i, rfl⟩ := c
  cases z with
  | mk h f =>
    have j := forced nc good fix bt i
    refine ⟨f p j, .atPos p j, ?_, ?_⟩
    -- 下界では閉包の辺を先に使う。入力なら親の上界から子の下界を得る。
    · rintro a ⟨x, l, k, e⟩
      apply tree_trans (ord a _ e.2.2)
      by_cases eq : p = .input
      · simp only [FromLo, eq, ↓reduceIte] at l
        have r := bt.2 x l
        rw [fix x (good.upper l).1] at r
        have q := project r j k
        rw [ite_eq_left eq] at q
        exact q
      · simp only [FromLo, eq, ↓reduceIte] at l
        have r := bt.1 x l
        rw [fix x (good.lower l).1] at r
        have q := project r k j
        rw [ite_eq_right eq] at q
        exact q
    -- 上界では最後に閉包の辺を合成する。
    · rintro b ⟨x, u, k, e⟩
      refine tree_trans ?_ (ord _ b e.2.2)
      by_cases eq : p = .input
      · simp only [FromHi, eq, ↓reduceIte] at u
        have r := bt.1 x u
        rw [fix x (good.lower u).1] at r
        have q := project r k j
        rw [ite_eq_left eq] at q
        exact q
      · simp only [FromHi, eq, ↓reduceIte] at u
        have r := bt.2 x u
        rw [fix x (good.upper u).1] at r
        have q := project r j k
        rw [ite_eq_right eq] at q
        exact q

private theorem model_acc (sat : Saturated g) (nc : NoClash g)
    (fix : RespectsConstructors g v) (ord : ∀ x y, g.R x y → v x ≤ v y)
    {z : Tree m} (good : Good g s) (bt : Between v s z) : Acc (Child g) s := by
  induction z generalizing s with
  | mk h f ih =>
    refine Acc.intro _ fun t c => ?_
    obtain ⟨w, sub, b⟩ := descend nc good fix ord bt c
    obtain ⟨p, _, rfl⟩ := c
    cases sub with
    | atPos q i => exact ih q i (next_good sat good p) b

private theorem no_loop {α : Type} {r : α → α → Prop} {x}
    (a : Acc r x) : ¬r x x := by
  induction a with
  | intro _ _ ih => exact fun loop => ih _ loop loop

/-- 有限木のモデルがあれば、どの初期状態からも同じ経路内で再訪しない。 -/
theorem model_acyclic (sat : Saturated g) (nc : NoClash g)
    (fix : RespectsConstructors g v) (ord : ∀ x y, g.R x y → v x ≤ v y) :
    AcyclicFromRoots g := by
  intro r xs path
  -- 履歴の各要素から現在の状態までは正の長さの道がある。
  have aux : Acc (Child g) r ∧ ∀ y ∈ xs, Relation.TransGen (Child g) r y := by
    induction path with
    | start x =>
      have bt : Between v (root g x) (v x) :=
        ⟨fun _ a => ord _ _ a.2.2, fun _ b => ord _ _ b.2.2⟩
      exact ⟨model_acc sat nc fix ord (root_good sat x) bt, by simp⟩
    | step _ c ih =>
      refine ⟨ih.1.inv c, ?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact .single c
      · exact Relation.TransGen.trans (.single c) (ih.2 y old)
  exact fun mem => no_loop aux.1.transGen (aux.2 r mem)

/-! ## 公理監査 -/


end Yulang.Goal.FiniteTree.Saturation
end


/- Transcribed from the supervisor finite-tree proof: Saturation. -/
section
/-!
# 有限グラフの最小閉包

入力の辺だけを真にした表から始める。一巡分の帰結をすべて加え、
新しい辺がなくなったところで固定根の衝突を調べる。
衝突を調べる前の閉包にも最小性が成り立つ。
-/
namespace Yulang.Goal.FiniteTree.Saturation
variable {n m : Nat}

/-- 有限の欄集合をビットで持つ入力用の根。 -/
inductive Label (m : Nat) where
  | bot | top | atom (id : Nat) | arr | record (dom : Fin m → Bool)

/-- 入力の根を木の根に読み替える。 -/
def Label.read : Label m → Head m
  | .bot => .bot
  | .top => .top
  | .atom i => .atom i
  | .arr => .arr
  | .record d => .record fun i => d i = true

/-- 自由節点の根と、存在しない位置の子番号は任意。 -/
structure Input (n m : Nat) where
  fixed : Fin n → Bool
  head : Fin n → Label m
  atPort : Fin n → Port m → Fin n
  edges : List (Fin n × Fin n)

/-- 各対に対して辺の有無を返す表。 -/
abbrev Matrix (n : Nat) := Fin n → Fin n → Bool

/-- 入力の節点に任意の命題値の関係を載せる。 -/
def Input.graph (g : Input n m) (r : Fin n → Fin n → Prop) : Graph n m :=
  ⟨fun i => g.fixed i = true, fun i => (g.head i).read, g.atPort, r⟩

/-- 真の成分を辺とするグラフ。 -/
def Input.onTable (g : Input n m) (r : Matrix n) : Graph n m :=
  g.graph (fun i j => r i j = true)

/-- 元の辺を持つグラフ。 -/
def Input.original (g : Input n m) : Graph n m := g.graph fun i j => (i,j) ∈ g.edges

/-- すべての子位置を列挙する。 -/
def ports (m : Nat) : List (Port m) := .input :: .output :: (List.finRange m).map Port.field

/-- 列挙はすべての位置を含む。 -/
@[simp] theorem mem_ports (p : Port m) : p ∈ ports m := by cases p <;> simp [ports]

/-- 固定根に位置があるか調べる。 -/
def Label.hasPort : Label m → Port m → Bool
  | .arr, .input | .arr, .output => true
  | .record d, .field i => d i
  | _, _ => false

/-- 子位置の検査は木の定義域と一致する。 -/
@[simp] theorem Label.hasPort_iff (h : Label m) (p : Port m) :
    h.hasPort p = true ↔ Has h.read p := by cases h <;> cases p <;> simp [hasPort, read, Has]

/-- 下端以外の根を残す。 -/
def Label.lower : Label m → Bool | .bot => false | _ => true
/-- 上端以外の根を残す。 -/
def Label.upper : Label m → Bool | .top => false | _ => true

/-- 下界から除くのは下端だけ。 -/
@[simp] theorem Label.lower_iff (h : Label m) : h.lower = true ↔ h.read ≠ .bot := by
  cases h <;> simp [lower, read]

/-- 上界から除くのは上端だけ。 -/
@[simp] theorem Label.upper_iff (h : Label m) : h.upper = true ↔ h.read ≠ .top := by
  cases h <;> simp [upper, read]

private def sameTag : Label m → Label m → Bool
  | .bot, .bot | .top, .top | .arr, .arr | .record _, .record _ => true
  | .atom i, .atom j => decide (i = j)
  | _, _ => false

private theorem sameTag_iff (h k : Label m) : sameTag h k = true ↔ h.read.tag = k.read.tag := by
  cases h <;> cases k <;> simp [sameTag, Label.read, Head.tag]

/-- 各成分を計算済みの表。関数のまま過去の巡回を再計算するのを避ける。 -/
structure Table (n : Nat) (α : Type) where
  cells : List α
  size : cells.length = n

/-- 添字順に値を格納する。 -/
def tab {α : Type} (f : Fin n → α) : Table n α := ⟨List.ofFn f, by simp⟩

/-- 計算済みの値を参照する。 -/
def Table.get {α : Type} (t : Table n α) (i : Fin n) : α :=
  t.cells[i.val]'(by rw [t.size]; exact i.isLt)

/-- 表への格納で値は変わらない。 -/
theorem tab_get {α : Type} (f : Fin n → α) (i) : (tab f).get i = f i := by
  simp [tab, Table.get]

attribute [simp] tab_get

private def lookup (t : Table n (Table n Bool)) : Matrix n := fun i j => (t.get i).get j

private def splitAtPort (g : Input n m) (x y i j : Fin n) (p : Port m) : Bool :=
  (g.head x).hasPort p && (g.head y).hasPort p &&
    if p = .input then decide (g.atPort y p = i) && decide (g.atPort x p = j)
    else decide (g.atPort x p = i) && decide (g.atPort y p = j)

private def roundTable (g : Input n m) (r : Matrix n) : Table n (Table n Bool) :=
  tab fun i => tab fun j =>
    r i j || decide (i = j) || decide (∃ k, r i k = true ∧ r k j = true) ||
    decide (∃ x y, g.fixed x = true ∧ g.fixed y = true ∧ r x y = true ∧
      (ports m).any (splitAtPort g x y i j) = true)

private def grow (g : Input n m) (r : Matrix n) : Matrix n := lookup (roundTable g r)

private theorem grow_iff (g : Input n m) (r : Matrix n) (i j) :
    grow g r i j = true ↔ r i j = true ∨ i = j ∨ (∃ k, r i k = true ∧ r k j = true) ∨
      ∃ x y, g.fixed x = true ∧ g.fixed y = true ∧ r x y = true ∧
        ∃ p, (Has (g.head x).read p ∧ Has (g.head y).read p) ∧
          (if p = .input then g.atPort y p = i ∧ g.atPort x p = j
           else g.atPort x p = i ∧ g.atPort y p = j) := by
  simp [grow, lookup, roundTable, List.any_eq_true, splitAtPort, or_assoc, apply_ite (· = true)]

private def pairs (n : Nat) :=
  (List.finRange n).flatMap fun x => (List.finRange n).map (Prod.mk x)

private def missing (r : Matrix n) :=
  (pairs n).filter fun a => !r a.1 a.2

private theorem progress (g : Input n m) (r : Matrix n)
    (new : ∃ i j, grow g r i j = true ∧ r i j = false) :
    (missing (grow g r)).length < (missing r).length := by
  -- 新しい欠辺集合は、古い欠辺集合をさらに絞ったもの。
  have eq : missing (grow g r) =
      (missing r).filter (fun a => !grow g r a.1 a.2) := by
    unfold missing
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases e : r a.1 a.2
    · simp
    · simp [(grow_iff g r _ _).mpr (.inl e)]
  rw [eq, List.length_filter_lt_length_iff_exists]
  obtain ⟨i,j,h,e⟩ := new
  exact ⟨(i,j), by simp [missing, pairs, e], by simp [h]⟩

private def close (g : Input n m) (r : Matrix n) : Table n (Table n Bool) :=
  let t := roundTable g r
  if _h : ∃ i j, lookup t i j = true ∧ r i j = false then close g (lookup t) else t
termination_by (missing r).length
decreasing_by exact progress g r _h

private theorem stable (g : Input n m) (r : Matrix n)
    (stop : ¬∃ i j, grow g r i j = true ∧ r i j = false) :
    Saturated (g.onTable r) := by
  have keep (i j) (h : grow g r i j = true) : r i j = true := by
    cases e : r i j
    · exact False.elim (stop ⟨i,j,h,e⟩)
    · rfl
  -- 停止時は各規則の結論がすでに表にある。
  constructor
  · exact fun x => keep x x ((grow_iff ..).mpr (.inr (.inl rfl)))
  · intro x y z a b
    exact keep x z ((grow_iff ..).mpr (.inr (.inr (.inl ⟨y,a,b⟩))))
  · intro x y fx fy e i j
    apply keep
    exact (grow_iff ..).mpr (.inr (.inr (.inr
      ⟨x,y,fx,fy,e,.input,⟨i,j⟩,by simp [Input.onTable, Input.graph]⟩)))
  · intro x y fx fy e p ne i j
    apply keep
    exact (grow_iff ..).mpr (.inr (.inr (.inr
      ⟨x,y,fx,fy,e,p,⟨i,j⟩,by simp [ne, Input.onTable, Input.graph]⟩)))

private theorem grow_le (g : Input n m) (r : Matrix n) {q : Fin n → Fin n → Prop}
    (sat : Saturated (g.graph q)) (inc : ∀ i j, r i j = true → q i j) :
    ∀ i j, grow g r i j = true → q i j := by
  intro i j h
  rcases (grow_iff ..).mp h with old | rfl | ⟨k,a,b⟩ | ⟨x,y,fx,fy,e,p,⟨u,v⟩,eq⟩
  · exact inc i j old
  · exact sat.refl i
  · exact sat.trans (inc _ _ a) (inc _ _ b)
  -- 分解の向きは位置で決まる。
  · split at eq
    · subst p
      obtain ⟨rfl,rfl⟩ := eq
      exact sat.neg fx fy (inc _ _ e) u v
    · obtain ⟨rfl,rfl⟩ := eq
      exact sat.pos fx fy (inc _ _ e) p (by assumption) u v

private theorem close_spec (g : Input n m) (r : Matrix n) :
    Saturated (g.onTable (lookup (close g r))) ∧
    (∀ i j, r i j = true → lookup (close g r) i j = true) ∧
    ∀ q, Saturated (g.graph q) → (∀ i j, r i j = true → q i j) →
      ∀ i j, lookup (close g r) i j = true → q i j := by
  induction r using close.induct g with
  | case1 r t h ih =>
    rw [close, dite_eq_left h]
    exact ⟨ih.1, fun i j a => ih.2.1 i j ((grow_iff ..).mpr (.inl a)),
      fun q sat inc => ih.2.2 q sat (grow_le g r sat inc)⟩
  | case2 r t h =>
    rw [close, dite_eq_right h]
    -- 停止時の表は直前の関係と等しい。表をそのまま返して検索に使う。
    have eq : lookup t = r := by
      funext i j
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun a => ?_, fun a => (grow_iff ..).mpr (.inl a)⟩
      cases b : r i j
      · exact False.elim (h ⟨i,j,a,b⟩)
      · rfl
    rw [eq]
    exact ⟨stable g r h, fun _ _ a => a, fun _ _ inc => inc⟩

private def initial (g : Input n m) : Matrix n :=
  fun i j => g.edges.any fun e => decide (e = (i,j))

private theorem initial_iff (g : Input n m) (i j) :
    initial g i j = true ↔ (i,j) ∈ g.edges := by simp [initial, List.any_eq_true]

/-- 元の辺を反射・推移・分解で閉じた表。衝突時にも定義する。 -/
def closure (g : Input n m) : Matrix n := lookup (close g (initial g))

/-- 閉包は飽和し、元の辺をすべて含み、これらを満たす任意の関係に含まれる。 -/
theorem closure_spec (g : Input n m) :
    Saturated (g.onTable (closure g)) ∧
    (∀ i j, (i,j) ∈ g.edges → closure g i j = true) ∧
    ∀ q, Saturated (g.graph q) → (∀ i j, (i,j) ∈ g.edges → q i j) →
      ∀ i j, closure g i j = true → q i j := by
  simpa only [closure, initial_iff] using close_spec g (initial g)

private def clean (g : Input n m) (r : Matrix n) : Bool :=
  decide (∀ x y, g.fixed x = true → g.fixed y = true → r x y = true →
    (g.head x).lower = true → (g.head y).upper = true →
    sameTag (g.head x) (g.head y) = true ∧
    (ports m).all (fun p => decide ((g.head y).hasPort p = true → (g.head x).hasPort p = true)) = true)

private theorem clean_iff (g : Input n m) (r : Matrix n) :
    clean g r = true ↔ NoClash (g.onTable r) := by
  simp only [clean, decide_eq_true_eq, Label.lower_iff, Label.upper_iff, sameTag_iff,
    List.all_eq_true, mem_ports, true_implies, Label.hasPort_iff]
  constructor
  · intro h x y a b e l u
    exact ⟨(h x y a b e l u).1, (h x y a b e l u).2⟩
  · intro h x y a b e l u
    exact ⟨(h a b e l u).tag, (h a b e l u).width⟩

/-- 固定根の衝突なら none、それ以外は最小閉包を返す。 -/
def saturate (g : Input n m) : Option (Matrix n) :=
  let t := close g (initial g)
  if clean g (lookup t) then some (lookup t) else none

/-- 成功結果はちょうど無衝突の最小閉包。 -/
theorem saturate_spec (g : Input n m) (r : Matrix n) :
    saturate g = some r ↔ r = closure g ∧ NoClash (g.onTable r) := by
  change (if clean g (closure g) then some (closure g) else none) = some r ↔ _
  by_cases h : clean g (closure g) = true
  · simp [h, eq_comm]
    rintro rfl
    exact (clean_iff ..).mp h
  · simp [h, ← clean_iff]
    rintro rfl
    exact Bool.eq_false_iff.mpr h

/-! ## モデルの保存

任意の割当てが誘導する木の比較関係は、固定節点の等式のもとで飽和する。
最小性をこの関係に適用すれば、元の辺から閉包全体への保存が従う。
-/

/-- 固定節点の等式と元の辺を満たす同じ割当てが、閉包を満たし衝突を排除する。 -/
theorem saturate_sound (g : Input n m) {v : Fin n → Tree m}
    (fix : RespectsConstructors g.original v)
    (ord : ∀ i j, (i,j) ∈ g.edges → v i ≤ v j) :
    NoClash (g.onTable (closure g)) ∧ ∀ i j, closure g i j = true → v i ≤ v j := by
  -- 両端が固定なら、木の比較から子の比較を取り出せる。
  have roots {i j} (a : g.fixed i = true) (b : g.fixed j = true) (e : v i ≤ v j) :
      Tree.mk (g.head i).read (fun p _ => v (g.atPort i p)) ≤
      Tree.mk (g.head j).read (fun p _ => v (g.atPort j p)) := by
    rw [fix i a, fix j b] at e
    exact e
  have sat : Saturated (g.graph (fun i j => v i ≤ v j)) := by
    refine ⟨fun _ => tree_refl _, fun a b => tree_trans a b, ?_, ?_⟩
    · intro i j a b e l u
      exact project (roots a b e) (p := .input) l u
    · intro i j a b e p ne l u
      have h := project (roots a b e) (p := p) l u
      rw [ite_eq_right ne] at h
      exact h
  -- 最小性で得た比較を反転すると、左下端・右上端以外では種類が一致し、左が右の全欄を持つ。
  have le := (closure_spec g).2.2 _ sat ord
  refine ⟨?_, le⟩
  intro i j a b e l u
  have h := roots a b (le _ _ e)
  change (g.head i).read ≠ .bot at l
  change (g.head j).read ≠ .top at u
  change Align (g.head i).read (g.head j).read
  generalize (g.head i).read = x, (g.head j).read = y at h l u ⊢
  cases h with
  | bot => contradiction
  | top => contradiction
  | step al _ _ => exact al

/-- 飽和の衝突で拒否した入力には有限木のモデルがない。 -/
theorem clash_no_model (g : Input n m) (bad : saturate g = none) :
    ¬∃ v : Fin n → Tree m, RespectsConstructors g.original v ∧
      ∀ i j, (i,j) ∈ g.edges → v i ≤ v j := by
  rintro ⟨v,fix,ord⟩
  have ok := (saturate_spec g _).mpr ⟨rfl, (saturate_sound g fix ord).1⟩
  rw [bad] at ok
  contradiction


end Yulang.Goal.FiniteTree.Saturation
end


/- Transcribed from the supervisor finite-tree proof: Search. -/
section
/-!
# 上下界をたどる探索

状態の各集合は節点ごとに一ビットを持つ。木の根を選ばずに、
下界が空でなく、かつ上界から要求のある位置だけをたどる。
-/
namespace Yulang.Goal.FiniteTree.Saturation
variable {n m : Nat}

private structure Bits (n : Nat) where
  lo : Fin n → Bool
  hi : Fin n → Bool

private def Bits.read (s : Bits n) : State n :=
  ⟨fun i => s.lo i = true, fun i => s.hi i = true⟩

private def startAt (g : Input n m) (r : Matrix n) (x : Fin n) : Bits n :=
  ⟨(tab fun i => g.fixed i && (g.head i).lower && r i x).get,
   (tab fun i => g.fixed i && (g.head i).upper && r x i).get⟩

private def advance (g : Input n m) (r : Matrix n) (s : Bits n) (p : Port m) : Bits n :=
  let l := if p = .input then s.hi else s.lo
  let u := if p = .input then s.lo else s.hi
  ⟨(tab fun i => decide (∃ x, l x = true ∧ (g.head x).hasPort p = true ∧
      (startAt g r (g.atPort x p)).lo i = true)).get,
   (tab fun i => decide (∃ y, u y = true ∧ (g.head y).hasPort p = true ∧
      (startAt g r (g.atPort y p)).hi i = true)).get⟩

private def follow (g : Input n m) (s : Bits n) (p : Port m) : Bool :=
  decide ((∃ x, s.lo x = true) ∧ ∃ y, s.hi y = true ∧ (g.head y).hasPort p = true)

private theorem start_read (g : Input n m) (r : Matrix n) (x) :
    (startAt g r x).read = root (g.onTable r) x := by
  simp [Bits.read, startAt, root, Input.onTable, Input.graph, and_assoc]

private theorem advance_read (g : Input n m) (r : Matrix n) (s : Bits n) (p) :
    (advance g r s p).read = next (g.onTable r) s.read p := by
  -- 入力のときだけ親の上下を入れ替え、各子の初期状態を合併する。
  simp only [Bits.read, advance, tab_get, decide_eq_true_eq]
  by_cases e : p = .input <;>
    simp [next, FromLo, FromHi, e, startAt, root, Input.onTable,
      Input.graph, and_assoc]

private theorem follow_iff (g : Input n m) (r : Matrix n) (s : Bits n) (p : Port m)
    (nc : NoClash (g.onTable r)) (good : Good (g.onTable r) s.read) :
    follow g s p = true ↔ Has (shape (g.onTable r) s.read) p := by
  simp only [follow, decide_eq_true_eq, Label.hasPort_iff]
  change ((∃ x, s.read.lo x) ∧ Need (g.onTable r) s.read p) ↔ _
  -- 片側が空なら位置はない。両側があれば View が要求欄の和集合を保証する。
  suffices ∀ k, View (g.onTable r) s.read k →
      ((∃ x, s.read.lo x) ∧ Need (g.onTable r) s.read p ↔ Has k p) from this _ (view nc good)
  intro k vw
  cases vw with
  | bot e => cases p <;> simp [Has, e]
  | top _ e =>
    have empty : ¬Need (g.onTable r) s.read p := fun ⟨y,b,_⟩ => e ⟨y,b⟩
    cases p <;> simp [Has, empty]
  | live a => simp [a.lo, a.ports]

/-! ## 履歴と停止性

列挙は停止証明にだけ使う。実行時には現在の経路との比較だけで再訪を判定する。
-/

private def same (s t : Bits n) : Bool :=
  decide (∀ i, s.lo i = t.lo i ∧ s.hi i = t.hi i)

private theorem same_iff (s t : Bits n) : same s t = true ↔ s.read = t.read := by
  simp only [same, decide_eq_true_eq]
  constructor
  · intro h
    unfold Bits.read
    rw [show s.lo = t.lo from funext fun i => (h i).1,
        show s.hi = t.hi from funext fun i => (h i).2]
  · intro e i
    exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg (fun a => a.lo i) e)),
           Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg (fun a => a.hi i) e))⟩

private def seen (xs : List (Bits n)) (s : Bits n) := xs.any (same s)

private theorem seen_iff (xs : List (Bits n)) (s) :
    seen xs s = true ↔ s.read ∈ xs.map Bits.read := by
  simp only [seen, List.any_eq_true, same_iff, List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private def vectors : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | k+1 => [true,false].flatMap fun b =>
      (vectors k).map fun t => Fin.cases (motive := fun _ => Bool) b t

private theorem mem_vectors (f : Fin n → Bool) : f ∈ vectors n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    have mem : f 0 ∈ [true,false] := by cases e : f 0 <;> simp
    refine List.mem_flatMap.mpr ⟨f 0, mem, List.mem_map.mpr
      ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

private def unused (xs : List (Bits n)) :=
  let states := (vectors n).flatMap fun a => (vectors n).map (Bits.mk a)
  states.filter fun t => !(seen xs t)

private theorem fewer (xs : List (Bits n)) (s) (h : ¬seen xs s = true) :
    (unused (s :: xs)).length < (unused xs).length := by
  -- 経路を延ばすと少なくとも s 自身が未訪問集合から消える。
  have eq : unused (s :: xs) = (unused xs).filter (fun t => !same t s) := by
    simp [unused, seen, List.filter_filter]
  rw [eq, List.length_filter_lt_length_iff_exists]
  refine ⟨s, List.mem_filter.mpr ⟨?_, by simp [h]⟩, by simp [same]⟩
  exact List.mem_flatMap.mpr ⟨s.lo, mem_vectors _, List.mem_map.mpr ⟨s.hi, mem_vectors _, rfl⟩⟩

private def visit (g : Input n m) (r : Matrix n) (xs : List (Bits n)) (s : Bits n) : Bool :=
  if _h : seen xs s then false
  else (ports m).all fun p =>
    if follow g s p then visit g r (s :: xs) (advance g r s p) else true
termination_by (unused xs).length
decreasing_by exact fewer xs s _h

/-- 各節点から始め、同一経路で上下界の対を再訪すると拒否する。 -/
def search (g : Input n m) (r : Matrix n) : Bool :=
  (List.finRange n).all fun x => visit g r [] (startAt g r x)

/-! ## 命題値の経路との対応 -/

private theorem visit_iff (g : Input n m) (r : Matrix n) (xs s) :
    visit g r xs s = true ↔ s.read ∉ xs.map Bits.read ∧
      ∀ p, follow g s p = true → visit g r (s :: xs) (advance g r s p) = true := by
  rw [visit, ← seen_iff]
  split <;> simp_all [List.all_eq_true]
  apply forall_congr'
  intro p
  cases follow g s p <;> simp

private theorem visit_of_path {g : Input n m} {r : Matrix n}
    (sat : Saturated (g.onTable r)) (nc : NoClash (g.onTable r))
    (ac : AcyclicFromRoots (g.onTable r)) (xs : List (Bits n)) (s : Bits n)
    (good : Good (g.onTable r) s.read)
    (path : Path (g.onTable r) s.read (xs.map Bits.read)) : visit g r xs s = true := by
  induction xs, s using visit.induct g r with
  | case1 xs s seenBefore => exact False.elim (ac path ((seen_iff ..).mp seenBefore))
  | case2 xs s _ ih =>
    -- 検査する位置はすべて実際の子なので、経路を一段延長できる。
    refine (visit_iff ..).mpr ⟨ac path, ?_⟩
    intro p h
    apply ih p
    · rw [advance_read]
      exact next_good sat good p
    · rw [advance_read, List.map_cons]
      exact path.step ⟨p, (follow_iff g r s p nc good).mp h, rfl⟩

/-- 飽和・無衝突の表では探索の成功と全初期状態からの再訪禁止が同値。 -/
theorem search_iff (g : Input n m) (r : Matrix n)
    (sat : Saturated (g.onTable r)) (nc : NoClash (g.onTable r)) :
    search g r = true ↔ AcyclicFromRoots (g.onTable r) := by
  simp only [search, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro success t ys path
    -- 任意の抽象経路を、探索が成功した具体的な呼び出しに持ち上げる。
    have rep : Good (g.onTable r) t ∧ ∃ (xs : List (Bits n)) (s : Bits n),
        xs.map Bits.read = ys ∧ s.read = t ∧ visit g r xs s = true := by
      induction path with
      | start x => exact ⟨root_good sat x, [], startAt g r x, rfl, start_read .., success x⟩
      | step _ edge ih =>
        obtain ⟨good,xs,s,rfl,rfl,ok⟩ := ih
        obtain ⟨p,h,rfl⟩ := edge
        refine ⟨next_good sat good p, s :: xs, advance g r s p, rfl, advance_read .., ?_⟩
        exact ((visit_iff ..).mp ok).2 p ((follow_iff g r s p nc good).mpr h)
    obtain ⟨_,xs,s,rfl,rfl,ok⟩ := rep
    exact ((visit_iff ..).mp ok).1
  · intro ac x
    apply visit_of_path sat nc ac
    · rw [start_read]
      exact root_good sat x
    · rw [start_read]
      exact .start x

/-- 元の辺を飽和し、衝突がなければ全初期状態を探索する。 -/
def decide (g : Input n m) : Bool :=
  match saturate g with
  | none => false
  | some r => search g r

/-- 任意の有限入力で、判定の成功と固定節点・元の全辺を満たす有限木の存在が同値。 -/
theorem decide_iff (g : Input n m) :
    decide g = true ↔ ∃ v : Fin n → Tree m, RespectsConstructors g.original v ∧
      ∀ i j, (i,j) ∈ g.edges → v i ≤ v j := by
  unfold decide
  cases e : saturate g with
  | none => simp [clash_no_model g e]
  | some r =>
    obtain ⟨rfl,nc⟩ := (saturate_spec ..).mp e
    have sat := (closure_spec g).1
    rw [search_iff g _ sat nc]
    constructor
    -- 再構成した割当てを元の辺に制限する。
    · intro ac
      obtain ⟨v,fix,le⟩ := realize sat nc ac
      exact ⟨v,fix,fun i j a => le i j ((closure_spec g).2.1 i j a)⟩
    -- 同じ割当てが閉包も満たすため、既存の降下定理を適用できる。
    · rintro ⟨v,fix,le⟩
      exact model_acyclic sat nc fix (saturate_sound g fix le).2


end Yulang.Goal.FiniteTree.Saturation
end

#print axioms Yulang.Goal.FiniteTree.Saturation.decide
#print axioms Yulang.Goal.FiniteTree.Saturation.decide_iff
