import Std

/-!
# 有限木制約の再構成

ラベルの全体を $Fin\ m$ とする。根ごとに子の位置を指定することで、
矢印の出力とレコードの欄を共変な位置として同じ証明で扱える。
入力の位置だけは比較の向きと上下界の役割が逆になる。
-/
namespace StageA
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

#print axioms tree_refl
#print axioms tree_trans
#print axioms mono
#print axioms fixed_next
#print axioms reproduce
#print axioms accessible
#print axioms realize
#print axioms descend
#print axioms model_acyclic

end StageA
