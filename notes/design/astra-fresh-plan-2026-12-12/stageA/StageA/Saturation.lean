import StageA

/-!
# 有限グラフの最小閉包

入力の辺だけを真にした表から始める。一巡分の帰結をすべて加え、
新しい辺がなくなったところで固定根の衝突を調べる。
衝突を調べる前の閉包にも最小性が成り立つ。
-/
namespace StageA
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

#print axioms closure
#print axioms saturate
#print axioms closure_spec
#print axioms saturate_spec
#print axioms saturate_sound
#print axioms clash_no_model

end StageA
