import StageA.Saturation

/-!
# 上下界をたどる探索

状態の各集合は節点ごとに一ビットを持つ。木の根を選ばずに、
下界が空でなく、かつ上界から要求のある位置だけをたどる。
-/
namespace StageA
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

#print axioms search
#print axioms decide
#print axioms search_iff
#print axioms decide_iff

end StageA
