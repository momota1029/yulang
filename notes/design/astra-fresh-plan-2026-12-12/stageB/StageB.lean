import Plain
import Restrict

/-!
# 空表での必要十分条件と忘却

二つの型の大きさの和で帰納する。レコードの比較で、右辺に要求された
すべてのラベルを有限範囲内に戻すときに上界の仮定を使う。
-/
namespace StageB
open StageA Yulang.Goal
variable {m : Nat}

private def ExactAt (m : Nat) (x : MonoTy) (y : Demand) : Prop :=
  spanTy x ≤ m → spanTy y ≤ m → (G CastTable.empty x y ↔ N m x ≤ N m y)

private theorem exactRecord (r : RecordTy Empty .producer) (s : RecordTy Empty .demand)
    (ih : ∀ (x : MonoTy) (y : Demand), sizeOf x < sizeOf r → sizeOf y < sizeOf s →
      ExactAt m x y) : ExactAt m (.record r) (.record s) := by
  intro sr ss
  simp only [spanTy] at sr ss
  rw [G_record_iff,N,N,recd_le]
  constructor
  · intro h i j
    obtain ⟨x,e,u⟩ := h i.val _ (lookup_child j)
    have k : dom r i := by simp [dom,e]
    have eq := Option.some.inj (e.symm.trans (lookup_child k))
    subst x
    exact ⟨k,(ih _ _ (lookup_lt (lookup_child k)) (lookup_lt (lookup_child j))
      (lookup_span (lookup_child k) sr).2 (lookup_span (lookup_child j) ss).2).mp u⟩
  · intro h l y e
    let i : Fin m := ⟨l,(lookup_span e ss).1⟩
    have j : dom s i := by simp [dom,i,e]
    have eq := Option.some.inj (e.symm.trans (lookup_child j))
    rw [eq]
    obtain ⟨k,u⟩ := h i j
    exact ⟨_,lookup_child k,(ih _ _ (lookup_lt (lookup_child k)) (lookup_lt (lookup_child j))
      (lookup_span (lookup_child k) sr).2 (lookup_span (lookup_child j) ss).2).mpr u⟩

private theorem exactUnion {x y : MonoTy} {z : Demand}
    (a : ExactAt m x z) (b : ExactAt m y z) : ExactAt m (.union x y) z := by
  intro s t
  simp only [spanTy,Nat.max_le] at s
  rw [G_union,N,join_le,a s.1 t,b s.2 t]

private theorem exactInter {x : MonoTy} {y z : Demand}
    (a : ExactAt m x y) (b : ExactAt m x z) : ExactAt m x (.inter y z) := by
  intro s t
  simp only [spanTy,Nat.max_le] at t
  simp only [G_inter,N,le_meet,a s t.1,b s t.2]

private theorem normArrow {p : Polarity} (u : Ty Empty p.flip) (v : Ty Empty p) :
    N m (.arrow u v) = arr (N m u) (N m v) := by rw [N]

private theorem exactArrow {u b : Demand} {a v : MonoTy}
    (i : ExactAt m a u) (o : ExactAt m v b) : ExactAt m (.arrow u v) (.arrow a b) := by
  intro s t
  simp only [spanTy,Nat.max_le] at s t
  rw [G_arrow0,normArrow (p := .producer) u v,normArrow (p := .demand) a b,arr_le,i t.1 s.1,o s.2 t.2]
  exact Iff.rfl

private theorem exactNominal (i j : Nat) : ExactAt m (.nominal i) (.nominal j) := by
  intro _ _
  simp only [N,atom_le,Nat.add_right_cancel_iff]
  constructor
  · intro h
    have u := h 0 (.nominal j) (Or.inl rfl)
    simpa [Probe.holdsAt,Probe.step,CastTable.empty] using u
  · rintro rfl k t u
    cases k <;> cases t <;> exact u

set_option maxHeartbeats 2000000 in
private theorem exactAt (x : MonoTy) (y : Demand) : ExactAt m x y := by
  induction n : sizeOf x + sizeOf y using Nat.strongRecOn generalizing x y with
  | ind n ih =>
  -- 和と交差を先に開き、構造が一致する場合は子の比較に帰着する。
  cases x
  case param e => cases e
  case union =>
    apply exactUnion <;> apply ih _ _ _ _ rfl <;> simp at n ⊢ <;> omega
  all_goals cases y
  all_goals try apply exactInter <;> apply ih _ _ _ _ rfl <;> simp at n ⊢ <;> omega
  case arrow.arrow u v a b =>
    apply exactArrow <;> apply ih _ _ _ _ rfl
    · change sizeOf a + sizeOf u < _
      simp at n
      omega
    · simp at n
      omega
  all_goals try
    apply exactRecord
    intro a b u v
    apply ih _ _ _ _ rfl
    simp at n
    omega
  all_goals try apply exactNominal
  all_goals try contradiction
  all_goals intro _ _
  all_goals simp [N]
  all_goals try exact fun k t _ => never_holds k t
  all_goals try exact G_any _
  all_goals try
    intro k t h
    cases k <;> cases t <;> exact h
  -- 残る異種の根は深さ 0 の観測で分離できる。never には原子を二種類試す。
  all_goals
    intro h
    solve
    | have u := h 0 .int
      simp [Probe.holdsAt,Probe.step,CastTable.empty] at u
    | have u := h 0 .bool
      simp [Probe.holdsAt,Probe.step,CastTable.empty] at u
    | have u := h 0 .unit
      simp [Probe.holdsAt,Probe.step,CastTable.empty] at u
    | have u := h 0 .records
      simp [Probe.holdsAt,Probe.step] at u
    | have u := h 0 (.call .never .trivial)
      simp [Probe.holdsAt,Probe.step] at u
    | rename_i j _ _
      have u := h 0 (.nominal j)
      simp [Probe.holdsAt,Probe.step,CastTable.empty] at u

/-- 全ラベルを含む範囲では、空表の受理と木の比較が同値になる。 -/
theorem accept0 {P : MonoTy} {D : Demand} (hp : spanTy P ≤ m) (hd : spanTy D ≤ m) :
    Accepts CastTable.empty P D ↔ N m P ≤ N m D := exactAt P D hp hd

/-- 任意の閉型対に対し、必要な上界を選んだ形の受理同値。 -/
theorem accept0_full (P : MonoTy) (D : Demand) :
    Accepts CastTable.empty P D ↔
      N (max (spanTy P) (spanTy D)) P ≤ N (max (spanTy P) (spanTy D)) D :=
  accept0 (Nat.le_max_left _ _) (Nat.le_max_right _ _)

private theorem testDemand {P : MonoTy} (hp : spanTy P ≤ m) :
    Accepts CastTable.empty P (embed .demand (N m P)) := by
  apply (accept0 hp (span_embed _)).mpr
  rw [N_embed]
  exact tree_refl _

/-- 右辺を正規化した木の要求を空表で試す。 -/
private theorem sub_bounded {P Q : MonoTy} (hp : spanTy P ≤ m) (hq : spanTy Q ≤ m)
    (h : Subtype P Q) : N m P ≤ N m Q := by
  have le := (accept0 hp (span_embed _)).mp (h CastTable.empty _ (testDemand hq))
  rwa [N_embed] at le

/-- 対条件は空表の一成分だけでも木の比較を与える。 -/
private theorem pair_bounded {D : Demand} {P : MonoTy} (hd : spanTy D ≤ m) (hp : spanTy P ≤ m)
    (h : G CastTable.empty D P) : N m D ≤ N m P := by
  -- 正規化した要求の木を生産極に戻し、元の要求を満たすことを使う。
  have left : Accepts CastTable.empty (embed .producer (N m D)) D := by
    apply (accept0 (span_embed _) hd).mpr
    rw [N_embed]
    exact tree_refl _
  have le := (accept0 (span_embed (p := .producer) (N m D))
    (span_embed (p := .demand) (N m P))).mp
    (fun k t u => left k t (h k t (testDemand hp k t u)))
  rwa [N_embed,N_embed] at le


/-! ## 入力に現れないラベルも許す忘却

比較する二型の全ラベルが入る範囲で証明してから、所与の $m$ に制限する。
-/

/-- 受理から比較への向きでは、範囲の仮定は要らない。 -/
theorem accept_forget {P : MonoTy} {D : Demand} (h : Accepts CastTable.empty P D) :
    N m P ≤ N m D := by
  let n := max m (max (spanTy P) (spanTy D))
  exact restrict_N (show m ≤ n by unfold n; omega)
    ((accept0 (by unfold n; omega) (by unfold n; omega)).mp h)

/-- 全表の部分型は任意のラベル範囲で木の比較を与える。 -/
theorem sub_forget {P Q : MonoTy} (h : Subtype P Q) : N m P ≤ N m Q := by
  let n := max m (max (spanTy P) (spanTy Q))
  exact restrict_N (show m ≤ n by unfold n; omega)
    (sub_bounded (by unfold n; omega) (by unfold n; omega) h)

/-- 空表の対条件だけでも任意のラベル範囲で比較できる。 -/
theorem pair_forget0 {D : Demand} {P : MonoTy} (h : G CastTable.empty D P) :
    N m D ≤ N m P := by
  let n := max m (max (spanTy D) (spanTy P))
  exact restrict_N (show m ≤ n by unfold n; omega)
    (pair_bounded (by unfold n; omega) (by unfold n; omega) h)

/-- インスタンスの全表条件からスロットの不等式が従う。 -/
theorem pair_forget {D : Demand} {P : MonoTy} (h : Gstar D P) : N m D ≤ N m P :=
  pair_forget0 (h CastTable.empty)

/-- 埋め戻した木同士なら任意の二極で全表条件と木の順序は一致する。 -/
theorem embed_G_iff {a b : Tree m} {p q : Polarity} :
    Gstar (embed p a) (embed q b) ↔ a ≤ b := by
  refine ⟨fun h => ?_,embed_G p q⟩
  have u := embed_G .producer p (tree_refl a) CastTable.empty
  have v := embed_G q .demand (tree_refl b) CastTable.empty
  have acc : Accepts CastTable.empty (embed .producer a) (embed .demand b) :=
    fun k t x => u k t (h _ k t (v k t x))
  simpa only [N_embed] using accept_forget (m := m) acc

/-- 埋め戻した生産型同士では部分型も同じ順序になる。 -/
theorem embed_sub_iff {a b : Tree m} :
    Subtype (embed .producer a) (embed .producer b) ↔ a ≤ b := by
  exact ⟨fun h => by simpa only [N_embed] using sub_forget (m := m) h,
    fun h => G_sub (embed_G _ _ h)⟩

/-! ## 交差列を持つ一行の存在同値 -/

private theorem requirements_le {xs : List Demand} {d : Demand} (u : d ∈ xs) :
    N m (requirements xs) ≤ N m d := by
  induction xs with
  | nil => cases u
  | cons x xs ih =>
    change N m (.inter x (requirements xs)) ≤ _
    rw [N]
    have b := le_meet.mp (tree_refl (meet (N m x) (N m (requirements xs))))
    rcases List.mem_cons.mp u with h|h
    · subst d
      exact b.1
    · exact tree_trans b.2 (ih h)

/-- 左入力が交差列で、各項と出力・右辺が和・交差を含まない行の正確な還元。 -/
theorem lambda_iff (xs : List Demand) {b z : MonoTy}
    (h : ∀ d ∈ xs, Plain d ∧ spanTy d ≤ m)
    (hb : Plain b) (hz : Plain z) (sb : spanTy b ≤ m) (sz : spanTy z ≤ m) :
    Subtype (.arrow (requirements xs) b) z ↔
      ∃ a : Tree m, (∀ d ∈ xs, a ≤ N m d) ∧ arr a (N m b) ≤ N m z := by
  constructor
  · intro sub
    refine ⟨N m (requirements xs),fun _ u => requirements_le u,?_⟩
    have le := sub_forget (m := m) sub
    rw [normArrow (p := .producer) (requirements xs) b] at le
    exact le
  · rintro ⟨a,u,v⟩
    exact lambda_sub a xs (fun d k => ⟨(h d k).1,(h d k).2,u d k⟩) hb hz sb sz v

end StageB

/-! ## 公理監査 -/
#print axioms StageB.exactRecord
#print axioms StageB.exactUnion
#print axioms StageB.exactInter
#print axioms StageB.normArrow
#print axioms StageB.exactArrow
#print axioms StageB.exactNominal
#print axioms StageB.exactAt
#print axioms StageB.accept0
#print axioms StageB.accept0_full
#print axioms StageB.testDemand
#print axioms StageB.sub_bounded
#print axioms StageB.pair_bounded
#print axioms StageB.accept_forget
#print axioms StageB.sub_forget
#print axioms StageB.pair_forget0
#print axioms StageB.pair_forget
#print axioms StageB.embed_G_iff
#print axioms StageB.embed_sub_iff
#print axioms StageB.requirements_le
#print axioms StageB.lambda_iff
