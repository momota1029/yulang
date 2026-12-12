import Bridge

/-!
# 和と交差のない部分の復元

埋め戻した木と同じ構造を持つ型でも、欄の順番と重複は異なり得る。
全表の観測を双方向に移せることを先頭欄だけで示す。
-/
namespace StageB
open StageA Yulang.Goal
variable {p q r : Polarity} {m : Nat}

mutual
  /-- どの深さにも和・交差を含まない閉型。 -/
  def Plain {p : Polarity} : Ty Empty p → Prop
    | .union _ _ | .inter _ _ => False
    | .arrow u v => Plain u ∧ Plain v
    | .record fs => PlainFields fs
    | _ => True
  /-- 隠れる重複欄を含め、すべての欄が和・交差を含まない。 -/
  def PlainFields {p : Polarity} : RecordTy Empty p → Prop
    | .nil => True
    | .cons _ x xs => Plain x ∧ PlainFields xs
end

private theorem plain_pack (d : Fin m → Prop) (f : ∀ i, d i → Ty Empty p)
    (h : ∀ i u, Plain (f i u)) (xs : List (Fin m)) : PlainFields (pack d f xs) := by
  induction xs with
  | nil => simp [pack,PlainFields]
  | cons i xs ih =>
    rw [pack]
    split
    · exact ⟨h _ _,ih⟩
    · exact ih

/-- 両極の埋め戻しで、右辺に和が生じることはない。 -/
theorem plain_embed (t : Tree m) : Plain (embed p t) := by
  induction t using byTree generalizing p with
  | bot | top => simp [Plain]
  | atom n =>
    match n with
    | 0 | 1 | 2 | _+3 => simp [literal,Plain]
  | arr _ _ ia ib => simp [Plain,ia,ib]
  | recd d f ih =>
    rw [embed_recd,Plain]
    exact plain_pack _ _ (fun i u => ih i u) _

private theorem plain_lookup {fs : RecordTy Empty p} {i : Nat} {x : Ty Empty p}
    (e : lookup fs i = some x) (h : PlainFields fs) : Plain x := by
  cases fs with
  | nil => simp [lookup] at e
  | cons j y ys =>
    simp only [lookup] at e
    split at e
    · cases e
      exact h.1
    · exact plain_lookup e h.2
termination_by sizeOf fs

/-- 全表での包含は、途中の極にかかわらず合成できる。 -/
theorem G_trans {x : Ty Empty p} {y : Ty Empty q} {z : Ty Empty r}
    (a : Gstar x y) (b : Gstar y z) : Gstar x z :=
  fun c k t h => a c k t (b c k t h)

private def Round (m : Nat) (x : Ty Empty p) : Prop :=
  Gstar x (embed p (N m x)) ∧ Gstar (embed p (N m x)) x

private theorem roundRecord (fs : RecordTy Empty p) (s : spanFields fs ≤ m)
    (ih : ∀ i (u : dom (m := m) fs i), Round m (child fs i u)) :
    Round m (.record fs) := by
  unfold Round
  rw [N,embed_recd]
  constructor
  · intro c
    apply G_record
    intro j y h
    obtain ⟨i,u,rfl,rfl⟩ := lookup_fields.mp h
    exact ⟨_,lookup_child u,(ih i u).1 c⟩
  · intro c
    apply G_record
    intro j y h
    let i : Fin m := ⟨j,(lookup_span h s).1⟩
    have u : dom fs i := by simp [dom,i,h]
    rw [Option.some.inj (h.symm.trans (lookup_child u))]
    exact ⟨_,lookup_fields.mpr ⟨i,u,rfl,rfl⟩,(ih i u).2 c⟩

/-- 和・交差のない閉型は、全ラベルを残して埋め戻すと全表で元の型と同じ観測を持つ。 -/
theorem plain_round {x : Ty Empty p} (h : Plain x) (s : spanTy x ≤ m) :
    Gstar x (embed p (N m x)) ∧ Gstar (embed p (N m x)) x := by
  induction n : sizeOf x using Nat.strongRecOn generalizing p x with
  | ind n ih =>
  cases x with
  | param a => cases a
  | union | inter => cases h
  | record fs =>
    apply roundRecord fs s
    intro i u
    have e := lookup_child u
    exact ih _ (by have := lookup_lt e; simp at n; omega) (plain_lookup e h)
      (lookup_span e s).2 rfl
  | arrow a b =>
    simp only [spanTy,Nat.max_le] at s
    have u := ih _ (by simp at n; omega) h.1 s.1 rfl
    have v := ih _ (by simp at n; omega) h.2 s.2 rfl
    rw [N,embed_arr]
    exact ⟨fun c => G_arrow (u.2 _) (v.1 c), fun c => G_arrow (u.1 _) (v.2 c)⟩
  | _ =>
    simp only [N,embed_bot,embed_top,embed_atom,literal]
    exact ⟨fun _ _ _ u => u, fun _ _ _ u => u⟩

/-- 重複欄のある型にも、両辺が和・交差を含まず全ラベルが入るなら復元を適用できる。 -/
theorem plain_G {x : Ty Empty p} {y : Ty Empty q}
    (hx : Plain x) (hy : Plain y) (sx : spanTy x ≤ m) (sy : spanTy y ≤ m)
    (le : N m x ≤ N m y) : Gstar x y :=
  G_trans (plain_round hx sx).1 (G_trans (embed_G p q le) (plain_round hy sy).2)

/-! ## λ 行で左に残る交差

交差を開いて得た各不等式から、空表での入力条件を復元する。
任意の表における矢印比較にはこの入力条件だけで足りる。
-/

/-- 空列を any とする右結合の交差。 -/
def requirements (xs : List Demand) : Demand := xs.foldr Ty.inter .any

/-- 補助木が各項以下なら、その要求極は交差のすべての観測を空表で保証する。 -/
theorem requirements_G (a : Tree m) (xs : List Demand)
    (h : ∀ d ∈ xs, Plain d ∧ spanTy d ≤ m ∧ a ≤ N m d) :
    G CastTable.empty (embed .demand a) (requirements xs) := by
  induction xs with
  | nil => exact G_any _
  | cons d xs ih =>
    have k := h d (by simp)
    apply G_inter.mpr
    exact ⟨G_trans (embed_G .demand .demand k.2.2) (plain_round k.1 k.2.1).2 _,
      ih fun t u => h t (by simp [u])⟩

/-- 左入力だけが交差列の λ 行を、補助木と各項の比較から全表の部分型に戻す。 -/
theorem lambda_sub (a : Tree m) (xs : List Demand) {b z : MonoTy}
    (h : ∀ d ∈ xs, Plain d ∧ spanTy d ≤ m ∧ a ≤ N m d)
    (hb : Plain b) (hz : Plain z) (sb : spanTy b ≤ m) (sz : spanTy z ≤ m)
    (le : arr a (N m b) ≤ N m z) : Subtype (.arrow (requirements xs) b) z := by
  -- 交差を補助木の要求に置き換える。出力の観測は変わらない。
  have u : Gstar (.arrow (requirements xs) b : MonoTy) (.arrow (embed .demand a) b : MonoTy) :=
    fun _ => G_arrow (requirements_G a xs h) (fun _ _ v => v)
  apply G_sub
  apply G_trans u
  apply plain_G (m := m) _ hz _ sz
  · rw [N.eq_def]
    change arr (N m (embed .demand a)) (N m b) ≤ N m z
    rwa [N_embed]
  · exact ⟨plain_embed _,hb⟩
  · exact Nat.max_le.mpr ⟨span_embed _,sb⟩

end StageB

/-! ## 公理監査 -/
#print axioms StageB.plain_pack
#print axioms StageB.plain_embed
#print axioms StageB.plain_lookup
#print axioms StageB.G_trans
#print axioms StageB.roundRecord
#print axioms StageB.plain_round
#print axioms StageB.plain_G
#print axioms StageB.requirements_G
#print axioms StageB.lambda_sub
