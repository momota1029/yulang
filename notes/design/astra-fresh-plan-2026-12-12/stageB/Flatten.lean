import Reduce
import StageA.Search

/-!
# 木式から平坦グラフへ

両端の全部分式を集め、構文的に等しいものには同じ番号を付ける。
固定節点の等式を一段ずつ使えば、グラフの解は必ず変数の解釈から
各部分式を評価した値になる。
-/
namespace StageB
open StageA Yulang.Goal
variable {n m : Nat}

mutual
  /-- 根を含む全部分式。 -/
  def Term.nodes (t : Term n) : List (Term n) := t :: match t with
    | .arr a b => a.nodes ++ b.nodes
    | .record fs => fs.nodes
    | _ => []
  /-- 欄の値に現れる部分式。 -/
  def Spine.nodes : Spine n → List (Term n)
    | .nil => []
    | .cons _ t ts => t.nodes ++ ts.nodes
end

/-- 各式は自分の部分式。 -/
theorem Term.self_mem (t : Term n) : t ∈ t.nodes := by rw [nodes.eq_def]; exact .head _

mutual
  private theorem nested {t x : Term n} (h : x ∈ t.nodes) : x.nodes ⊆ t.nodes := by
    rw [Term.nodes.eq_def] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.Subset.refl _
    intro y hy
    rw [Term.nodes.eq_def]
    apply List.mem_cons_of_mem
    cases t with
    | arr a b =>
      rcases List.mem_append.mp h with u | u
      · exact List.mem_append_left _ (nested u hy)
      · exact List.mem_append_right _ (nested u hy)
    | record fs => exact nestedFields (fs := fs) h hy
    | _ => cases h
  private theorem nestedFields {fs : Spine n} {x : Term n} (h : x ∈ fs.nodes) :
      x.nodes ⊆ fs.nodes := by
    cases fs with
    | nil => cases h
    | cons i a b =>
      intro y hy
      rcases List.mem_append.mp h with u | u
      · exact List.mem_append_left _ (nested u hy)
      · exact List.mem_append_right _ (nestedFields u hy)
end

private theorem pick_mem {fs : Spine n} {l : Nat} {x : Term n}
    (h : fs.pick l = some x) : x ∈ fs.nodes := by
  cases fs with
  | nil => cases h
  | cons i t ts =>
    simp only [Spine.pick] at h
    split at h
    · cases h
      exact List.mem_append_left _ (Term.self_mem _)
    · exact List.mem_append_right _ (pick_mem h)
termination_by sizeOf fs

/-- 自由変数以外は固定節点。 -/
def Term.fixed : Term n → Bool
  | .var _ => false
  | _ => true

/-- 先頭欄が存在するラベルをすべて記録する。 -/
def Term.label (m : Nat) : Term n → Label m
  | .var _ | .bot => .bot
  | .top => .top
  | .atom i => .atom i
  | .arr _ _ => .arr
  | .record fs => .record fun i => (fs.pick i.val).isSome

/-- 指定位置の子。存在しない位置の値はモデル条件では使われない。 -/
def Term.down : Term n → Port m → Term n
  | .arr a _, .input => a
  | .arr _ b, .output => b
  | .record fs, .field i => (fs.pick i.val).getD .bot
  | _, _ => .bot

private theorem down_info (t : Term n) (p : Port m) (h : Has (t.label m).read p) :
    t.down p ∈ t.nodes ∧ sizeOf (t.down p) < sizeOf t := by
  cases t <;> cases p <;> simp only [Term.label,Label.read,Has] at h <;> try cases h
  all_goals simp only [Term.down,Term.nodes,List.mem_cons,List.mem_append]
  all_goals first
    | exact ⟨.inr (.inl (Term.self_mem _)),by simp; omega⟩
    | exact ⟨.inr (.inr (Term.self_mem _)),by simp; omega⟩
    | skip
  have e := (Option.some_get h).symm
  have hs := Spine.smaller e
  rw [e, Option.getD_some]
  exact ⟨.inr (pick_mem e),by simp; omega⟩

private theorem unfold_fixed (v : Val n m) (t : Term n) (h : t.fixed = true) :
    t.eval v = .mk (t.label m).read (fun p _ => (t.down p).eval v) := by
  cases t <;> try cases h
  all_goals
    simp only [Term.eval,bot,top,atom,arr,recd,Term.label,Label.read]
    apply congrArg (Tree.mk _)
    funext p hp
    cases p <;> first | rfl | (change False at hp; contradiction) | skip
  rename_i fs i
  change (fs.pick i.val).isSome = true at hp
  change ((fs.pick i.val).get hp).eval v = ((fs.pick i.val).getD .bot).eval v
  conv => rhs; rw [← Option.some_get hp]
  rfl

/-! ## 採番と元の辺 -/

/-- 端点の部分式を重複なしに並べる。 -/
def catalog (es : Rows n) : List (Term n) :=
  (es.flatMap fun e => e.1.nodes ++ e.2.nodes).eraseDups

/-- 最後の一つは範囲外の問合せ用の下端。 -/
abbrev Index (es : Rows n) := Fin ((catalog es).length + 1)

/-- 最初の一致の位置に番号を振る。 -/
def number (es : Rows n) (t : Term n) : Index es :=
  ⟨min ((catalog es).idxOf t) (catalog es).length, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

/-- 番号が指す木式。 -/
def entry (es : Rows n) (i : Index es) : Term n := (catalog es)[i.val]?.getD .bot

private theorem retrieve {es : Rows n} {t : Term n} (h : t ∈ catalog es) :
    entry es (number es t) = t := by
  have u := List.idxOf_lt_length_of_mem h
  simp only [entry,number,Nat.min_eq_left (Nat.le_of_lt u),List.getElem?_eq_getElem u,List.getElem_idxOf u,Option.getD_some]

private theorem endpoints {es : Rows n} {e : Term n × Term n} (h : e ∈ es) :
    e.1 ∈ catalog es ∧ e.2 ∈ catalog es := by
  constructor
  · exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨e,h,List.mem_append_left _ e.1.self_mem⟩)
  · exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨e,h,List.mem_append_right _ e.2.self_mem⟩)

private theorem closed {es : Rows n} {t : Term n} (h : t ∈ catalog es) :
    t.nodes ⊆ catalog es := by
  obtain ⟨e,he,ht⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  intro y hy
  apply List.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨e,he,?_⟩
  rcases List.mem_append.mp ht with u | u
  · exact List.mem_append_left _ (nested u hy)
  · exact List.mem_append_right _ (nested u hy)

private theorem down_mem {es : Rows n} (i : Index es) (p : Port m)
    (h : Has ((entry es i).label m).read p) : (entry es i).down p ∈ catalog es := by
  by_cases u : i.val < (catalog es).length
  · have e : entry es i ∈ catalog es := by
      rw [entry,List.getElem?_eq_getElem u,Option.getD_some]
      exact List.getElem_mem u
    exact closed e (down_info _ _ h).1
  · rw [entry,List.getElem?_eq_none (Nat.le_of_not_gt u),Option.getD_none] at h
    cases p <;> cases h

private def raw (es : Rows n) : Input ((catalog es).length + 1) (width es) where
  fixed i := (entry es i).fixed
  head i := (entry es i).label (width es)
  atPort i p := number es ((entry es i).down p)
  edges := es.map fun e => (number es e.1,number es e.2)

/-- Stage A の判定定理と同じ、元の辺についてのモデル条件。 -/
def GraphModel (g : Input n m) (v : Fin n → Tree m) :=
  RespectsConstructors g.original v ∧ ∀ i j, (i,j) ∈ g.edges → v i ≤ v j

private theorem model_eval {es : Rows n} {w : Index es → Tree (width es)}
    (ok : GraphModel (raw es) w) {t : Term n} (h : t ∈ catalog es) :
    w (number es t) = t.eval (fun x => w (number es (.var x))) := by
  let v : Val n (width es) := fun x => w (number es (.var x))
  by_cases f : t.fixed = true
  · have eq := ok.1 (number es t)
    change (entry es (number es t)).fixed = true → w (number es t) =
      .mk ((entry es (number es t)).label (width es)).read
        (fun p _ => w (number es ((entry es (number es t)).down p))) at eq
    rw [retrieve h] at eq
    rw [eq f,unfold_fixed v t f]
    apply congrArg (Tree.mk _)
    funext p hp
    obtain ⟨sub,lt⟩ := down_info t p hp
    exact model_eval ok (closed h sub)
  · cases t <;> first | contradiction | rw [Term.eval]
termination_by sizeOf t

/-- 全木式で、木解の存在と平坦グラフのモデルの存在が一致する。 -/
private theorem raw_iff (es : Rows n) : TreeSat es ↔ ∃ w, GraphModel (raw es) w := by
  constructor
  -- 固定節点には部分式の評価値を与える。子は必ず表に入っている。
  · rintro ⟨v,h⟩
    refine ⟨fun i => (entry es i).eval v,?_,?_⟩
    · intro i f
      change (entry es i).fixed = true at f
      change (entry es i).eval v = .mk ((entry es i).label (width es)).read
        (fun p _ => (entry es (number es ((entry es i).down p))).eval v)
      rw [unfold_fixed v _ f]
      apply congrArg (Tree.mk _)
      funext p hp
      rw [retrieve (down_mem i p hp)]
    · intro i j e
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp e
      cases eq
      simp only
      rw [retrieve (endpoints ht).1,retrieve (endpoints ht).2]
      exact h t ht
  -- 逆に変数番号だけを読み、各端点の評価値を固定節点の等式から得る。
  · rintro ⟨w,ok⟩
    refine ⟨fun x => w (number es (.var x)),?_⟩
    intro e h
    rw [← model_eval ok (endpoints h).1,← model_eval ok (endpoints h).2]
    exact ok.2 _ _ (List.mem_map.mpr ⟨e,h,rfl⟩)

/-! ## 反復参照に備えて節点情報を保存する -/

private def cachePorts {α : Type} (f : Port m → α) : Port m → α :=
  let a := f .input
  let b := f .output
  let fs := tab fun i => f (.field i)
  fun p => match p with
    | .input => a
    | .output => b
    | .field i => fs.get i

private theorem cachePorts_eq {α : Type} (f : Port m → α) : cachePorts f = f := by
  funext p
  cases p <;> simp [cachePorts]

private def cache (g : Input n m) : Input n m :=
  ⟨(tab g.fixed).get, (tab g.head).get, (tab fun i => cachePorts (g.atPort i)).get, g.edges⟩

private theorem cache_eq (g : Input n m) : cache g = g := by
  have read {α : Type} (f : Fin n → α) : (tab f).get = f := funext (tab_get f)
  simp only [cache,read,cachePorts_eq]

/-- 各部分式の根と子番号を表に置き、元の不等式だけを辺として渡す。 -/
def flatten (es : Rows n) : Input ((catalog es).length + 1) (width es) := cache (raw es)

/-- 全木式で、木解の存在と平坦グラフのモデルの存在が一致する。 -/
theorem flatten_iff (es : Rows n) : TreeSat es ↔ ∃ w, GraphModel (flatten es) w := by
  rw [flatten,cache_eq]
  exact raw_iff es

/-- 任意の木式列を平坦化して Stage A で判定する。 -/
def treeDecide (es : Rows n) := StageA.decide (flatten es)

/-- 木式の判定成功と全不等式の有限木解の存在は同値。 -/
theorem treeDecide_iff (es : Rows n) : treeDecide es = true ↔ TreeSat es := by
  rw [treeDecide,StageA.decide_iff,flatten_iff]
  rfl

/-- 発行形以外では false を返す。 -/
def decideScheme (s : Scheme) : Bool :=
  if EmittedShape s then treeDecide (lower s) else false

/-- 発行形であれば、判定成功と Spec のインスタンスの存在が同値。 -/
theorem decideScheme_iff {s : Scheme} (h : EmittedShape s) :
    decideScheme s = true ↔ ∃ t, s.Instance t := by
  rw [decideScheme,ite_eq_left h,treeDecide_iff,reduce_exact h]

#print axioms Term.nodes
#print axioms Term.down
#print axioms instDecidableEqTerm
#print axioms instDecidableEqKey
#print axioms catalog
#print axioms number
#print axioms entry
#print axioms width
#print axioms flatten
#print axioms flatten_iff
#print axioms treeDecide
#print axioms treeDecide_iff
#print axioms decideScheme
#print axioms decideScheme_iff
end StageB
