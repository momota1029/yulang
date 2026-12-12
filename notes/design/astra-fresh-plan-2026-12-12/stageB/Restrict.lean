import Normal

/-!
# ラベル範囲を縮める

存在証人が入力にないラベルを含んでも、小さい範囲に制限できるようにする。
制限の左右の随伴を構成すれば、和・交差の普遍性をそのまま移せる。
-/
namespace StageB
open StageA Yulang.Goal
variable {m n : Nat}

/-- 木の順序は反対称。 -/
theorem antisymm {x y : Tree m} (h : x ≤ y) (k : y ≤ x) : x = y := by
  induction x using byTree generalizing y <;> cases y using splitTree <;>
    simp at h k <;> try contradiction
  · rfl
  · rfl
  · rw [h]
  · rename_i a b u v c e
    rw [u k.1 h.1,v h.2 k.2]
  · rename_i d f ih s g
    have eq : d = s := funext fun i => propext
      ⟨fun u => (k i u).choose, fun v => (h i v).choose⟩
    subst s
    congr 1
    funext i u
    exact ih i u (h i u).choose_spec (k i u).choose_spec

/-- 添字範囲を小さくし、余った欄を各深さで捨てる。 -/
noncomputable def cut (e : m ≤ n) (t : Tree n) : Tree m :=
  Tree.rec (motive := fun _ => Tree m) (fun k _ ih =>
    match k with
    | .bot => bot
    | .top => top
    | .atom i => atom i
    | .arr => arr (ih .input trivial) (ih .output trivial)
    | .record d => recd (fun i => d (i.castLE e))
        fun i h => ih (.field (i.castLE e)) h) t

variable (e : m ≤ n)
private theorem cut_bot : cut e bot = bot := rfl
private theorem cut_top : cut e top = top := rfl
private theorem cut_atom (i : Nat) : cut e (atom i) = atom i := rfl
private theorem cut_arr (a b : Tree n) : cut e (arr a b) = arr (cut e a) (cut e b) := rfl
private theorem cut_recd (d : Fin n → Prop) (f : ∀ i, d i → Tree n) :
    cut e (recd d f) = recd (fun i => d (i.castLE e))
      (fun i h => cut e (f (i.castLE e) h)) := rfl

attribute [local simp] cut_bot cut_top cut_atom cut_arr cut_recd

/-! 上側への拡張では余分な欄を持たず、下側ではすべてに下端を入れる。
矢印入力では上下を交換する。 -/
private def more (fill : Bool) (d : Fin m → Prop) (i : Fin n) : Prop :=
  if h : i.val < m then d ⟨i.val,h⟩ else fill = true

private def growFields (fill : Bool) (d : Fin m → Prop) (f : ∀ i, d i → Tree n)
    (i : Fin n) (h : more fill d i) : Tree n :=
  if u : i.val < m then f ⟨i.val,u⟩ (by simpa [more,u] using h) else bot

private noncomputable def grow (fill : Bool) (t : Tree m) : Tree n :=
  Tree.rec (motive := fun _ => Bool → Tree n) (fun k _ ih b =>
    match k with
    | .bot => bot
    | .top => top
    | .atom i => atom i
    | .arr => arr (ih .input trivial (!b)) (ih .output trivial b)
    | .record d => recd (more b d) (growFields b d (fun i h => ih (.field i) h b))) t fill

variable (b : Bool)
private theorem grow_bot : grow b (bot : Tree m) = (bot : Tree n) := rfl
private theorem grow_top : grow b (top : Tree m) = (top : Tree n) := rfl
private theorem grow_atom (i : Nat) : grow b (atom i : Tree m) = (atom i : Tree n) := rfl
private theorem grow_arr (x y : Tree m) :
    grow b (arr x y) = (arr (grow (!b) x) (grow b y) : Tree n) := rfl
private theorem grow_recd (d : Fin m → Prop) (f : ∀ i, d i → Tree m) :
    grow b (recd d f) = (recd (more b d) (growFields b d (fun i h => grow b (f i h))) : Tree n) := rfl

attribute [local simp] grow_bot grow_top grow_atom grow_arr grow_recd

private theorem adj (x : Tree m) (y : Tree n) :
    (cut e y ≤ x ↔ y ≤ grow false x) ∧ (x ≤ cut e y ↔ grow true x ≤ y) := by
  induction x using byTree generalizing y <;> cases y using splitTree <;> simp
  · rename_i a b ia ib c d
    simp [fun z => (ia z).1,fun z => (ia z).2,fun z => (ib z).1,fun z => (ib z).2]
  · rename_i d f ih r g
    constructor
    · constructor
      · intro h j u
        by_cases k : j.val < m
        · obtain ⟨v,l⟩ := h ⟨j.val,k⟩ (by simpa [more,k] using u)
          exact ⟨v,by simpa [growFields,k] using (ih _ _ _).1.mp l⟩
        · simp [more,k] at u
      · intro h i u
        obtain ⟨v,l⟩ := h (i.castLE e) (by simpa [more] using u)
        exact ⟨v,(ih i u _).1.mpr (by simpa [growFields] using l)⟩
    · constructor
      · intro h j u
        by_cases k : j.val < m
        · obtain ⟨v,l⟩ := h ⟨j.val,k⟩ u
          exact ⟨by simpa [more,k] using v,by simpa [growFields,k] using (ih _ _ _).2.mp l⟩
        · exact ⟨by simp [more,k],by simp [growFields,k]⟩
      · intro h i u
        obtain ⟨v,l⟩ := h (i.castLE e) u
        have w : d i := by simpa [more] using v
        exact ⟨w,(ih i w _).2.mpr (by simpa [growFields] using l)⟩

/-- 限られたラベルだけを残しても比較の向きは保たれる。 -/
theorem cut_mono {x y : Tree n} (h : x ≤ y) : cut e x ≤ cut e y :=
  (adj e _ _).1.mpr (tree_trans h ((adj e _ _).1.mp (tree_refl _)))

/-- 制限は最小上界を保つ。 -/
theorem cut_join (x y : Tree n) : cut e (join x y) = join (cut e x) (cut e y) := by
  have eq (z : Tree m) : cut e (join x y) ≤ z ↔ join (cut e x) (cut e y) ≤ z := by
    rw [(adj e z _).1,join_le,join_le,(adj e z x).1,(adj e z y).1]
  exact antisymm ((eq _).mpr (tree_refl _)) ((eq _).mp (tree_refl _))

/-- 制限は最大下界を保つ。 -/
theorem cut_meet (x y : Tree n) : cut e (meet x y) = meet (cut e x) (cut e y) := by
  have eq (z : Tree m) : z ≤ cut e (meet x y) ↔ z ≤ meet (cut e x) (cut e y) := by
    rw [(adj e z _).2,le_meet,le_meet,(adj e z x).2,(adj e z y).2]
  exact antisymm ((eq _).mp (tree_refl _)) ((eq _).mpr (tree_refl _))

/-- 正規化してから範囲を縮めても、小さい範囲で正規化した木と一致する。 -/
theorem cut_N {p : Polarity} (t : Ty Empty p) : cut e (N n t) = N m t := by
  induction s : sizeOf t using Nat.strongRecOn generalizing p t with
  | ind s ih =>
  cases t with
  | param x => cases x
  | arrow a b | inter a b | union a b =>
    have u := ih _ (by simp at s; omega) a rfl
    have v := ih _ (by simp at s; omega) b rfl
    simp [N,cut_join,cut_meet,u,v]
  | record r =>
    rw [N,N,cut_recd]
    apply congrArg (recd _)
    funext i h
    apply ih _ _ _ rfl
    have := lookup_lt (lookup_child h)
    simp at s
    omega
  | _ => simp [N]

include e in
/-- 大きい範囲の正規化同士の比較を任意の小さい範囲へ移す。 -/
theorem restrict_N {p q : Polarity} {x : Ty Empty p} {y : Ty Empty q}
    (h : N n x ≤ N n y) : N m x ≤ N m y := by
  simpa only [cut_N] using cut_mono e h

end StageB

/-! ## 公理監査 -/
#print axioms StageB.antisymm
#print axioms StageB.cut_bot
#print axioms StageB.cut_top
#print axioms StageB.cut_atom
#print axioms StageB.cut_arr
#print axioms StageB.cut_recd
#print axioms StageB.grow_bot
#print axioms StageB.grow_top
#print axioms StageB.grow_atom
#print axioms StageB.grow_arr
#print axioms StageB.grow_recd
#print axioms StageB.adj
#print axioms StageB.cut_mono
#print axioms StageB.cut_join
#print axioms StageB.cut_meet
#print axioms StageB.cut_N
#print axioms StageB.restrict_N
