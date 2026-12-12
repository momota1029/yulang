import Normalize

/-!
# 単純な行の木解と全表の証人

和・交差を取り出した後は、λ 行も含め両辺が単純になる。
各幅で得た木解のうち、構文中の全ラベルを覆う幅のものを選ぶ。
このとき全行を同じ代入で、受理行も全表の包含として復元できる。
-/
open Yulang.Goal StageA StageB
set_option autoImplicit false
namespace DotProbe.Lift
variable {n m : Nat} {p : Polarity} {l : List (Node n)}

/-- 両辺とも単純な行。 -/
def Basic : Bound (Fin n) → Prop
  | .subtype a b | .accepts a b => simple a = true ∧ simple b = true

/-- 隠れる欄も含めて変換後の型に和・交差は残らない。 -/
theorem simple_code (l : List (Node n)) (x : Ty (Fin n) p) :
    simple (code l x) = true := by
  induction x using Ty.rec (motive_2 := fun _ fs => simpleFields (fields l fs) = true) with
  | union | inter => simp only [code,ref]; split <;> rfl
  | arrow _ _ a b | cons _ _ _ a b => exact Bool.and_eq_true_iff.mpr ⟨a,b⟩
  | record _ a => exact a
  | _ => rfl

private theorem simple_ref (l : List (Node n)) (x : Node n) :
    simple (ref l x (p := p)) = true := by unfold ref; split <;> rfl

/-- 元の行と補助行のすべてが単純になる。 -/
theorem basic_expand (s : Scheme) : ∀ b ∈ (expand s).bounds, Basic b := by
  intro b hb
  rcases List.mem_append.mp hb with a | a
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    cases x <;> exact ⟨simple_code _ _,simple_code _ _⟩
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp a
    cases x <;> rcases List.mem_cons.mp hx with rfl | r <;>
      try rw [List.mem_singleton.mp r]
    all_goals first
      | exact ⟨simple_code _ _,simple_ref _ _⟩
      | exact ⟨simple_ref _ _,simple_code _ _⟩

private theorem simple_parts (x : Ty (Fin n) .demand) (h : simple x = true) :
    (parts x).all simple = true := by
  cases x <;> simp_all [simple,parts]

/-- 単純な行は矢印と変数の比較も含めて発行形。 -/
theorem basic_check {b : Bound (Fin n)} (h : Basic b) : (view b).check = true := by
  cases b with
  | accepts => exact Bool.and_eq_true_iff.mpr h
  | subtype a b =>
    cases a <;> try exact Bool.and_eq_true_iff.mpr h
    cases b <;> try exact Bool.and_eq_true_iff.mpr h
    have q := Bool.and_eq_true_iff.mp h.1
    exact Bool.and_eq_true_iff.mpr ⟨simple_parts _ q.1,q.2⟩

/-- 各行を閉じた後の木の不等式。 -/
def Weak (m : Nat) (σ : Assignment n) : Bound (Fin n) → Prop
  | .subtype a b | .accepts a b => N m (a.subst σ) ≤ N m (b.subst σ)

/-- 両極の対条件も木の不等式に移した解。 -/
def Model (m : Nat) (s : Scheme) (σ : Assignment s.parameters) : Prop :=
  (∀ i, N m (σ .demand i) ≤ N m (σ .producer i)) ∧ ∀ b ∈ s.bounds, Weak m σ b

/-- どちらの種類の行にも全表の包含を要求する。 -/
def Strong (σ : Assignment n) : Bound (Fin n) → Prop
  | .subtype a b | .accepts a b => Gstar (a.subst σ) (b.subst σ)

/-- すべての行を全表で満たす同じ代入が存在する。 -/
def Solved (s : Scheme) : Prop :=
  ∃ σ : Assignment s.parameters, (∀ i, Gstar (σ .demand i) (σ .producer i)) ∧
    ∀ b ∈ s.bounds, Strong σ b

/-- 各インスタンスから任意の幅の木解を得る。 -/
theorem forget {s : Scheme} (h : ∃ t, s.Instance t) (m : Nat) : ∃ σ, Model m s σ := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨σ,pairs,rows,_⟩ := (instance_iff s t).mp ht
  refine ⟨σ,fun i => pair_forget (pairs i),?_⟩
  intro b hb
  have r := rows b hb
  cases b with
  | subtype => exact sub_forget r
  | accepts => exact accept_forget r

/-- 全表の解で本体を閉じればインスタンスになる。 -/
theorem witness {s : Scheme} (h : Solved s) : ∃ t, s.Instance t := by
  obtain ⟨σ,pairs,rows⟩ := h
  refine ⟨_, (instance_iff s _).mpr ⟨σ,pairs,?_,rfl⟩⟩
  intro b hb
  have r := rows b hb
  cases b with
  | subtype => exact G_sub r
  | accepts => exact r CastTable.empty

private def edge : Bound (Fin n) → Term n × Term n
  | .subtype a b | .accepts a b => (term a, term b)

private theorem back {σ : Assignment n} {v : Val n m} (a : Agrees σ v)
    {x : Ty (Fin n) p} {q : Polarity} {y : Ty (Fin n) q}
    (h : simple x = true ∧ simple y = true)
    (fit : (term x).span ≤ m ∧ (term y).span ≤ m)
    (le : N m (x.subst σ) ≤ N m (y.subst σ)) :
    Gstar (x.subst (restore v)) (y.subst (restore v)) := by
  obtain ⟨px,sx⟩ := restored v h.1 fit.1
  obtain ⟨py,sy⟩ := restored v h.2 fit.2
  apply plain_G px py sx sy
  have r : Agrees (restore v) v := fun p i => (N_embed p (v (slot p i))).symm
  rwa [← eval_subst r h.1, ← eval_subst r h.2, eval_subst a h.1, eval_subst a h.2]

/-- 行がすべて単純なら、全幅での木解から一つの全表の解を復元できる。 -/
theorem solve {s : Scheme} (basic : ∀ b ∈ s.bounds, Basic b)
    (h : ∀ m, ∃ σ, Model m s σ) : Solved s := by
  -- この幅なら代入自身のラベル範囲に仮定を置かずに済む。
  let es := s.bounds.map edge
  let m := width es
  obtain ⟨σ,pairs,rows⟩ := h m
  let v := project m s σ
  have a : Agrees σ v := by intro p i; cases p <;> rfl
  refine ⟨restore v,fun i => embed_G _ _ (pairs i),?_⟩
  -- 単純性と幅を両辺に渡す。
  intro b hb
  have fit := covers es (edge b) (List.mem_map_of_mem hb)
  have ok := basic b hb
  have le := rows b hb
  cases b <;> exact back a ok fit le

end DotProbe.Lift
