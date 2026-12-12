import Goal.FiniteTreeSaturation
import Goal.Spec
import Goal.Apply

set_option warningAsError true


/- Transcribed from the supervisor finite-tree proof: Trees. -/
section
/-!
# 木の構成子と上下限

Stage A の木を五つの形で扱う。
レコードの子は定義域に属する証拠を受け取る。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation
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
    (bot : M Yulang.Goal.FiniteTree.Lowering.bot) (top : M Yulang.Goal.FiniteTree.Lowering.top) (atom : ∀ n, M (Yulang.Goal.FiniteTree.Lowering.atom n))
    (arr : ∀ a b, M a → M b → M (Yulang.Goal.FiniteTree.Lowering.arr a b))
    (recd : ∀ d f, (∀ i h, M (f i h)) → M (Yulang.Goal.FiniteTree.Lowering.recd d f))
    (x : Tree m) : M x := by
  induction x with
  | mk k f ih =>
    cases k with
    | bot =>
      have eq : Tree.mk .bot f = Yulang.Goal.FiniteTree.Lowering.bot := by
        unfold Yulang.Goal.FiniteTree.Lowering.bot
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact bot
    | top =>
      have eq : Tree.mk .top f = Yulang.Goal.FiniteTree.Lowering.top := by
        unfold Yulang.Goal.FiniteTree.Lowering.top
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact top
    | atom n =>
      have eq : Tree.mk (.atom n) f = Yulang.Goal.FiniteTree.Lowering.atom n := by
        unfold Yulang.Goal.FiniteTree.Lowering.atom
        congr 1
        funext p h
        cases p <;> cases h
      rw [eq]
      exact atom n
    | arr =>
      have e : Tree.mk .arr f = Yulang.Goal.FiniteTree.Lowering.arr (f .input trivial) (f .output trivial) := by
        unfold Yulang.Goal.FiniteTree.Lowering.arr
        congr 1
        funext p h
        cases p <;> first | rfl | cases h
      rw [e]
      exact arr _ _ (ih _ _) (ih _ _)
    | record d =>
      have e : Tree.mk (.record d) f = Yulang.Goal.FiniteTree.Lowering.recd d (fun i => f (.field i)) := by
        unfold Yulang.Goal.FiniteTree.Lowering.recd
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
    (bot : M Yulang.Goal.FiniteTree.Lowering.bot) (top : M Yulang.Goal.FiniteTree.Lowering.top) (atom : ∀ n, M (Yulang.Goal.FiniteTree.Lowering.atom n))
    (arr : ∀ a b, M (Yulang.Goal.FiniteTree.Lowering.arr a b)) (recd : ∀ d f, M (Yulang.Goal.FiniteTree.Lowering.recd d f))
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

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: Normal. -/
section
/-!
# 閉型と木の変換

ラベル $l$ は番号を保ち、$m$ 以上の欄を捨てる。原子番号は
int, bool, unit の順に 0, 1, 2 とし、名目族 $n$ には $n+3$ を使う。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
variable {p q : Polarity} {m : Nat}

/-- ラベルに対応する先頭欄。 -/
def lookup : RecordTy Empty p → Nat → Option (Ty Empty p)
  | .nil, _ => none
  | .cons j x xs, i => if j = i then some x else lookup xs i

/-- 先頭欄は欄列より小さい。 -/
theorem lookup_lt {r : RecordTy Empty p} {i : Nat} {t : Ty Empty p}
    (h : lookup r i = some t) : sizeOf t < sizeOf r := by
  cases r with
  | nil => simp [lookup] at h
  | cons j x xs =>
    simp only [lookup] at h
    split at h
    · cases h
      simp
      omega
    · have := lookup_lt h
      simp
      omega
termination_by sizeOf r

/-- 観測可能な欄。 -/
def dom (r : RecordTy Empty p) (i : Fin m) : Prop := (lookup r i.val).isSome

/-- 存在が判明した先頭欄の型。 -/
def child (r : RecordTy Empty p) (i : Fin m) (h : dom r i) := (lookup r i.val).get h

/-- 欄の取り出しは先頭一致を使う。 -/
theorem lookup_child {r : RecordTy Empty p} {i : Fin m} (h : dom r i) :
    lookup r i.val = some (child r i h) := (Option.some_get h).symm

/-- 正規化。和・交差は上下限に写す。 -/
noncomputable def N (m : Nat) {p : Polarity} : Ty Empty p → Tree m
  | .param x => nomatch x
  | .never => bot
  | .any => top
  | .int => atom 0
  | .bool => atom 1
  | .unit => atom 2
  | .nominal n => atom (n+3)
  | .arrow a b => arr (N m a) (N m b)
  | .union a b => join (N m a) (N m b)
  | .inter a b => meet (N m a) (N m b)
  | .record r => recd (dom r) fun i h => N m (child r i h)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  have := lookup_lt (lookup_child h)
  omega

mutual
  /-- 全ラベルを含むのに必要な番号の上界。 -/
  def spanTy {p : Polarity} : Ty Empty p → Nat
    | .arrow a b => max (spanTy a) (spanTy b)
    | .union a b => max (spanTy a) (spanTy b)
    | .inter a b => max (spanTy a) (spanTy b)
    | .record r => spanFields r
    | _ => 0
  /-- 隠れた重複欄も含めた上界。 -/
  def spanFields {p : Polarity} : RecordTy Empty p → Nat
    | .nil => 0
    | .cons i x xs => max (i+1) (max (spanTy x) (spanFields xs))
end

/-- 先頭欄のラベルと子の範囲を取り出す。 -/
theorem lookup_span {r : RecordTy Empty p} {i : Nat} {t : Ty Empty p}
    (h : lookup r i = some t) (s : spanFields r ≤ m) : i < m ∧ spanTy t ≤ m := by
  cases r with
  | nil => simp [lookup] at h
  | cons j x xs =>
    simp only [lookup] at h
    simp only [spanFields, Nat.max_le] at s
    split at h
    · cases h
      omega
    · exact lookup_span h s.2.2
termination_by sizeOf r

/-! ## 極を選んで型へ戻す -/

/-- 原子番号を各極の型に戻す。 -/
def literal (p : Polarity) : Nat → Ty Empty p
  | 0 => .int
  | 1 => .bool
  | 2 => .unit
  | n+3 => .nominal n

open Classical in
/-- 有効な添字だけを順に列挙する。 -/
noncomputable def pack (d : Fin m → Prop) (f : ∀ i, d i → Ty Empty p) :
    List (Fin m) → RecordTy Empty p
  | [] => .nil
  | i :: is => if h : d i then .cons i.val (f i h) (pack d f is) else pack d f is

/-- 木から作る型には和も交差もない。 -/
noncomputable def embed (p : Polarity) (t : Tree m) : Ty Empty p :=
  Tree.rec (motive := fun _ => ∀ q, Ty Empty q) (fun k _ ih q =>
    match k with
    | .bot => .never
    | .top => .any
    | .atom n => literal q n
    | .arr => .arrow (ih .input trivial q.flip) (ih .output trivial q)
    | .record d => .record (pack d (fun i h => ih (.field i) h q) (List.finRange m))) t p

/-- レコードの埋め戻しに使う欄列。 -/
noncomputable def fields (p : Polarity) (d : Fin m → Prop) (f : ∀ i, d i → Tree m) :=
  pack d (fun i h => embed p (f i h)) (List.finRange m)

/-- 下端を never に戻す。 -/
@[simp] theorem embed_bot : embed p (bot : Tree m) = .never := rfl
/-- 上端を any に戻す。 -/
@[simp] theorem embed_top : embed p (top : Tree m) = .any := rfl
/-- 原子番号を復号する。 -/
@[simp] theorem embed_atom (n : Nat) : embed p (atom n : Tree m) = literal p n := rfl
/-- 入力で極を反転する。 -/
@[simp] theorem embed_arr (a b : Tree m) :
    embed p (arr a b) = .arrow (embed p.flip a) (embed p b) := rfl
/-- レコードでは同じ極を保つ。 -/
@[simp] theorem embed_recd (d : Fin m → Prop) (f : ∀ i, d i → Tree m) :
    embed p (recd d f) = .record (fields p d f) := rfl

private theorem lookup_pack (d : Fin m → Prop) (f : ∀ i, d i → Ty Empty p)
    (xs : List (Fin m)) (j : Nat) (x : Ty Empty p) :
    lookup (pack d f xs) j = some x ↔
      ∃ i ∈ xs, ∃ h : d i, i.val = j ∧ f i h = x := by
  induction xs with
  | nil => simp [pack,lookup]
  | cons a xs ih =>
    rw [pack]
    split
    · rename_i ha
      rw [lookup]
      split
      · rename_i e
        constructor
        · intro eq
          cases eq
          exact ⟨a, by simp, ha, e, rfl⟩
        · rintro ⟨i,_,h,u,rfl⟩
          have : a = i := Fin.ext (e.trans u.symm)
          subst i
          rfl
      · rename_i ne
        rw [ih]
        simp only [List.mem_cons]
        grind
    · rw [ih]
      simp only [List.mem_cons]
      grind

/-- 列挙した欄の存在と値。範囲外には欄がない。 -/
theorem lookup_fields {d : Fin m → Prop} {f : ∀ i, d i → Tree m} {j : Nat} {x : Ty Empty p} :
    lookup (fields p d f) j = some x ↔ ∃ i, ∃ h : d i, i.val = j ∧ embed p (f i h) = x := by
  simp [fields,lookup_pack]

private theorem span_pack (d : Fin m → Prop) (f : ∀ i, d i → Ty Empty p)
    (h : ∀ i k, spanTy (f i k) ≤ m) (xs : List (Fin m)) : spanFields (pack d f xs) ≤ m := by
  induction xs with
  | nil => simp [pack,spanFields]
  | cons i xs ih =>
    rw [pack]
    split
    · exact Nat.max_le.mpr ⟨i.isLt, Nat.max_le.mpr ⟨h _ _,ih⟩⟩
    · exact ih

/-- 埋め戻しで範囲外のラベルは生じない。 -/
theorem span_embed (t : Tree m) : spanTy (embed p t) ≤ m := by
  induction t using byTree generalizing p with
  | bot | top => simp [spanTy]
  | atom n =>
    match n with
    | 0 | 1 | 2 | _+3 => simp [literal,spanTy]
  | arr _ _ ia ib => simp [spanTy, Nat.max_le, ia, ib]
  | recd _ _ ih =>
    rw [embed_recd,spanTy]
    exact span_pack _ _ (fun i h => ih i h) _

/-- 定義域と各欄の値が等しいレコードは等しい。 -/
theorem recd_ext {d r : Fin m → Prop} {f : ∀ i, d i → Tree m} {g : ∀ i, r i → Tree m}
    (u : ∀ i, d i ↔ r i) (v : ∀ i h k, f i h = g i k) : recd d f = recd r g := by
  have : d = r := funext fun i => propext (u i)
  subst r
  exact congrArg (recd d) (funext fun i => funext fun h => v i h h)

/-- 各極について、埋め戻した型の正規化は元の木に等しい。 -/
@[simp] theorem N_embed (p : Polarity) (t : Tree m) : N m (embed p t) = t := by
  induction t using byTree generalizing p with
  | bot | top => simp [N]
  | atom n =>
    match n with
    | 0 | 1 | 2 | _+3 => simp [literal,N]
  | arr _ _ ia ib => simp [N, ia, ib]
  | recd d f ih =>
    rw [embed_recd,N]
    apply recd_ext
    · intro i
      constructor
      · intro h
        obtain ⟨j,k,e,_⟩ := lookup_fields.mp (lookup_child h)
        exact (Fin.ext e : j = i) ▸ k
      · intro k
        have e : lookup (fields p d f) i.val = some (embed p (f i k)) :=
          lookup_fields.mpr ⟨i,k,rfl,rfl⟩
        simp [dom,e]
    · intro i h k
      have e : lookup (fields p d f) i.val = some (embed p (f i k)) :=
        lookup_fields.mpr ⟨i,k,rfl,rfl⟩
      rw [Option.some.inj ((lookup_child h).symm.trans e), ih]

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: Bridge. -/
section
/-!
# 全表での観測の包含

`Scheme.Instance` の非公開述語を展開した形で書く。引数の検査では
期待される入力だけを空表で読む。実引数の表は固定する。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
variable {p q : Polarity} {m : Nat} {c : CastTable}

/-- 一つの表で全深さ・全観測について右から左へ含む。 -/
def G (c : CastTable) (x : Ty Empty p) (y : Ty Empty q) : Prop :=
  ∀ k t, Probe.holdsAt c k y t → Probe.holdsAt c k x t

/-- 全表での包含。極の組には制限がない。 -/
def Gstar (x : Ty Empty p) (y : Ty Empty q) : Prop := ∀ c, G c x y

/-- 生産極同士なら、全表での包含から Spec の部分型が従う。 -/
theorem G_sub {a b : MonoTy} (h : Gstar a b) : Subtype a b :=
  fun C _ acc k t u => h C k t (acc k t u)

/-- Spec の対条件を Gstar で書き直す。割当てと全制約、結果の等式を保つ。 -/
theorem instance_iff (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ σ : (p : Polarity) → Fin s.parameters → Ty Empty p,
      (∀ i, Gstar (σ .demand i) (σ .producer i)) ∧
      (∀ b ∈ s.bounds, match b with
        | .subtype x y => Subtype (x.subst σ) (y.subst σ)
        | .accepts x y => Accepts CastTable.empty (x.subst σ) (y.subst σ)) ∧
      s.body.subst σ = t := Iff.rfl

/-- 自明な観測は常に通る。 -/
theorem trivial_holds (x : Ty Empty p) (k : Nat) :
    Probe.holdsAt c k x .trivial := by
  cases k <;> simp [Probe.holdsAt,Probe.step]

/-- never は全観測を通す。 -/
theorem never_holds (k : Nat) (t : Probe) :
    Probe.holdsAt c k (.never : Ty Empty p) t := by
  cases k <;> cases t <;> simp [Probe.holdsAt,Probe.step]

/-- any は自明な観測だけを要求する。 -/
theorem G_any (x : Ty Empty p) : G c x (.any : Ty Empty q) := by
  intro k t h
  cases t
  · exact trivial_holds _ _
  all_goals cases k <;> cases h

private theorem step_field (f : {p : Polarity} → MonoTy → Ty Empty p → Prop)
    (r : RecordTy Empty p) (i : Nat) (t : Probe) :
    Probe.step c f (.record r) (.field i t) ↔
      ∃ x, lookup r i = some x ∧ Probe.step c f x t := by
  induction n : sizeOf r using Nat.strongRecOn generalizing r with
  | ind n ih =>
  cases r with
  | nil => change False ↔ _; simp [lookup]
  | cons j x xs =>
    change (if j = i then Probe.step c f x t else
      Probe.step c f (.record xs) (.field i t)) ↔ _
    by_cases h : j = i
    · simp [lookup,h]
    · simp only [lookup, ite_eq_right h]
      exact ih _ (by subst n; simp; omega) xs rfl

/-- 欄観測は先頭欄の存在と、その子の同じ深さでの観測に等しい。 -/
theorem holds_field {r : RecordTy Empty p} {i k : Nat} {t : Probe} :
    Probe.holdsAt c k (.record r) (.field i t) ↔
      ∃ x, lookup r i = some x ∧ Probe.holdsAt c k x t := by
  cases k <;> simp only [Probe.holdsAt,step_field]

/-- レコードの幅と深さの条件は表ごとの包含を与える。 -/
theorem G_record {r : RecordTy Empty p} {s : RecordTy Empty q}
    (h : ∀ i y, lookup s i = some y → ∃ x, lookup r i = some x ∧ G c x y) :
    G c (.record r) (.record s) := by
  intro k t u
  cases t with
  | trivial => exact trivial_holds _ _
  | records => cases k <;> exact True.intro
  | field i t =>
    obtain ⟨y,e,v⟩ := holds_field.mp u
    obtain ⟨x,w,l⟩ := h i y e
    exact holds_field.mpr ⟨x,w,l k t v⟩
  | _ => cases k <;> cases u

/-- 入力で空表の包含を逆向きに使い、出力で元の表の包含を使う。 -/
theorem G_arrow {u : Ty Empty p.flip} {a : Ty Empty q.flip}
    {v : Ty Empty p} {b : Ty Empty q}
    (dom : G CastTable.empty a u) (cod : G c v b) :
    G c (.arrow u v) (.arrow a b) := by
  intro k t h
  cases t with
  | trivial => exact trivial_holds _ _
  | call arg result =>
    cases k with
    | zero => exact ⟨True.intro, cod 0 result h.2⟩
    | succ k => exact ⟨fun t ht => h.1 t (dom k t ht), cod (k+1) result h.2⟩
  | _ => cases k <;> cases h

private theorem G_atom (n : Nat) : G c (literal p n) (literal q n) := by
  intro k t h
  match n with
  | 0 | 1 | 2 | _+3 => cases k <;> cases t <;> exact h


/-- 木の比較から、任意の二極で全表の包含を得る。 -/
theorem embed_G {a b : Tree m} (p q : Polarity) (h : a ≤ b) :
    Gstar (embed p a) (embed q b) := by
  change Tree.Le a b at h
  induction h generalizing p q with
  | bot => exact fun _ k t _ => never_holds k t
  | top => exact fun _ => G_any _
  | @step h k f g s _hn _hp neg pos =>
    have e := s.tag
    cases h <;> cases k <;> simp [Yulang.Goal.FiniteTree.Saturation.Head.tag] at e
    · exact fun _ n t _ => never_holds n t
    · exact fun _ => G_any _
    · subst_vars
      exact fun _ => G_atom _
    · intro C
      exact G_arrow (neg trivial trivial q.flip p.flip CastTable.empty)
        (pos .output (by simp) trivial trivial p q C)
    · rename_i d r
      intro C
      -- 右に実在する欄だけが必要で、幅条件が左の証拠を与える。
      change G C (.record (fields p d (fun i => f (.field i))))
        (.record (fields q r (fun i => g (.field i))))
      apply G_record
      intro j y hy
      obtain ⟨i,u,rfl,rfl⟩ := lookup_fields.mp hy
      have v := s.width (.field i) u
      exact ⟨_,lookup_fields.mpr ⟨i,v,rfl,rfl⟩,pos (.field i) (by simp) v u p q C⟩

/-! ## 空表での分解 -/

/-- 生産側の和には両枝の保証が必要。 -/
theorem G_union {x y : MonoTy} {z : Ty Empty q} :
    G c (.union x y) z ↔ G c x z ∧ G c y z := by
  have e (k : Nat) (t : Probe) : Probe.holdsAt c k (.union x y) t ↔
      Probe.holdsAt c k x t ∧ Probe.holdsAt c k y t := by
    cases k <;> cases t <;> simp [Probe.holdsAt,Probe.step]
  exact ⟨fun h => ⟨fun k t u => ((e k t).mp (h k t u)).1,
      fun k t u => ((e k t).mp (h k t u)).2⟩,
    fun h k t u => (e k t).mpr ⟨h.1 k t u,h.2 k t u⟩⟩

/-- 要求側の交差には両枝の保証が必要。 -/
theorem G_inter {x : Ty Empty p} {y z : Demand} :
    G c x (.inter y z) ↔ G c x y ∧ G c x z := by
  have e (k : Nat) (t : Probe) : Probe.holdsAt c k (.inter y z) t ↔
      Probe.holdsAt c k y t ∨ Probe.holdsAt c k z t := by
    cases k <;> cases t <;> simp [Probe.holdsAt,Probe.step]
  exact ⟨fun h => ⟨fun k t u => h k t ((e k t).mpr (.inl u)),
      fun k t u => h k t ((e k t).mpr (.inr u))⟩,
    fun h k t u => ((e k t).mp u).elim (h.1 k t) (h.2 k t)⟩

/-- 空表なら、入力は実引数そのもの、結果は never を用いて取り出せる。 -/
theorem G_arrow0 {u b : Demand} {a v : MonoTy} :
    G CastTable.empty (.arrow u v : MonoTy) (.arrow a b : Demand) ↔
    G CastTable.empty a u ∧ G CastTable.empty v b := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => G_arrow h.1 h.2⟩
  · intro k t ht
    have call := h (k+1) (.call a .trivial) ⟨fun _ x => x, trivial_holds (c := CastTable.empty) b (k+1)⟩
    exact call.1 t ht
  · intro k t ht
    cases k with
    | zero => exact (h 0 (.call .never t) ⟨True.intro,ht⟩).2
    | succ n => exact (h (n+1) (.call .never t) ⟨fun u _ => never_holds n u,ht⟩).2

/-- 同名欄を trivial で探してから、任意の深さの観測を移す。 -/
theorem G_record_iff {r : RecordTy Empty p} {s : RecordTy Empty q} :
    G c (.record r) (.record s) ↔
      ∀ i y, lookup s i = some y → ∃ x, lookup r i = some x ∧ G c x y := by
  refine ⟨fun h i y e => ?_, G_record⟩
  obtain ⟨x,u,_⟩ := holds_field.mp (h 0 (.field i .trivial)
    (holds_field.mpr ⟨y,e,trivial_holds _ _⟩))
  refine ⟨x,u, fun k t v => ?_⟩
  obtain ⟨z,w,hz⟩ := holds_field.mp (h k (.field i t) (holds_field.mpr ⟨y,e,v⟩))
  cases u.symm.trans w
  exact hz

/-! ## 和が右にあるときの反例 -/

/-- int から bool への直接変換だけを許す。 -/
def onlyIB : CastTable := fun a b => a = .int ∧ b = .bool

/-- 右辺に和を許すと、木の比較が成り立っても全表の部分型は従わない。 -/
theorem union_counterexample (m : Nat) :
    N m (.any : MonoTy) ≤ N m (.union .int .bool) ∧
    ¬ Subtype .any (.union .int .bool) := by
  constructor
  · rw [N,N,N,N]
    have h := join_le.mp (tree_refl (join (atom 0 : Tree m) (atom 1)))
    generalize join (atom 0 : Tree m) (atom 1) = t at *
    cases t using splitTree <;> simp_all
    omega
  · intro h
    have ok : Accepts onlyIB (.union .int .bool) .bool := by
      intro k t u
      cases k <;> cases t <;> simp_all [Probe.holdsAt,Probe.step,CastTable.empty,onlyIB]
    have bad := h onlyIB .bool ok 0 .bool (Or.inl rfl)
    cases bad

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: Plain. -/
section
/-!
# 和と交差のない部分の復元

埋め戻した木と同じ構造を持つ型でも、欄の順番と重複は異なり得る。
全表の観測を双方向に移せることを先頭欄だけで示す。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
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

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: Restrict. -/
section
/-!
# ラベル範囲を縮める

存在証人が入力にないラベルを含んでも、小さい範囲に制限できるようにする。
制限の左右の随伴を構成すれば、和・交差の普遍性をそのまま移せる。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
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

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: StageB. -/
section
/-!
# 空表での必要十分条件と忘却

二つの型の大きさの和で帰納する。レコードの比較で、右辺に要求された
すべてのラベルを有限範囲内に戻すときに上界の仮定を使う。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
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

end Yulang.Goal.FiniteTree.Lowering

/-! ## 公理監査 -/
end


/- Transcribed from the supervisor finite-tree proof: Lower. -/
section
/-!
# 発行形と木の不等式

スロットは極ごとに別の変数を持つ。補助変数には行の位置を使う。
ラベル範囲は代入前の不等式全体から求める。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
variable {n m : Nat} {p : Polarity}

/-- スロットの二極と λ 行の入力は互いに異なる名前を持つ。 -/
inductive Key (n : Nat) where
  | d (i : Fin n)
  | p (i : Fin n)
  | aux (row : Nat)
  deriving DecidableEq

/-- 出現位置の極に従い変数を選ぶ。 -/
def slot : Polarity → Fin n → Key n
  | .producer => .p
  | .demand => .d

mutual
  /-- 和・交差のない木式。 -/
  inductive Term (n : Nat) where
    | var (x : Key n)
    | bot | top | atom (id : Nat)
    | arr (a b : Term n)
    | record (fs : Spine n)
    deriving DecidableEq
  /-- 木式の欄を元の順序で保持する。 -/
  inductive Spine (n : Nat) where
    | nil
    | cons (label : Nat) (t : Term n) (rest : Spine n)
    deriving DecidableEq
end

/-- 同名欄の先頭を選ぶ。 -/
def Spine.pick : Spine n → Nat → Option (Term n)
  | .nil, _ => none
  | .cons l t ts, i => if l = i then some t else ts.pick i

/-- 先頭欄は真部分式。 -/
theorem Spine.smaller {fs : Spine n} {l : Nat} {t : Term n} (h : fs.pick l = some t) :
    sizeOf t < sizeOf fs := by
  cases fs with
  | nil => simp [pick] at h
  | cons i x xs =>
    simp only [pick] at h
    split at h
    · cases h
      simp; omega
    · have := smaller h
      simp; omega
termination_by sizeOf fs

/-- 行全体で共有する木の割当て。 -/
abbrev Val (n m : Nat) := Key n → Tree m

/-- 変数を代入し、レコードを先頭欄による有限写像に直す。 -/
def Term.eval (v : Val n m) : Term n → Tree m
  | .var x => v x
  | .bot => Yulang.Goal.FiniteTree.Lowering.bot
  | .top => Yulang.Goal.FiniteTree.Lowering.top
  | .atom i => Yulang.Goal.FiniteTree.Lowering.atom i
  | .arr a b => Yulang.Goal.FiniteTree.Lowering.arr (a.eval v) (b.eval v)
  | .record fs => recd (fun i => (fs.pick i.val).isSome) fun i h =>
      ((fs.pick i.val).get h).eval v
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  have := Spine.smaller (Option.some_get h).symm
  omega

mutual
  /-- ラベル番号を変えずに木式を収める範囲。 -/
  def Term.span : Term n → Nat
    | .arr a b => max a.span b.span
    | .record fs => fs.span
    | _ => 0
  /-- 重複欄も含む範囲。 -/
  def Spine.span : Spine n → Nat
    | .nil => 0
    | .cons i t ts => max (i+1) (max t.span ts.span)
end

/-- 木の不等式列。 -/
abbrev Rows (n : Nat) := List (Term n × Term n)

/-- 全辺の両端を収める最小範囲。 -/
def width : Rows n → Nat
  | [] => 0
  | (x,y) :: es => max (max x.span y.span) (width es)

/-- 元の全不等式を同時に満たす。 -/
def Holds (v : Val n m) (es : Rows n) : Prop :=
  ∀ e ∈ es, e.1.eval v ≤ e.2.eval v

/-- 入力の全ラベルを残す有限木解の存在。 -/
def TreeSat (es : Rows n) : Prop := ∃ v : Val n (width es), Holds v es

/-! ## 開型の判定と翻訳 -/

mutual
  /-- 隠れた欄を含め、開型のどこにも和・交差がない。 -/
  def simple {p : Polarity} : Ty (Fin n) p → Bool
    | .union _ _ | .inter _ _ => false
    | .arrow a b => simple a && simple b
    | .record fs => simpleFields fs
    | _ => true
  /-- 全欄に同じ制限を課す。 -/
  def simpleFields {p : Polarity} : RecordTy (Fin n) p → Bool
    | .nil => true
    | .cons _ t ts => simple t && simpleFields ts
end

mutual
  /-- 単純な開型を木式に移す。形の検査で除く枝には下端を返す。 -/
  def term {p : Polarity} : Ty (Fin n) p → Term n
    | .param i => .var (slot p i)
    | .never => .bot
    | .any => .top
    | .int => .atom 0
    | .bool => .atom 1
    | .unit => .atom 2
    | .nominal i => .atom (i+3)
    | .arrow a b => .arr (term a) (term b)
    | .record fs => .record (spine fs)
    | .union _ _ | .inter _ _ => .bot
  /-- 順序と重複を保って全欄を移す。 -/
  def spine {p : Polarity} : RecordTy (Fin n) p → Spine n
    | .nil => .nil
    | .cons i t ts => .cons i (term t) (spine ts)
end

/-- 入力の最外の交差だけを結合順によらず開き、any を落とす。 -/
def parts : Ty (Fin n) .demand → List (Ty (Fin n) .demand)
  | .inter x y => parts x ++ parts y
  | .any => []
  | x => [x]

/-- 行を場合分けし、結果スロットへの矢印を区別する。 -/
inductive Row (n : Nat) where
  | sub (a b : Ty (Fin n) .producer)
  | acc (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand)
  | lam (u : Ty (Fin n) .demand) (b : Ty (Fin n) .producer) (z : Fin n)

/-- 単独の入力でも結果スロットへの矢印は同じ扱い。 -/
def view : Bound (Fin n) → Row n
  | .subtype (.arrow u b) (.param z) => .lam u b z
  | .subtype a b => .sub a b
  | .accepts a b => .acc a b

/-- λ 行では交差を開いた各項が単純であればよい。 -/
def Row.check : Row n → Bool
  | .sub a b => simple a && simple b
  | .acc a b => simple a && simple b
  | .lam u b _ => (parts u).all simple && simple b

/-- 全行が発行形。存在判定では結果の型式自体には制限を課さない。 -/
def EmittedShape (s : Scheme) : Prop := s.bounds.all (fun b => (view b).check) = true

instance (s : Scheme) : Decidable (EmittedShape s) := by unfold EmittedShape; infer_instance

/-- λ 行には行番号を持つ補助変数をちょうど一つ導入する。 -/
def Row.edges (k : Nat) : Row n → Rows n
  | .sub a b => [(term a, term b)]
  | .acc a b => [(term a, term b)]
  | .lam u b z => (.arr (.var (.aux k)) (term b), .var (.p z)) ::
      (parts u).map fun x => (.var (.aux k), term x)

/-- 未使用のスロットも含め、対条件と全行を一つの問題にする。 -/
def lower (s : Scheme) : Rows s.parameters :=
  ((List.finRange s.parameters).map fun i => (.var (.d i), .var (.p i))) ++
  (List.finRange s.bounds.length).flatMap fun k => (view s.bounds[k]).edges k.val

end Yulang.Goal.FiniteTree.Lowering
end


/- Transcribed from the supervisor finite-tree proof: Reduce. -/
section
/-!
# 同じ代入で全行を解く

任意の解から木へ移すときは、解だけに現れる欄を落とせる。
逆向きには入力のラベル範囲で埋め戻し、単純性と範囲を同時に使う。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
variable {n m : Nat} {p : Polarity}

/-- Spec が要求する両極の代入。 -/
abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

/-- 木の割当てのうちスロットだけを、各極で埋め戻す。 -/
noncomputable def restore (v : Val n m) : Assignment n := fun p i => embed p (v (slot p i))

/-- 両極のスロットが正規化後に一致する。補助変数は自由。 -/
def Agrees (σ : Assignment n) (v : Val n m) := ∀ p i, v (slot p i) = N m (σ p i)

private theorem agrees_restore (v : Val n m) : Agrees (restore v) v :=
  fun p i => (N_embed p (v (slot p i))).symm

mutual
  /-- 単純な開型では代入してから正規化しても木式を評価しても同じ。 -/
  theorem eval_subst {σ : Assignment n} {v : Val n m} (a : Agrees σ v)
      {p : Polarity} {x : Ty (Fin n) p} (h : simple x = true) :
      (term x).eval v = N m (x.subst σ) := by
    cases x with
    | param i => simpa only [term, Term.eval, Ty.subst] using a p i
    | union | inter => cases h
    | arrow u b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      simp only [term, Term.eval, Ty.subst, N, eval_subst a l, eval_subst a r]
    | record fs =>
      rw [term, Term.eval, Ty.subst, N]
      apply recd_ext
      · intro i
        have e := congrArg Option.isSome (eval_fields a (fs := fs) h i.val)
        simpa [dom] using e
      · intro i u w
        have e := eval_fields a (fs := fs) h i.val
        rw [← Option.some_get u, lookup_child w] at e
        exact Option.some.inj e
    | _ => simp only [term, Term.eval, Ty.subst, N]
  /-- 欄の比較には同じラベルの最初の一致だけを使う。 -/
  theorem eval_fields {σ : Assignment n} {v : Val n m} (a : Agrees σ v)
      {p : Polarity} {fs : RecordTy (Fin n) p} (h : simpleFields fs = true) (i : Nat) :
      ((spine fs).pick i).map (Term.eval v) =
        (lookup (fs.subst σ) i).map (N m) := by
    cases fs with
    | nil => rfl
    | cons l x xs =>
      obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
      simp only [spine, Spine.pick, RecordTy.subst, lookup]
      split
      · exact congrArg some (eval_subst a u)
      · exact eval_fields a w i
end

mutual
  /-- 埋め戻した変数は和・交差も範囲外の欄も導入しない。 -/
  theorem restored (v : Val n m) {p : Polarity} {x : Ty (Fin n) p}
      (h : simple x = true) (s : (term x).span ≤ m) :
      Plain (x.subst (restore v)) ∧ spanTy (x.subst (restore v)) ≤ m := by
    cases x with
    | param => exact ⟨plain_embed _, span_embed _⟩
    | union | inter => cases h
    | arrow u b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      simp only [term, Term.span, Nat.max_le] at s
      obtain ⟨a,c⟩ := restored v l s.1
      obtain ⟨d,e⟩ := restored v r s.2
      exact ⟨⟨a,d⟩,Nat.max_le.mpr ⟨c,e⟩⟩
    | record fs => exact restored_fields v (fs := fs) h s
    | _ => simp [Ty.subst, Plain, spanTy]
  /-- 重複欄にも復元の仮定を渡す。 -/
  theorem restored_fields (v : Val n m) {p : Polarity} {fs : RecordTy (Fin n) p}
      (h : simpleFields fs = true) (s : (spine fs).span ≤ m) :
      PlainFields (fs.subst (restore v)) ∧ spanFields (fs.subst (restore v)) ≤ m := by
    cases fs with
    | nil => exact ⟨trivial,Nat.zero_le _⟩
    | cons l x xs =>
      obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
      simp only [spine, Spine.span, Nat.max_le] at s
      obtain ⟨a,c⟩ := restored v u s.2.1
      obtain ⟨d,e⟩ := restored_fields v w s.2.2
      exact ⟨⟨a,d⟩,Nat.max_le.mpr ⟨s.1,Nat.max_le.mpr ⟨c,e⟩⟩⟩
end

/-! ## 入力の交差列

右結合に限らず各枝で下限を取り、逆向きには同じ括弧のまま
空表の観測を合成する。
-/
private theorem below_parts (σ : Assignment n) (u : Ty (Fin n) .demand) :
    ∀ x ∈ parts u, N m (u.subst σ) ≤ N m (x.subst σ) := by
  cases u with
  | inter a b =>
    rw [parts, Ty.subst, N]
    have le := le_meet.mp (tree_refl (meet (N m (a.subst σ)) (N m (b.subst σ))))
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact tree_trans le.1 (below_parts σ a x h)
    · exact tree_trans le.2 (below_parts σ b x h)
  | any => simp [parts]
  | _ => simp only [parts,List.forall_mem_singleton]; exact tree_refl _
termination_by sizeOf u

private theorem combine_parts (σ : Assignment n) (d : Demand) (u : Ty (Fin n) .demand)
    (h : ∀ x ∈ parts u, G CastTable.empty d (x.subst σ)) :
    G CastTable.empty d (u.subst σ) := by
  cases u with
  | inter a b =>
    rw [parts] at h
    apply G_inter.mpr
    exact ⟨combine_parts σ d a fun x k => h x (List.mem_append_left _ k),
      combine_parts σ d b fun x k => h x (List.mem_append_right _ k)⟩
  | any => exact G_any _
  | _ => simp only [parts,List.forall_mem_singleton] at h; exact h
termination_by sizeOf u

/-- 行に対応する Spec の条件。 -/
def Row.Valid (σ : Assignment n) : Row n → Prop
  | .sub a b => Subtype (a.subst σ) (b.subst σ)
  | .acc a b => Accepts CastTable.empty (a.subst σ) (b.subst σ)
  | .lam u b z => Subtype (.arrow (u.subst σ) (b.subst σ)) (σ .producer z)

/-- 元の解から補助木を取る。普通の行の番号は参照されない。 -/
noncomputable def Row.extra (m : Nat) (σ : Assignment n) : Row n → Tree m
  | .lam u _ _ => N m (u.subst σ)
  | _ => bot

/-- 任意の解から、ラベルを制限して各行の不等式を取り出す。 -/
theorem Row.forget {σ : Assignment n} {v : Val n m} {r : Row n} {k : Nat}
    (a : Agrees σ v) (e : v (.aux k) = r.extra m σ)
    (h : r.check = true) (valid : r.Valid σ) : Holds v (r.edges k) := by
  cases r with
  | sub x y =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    simp only [edges,Holds,List.forall_mem_singleton, eval_subst a l, eval_subst a t]
    exact sub_forget valid
  | acc x y =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    simp only [edges,Holds,List.forall_mem_singleton, eval_subst a l, eval_subst a t]
    exact accept_forget valid
  | lam u b z =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    have le := sub_forget (m := m) (P := .arrow (u.subst σ) (b.subst σ))
      (Q := σ .producer z) valid
    have az : v (.p z) = N m (σ .producer z) := a .producer z
    simp only [edges,Holds,List.forall_mem_cons,List.forall_mem_map,
      Term.eval, e, extra, eval_subst a t, az]
    constructor
    · rw [N.eq_def] at le
      exact le
    · intro x hx
      rw [eval_subst a (List.all_eq_true.mp l x hx)]
      exact below_parts σ u x hx

/-- 両端の全ラベルが範囲内にある。 -/
def Fits (m : Nat) (es : Rows n) := ∀ e ∈ es, e.1.span ≤ m ∧ e.2.span ≤ m

/-- 単純な行は全表または空表に戻し、λ 行は入力だけ空表で合成する。 -/
theorem Row.recover {v : Val n m} {r : Row n} {k : Nat}
    (h : r.check = true) (s : Fits m (r.edges k)) (ok : Holds v (r.edges k)) :
    r.Valid (restore v) := by
  have a := agrees_restore v
  cases r with
  | sub x y =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    simp only [edges,Holds,Fits,List.forall_mem_singleton, eval_subst a l, eval_subst a t] at s ok
    obtain ⟨px,sx⟩ := restored v l s.1
    obtain ⟨py,sy⟩ := restored v t s.2
    exact G_sub (plain_G px py sx sy ok)
  | acc x y =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    simp only [edges,Holds,Fits,List.forall_mem_singleton, eval_subst a l, eval_subst a t] at s ok
    exact (accept0 (restored v l s.1).2 (restored v t s.2).2).mpr ok
  | lam u b z =>
    obtain ⟨l,t⟩ := Bool.and_eq_true_iff.mp h
    simp only [edges,Holds,Fits,List.forall_mem_cons,List.forall_mem_map,
      Term.eval,Term.span,Nat.max_le,eval_subst a t] at s ok
    -- 各上界を空表の保証に戻し、元の入力の交差をそのまま復元する。
    have gu : G CastTable.empty (embed .demand (v (.aux k))) (u.subst (restore v)) := by
      apply combine_parts
      intro x hx
      have sx := List.all_eq_true.mp l x hx
      obtain ⟨px,bx⟩ := restored v sx (s.2 x hx).2
      have le := ok.2 x hx
      rw [eval_subst a sx] at le
      exact G_trans (embed_G .demand .demand le) (plain_round px bx).2 _
    -- 矢印出力の全表の保証と、結果スロットへの辺を合成する。
    obtain ⟨pb,sb⟩ := restored v t s.1.1.2
    apply G_sub
    apply G_trans _ (embed_G .producer .producer ok.1)
    rw [embed_arr]
    exact fun c => G_arrow gu ((plain_round pb sb).1 c)

/-! ## スロットと全行の共有 -/

/-- 分類の前後で Spec の行の意味は同じ。 -/
theorem view_valid (σ : Assignment n) (b : Bound (Fin n)) :
    (view b).Valid σ ↔ match b with
      | .subtype x y => Subtype (x.subst σ) (y.subst σ)
      | .accepts x y => Accepts CastTable.empty (x.subst σ) (y.subst σ) := by
  cases b with
  | accepts => rfl
  | subtype x y =>
    cases x <;> try rfl
    cases y <;> rfl

/-- 各辺の両端は、隠れた欄を含めて計算したラベル範囲に収まる。 -/
theorem covers (es : Rows n) : Fits (width es) es := by
  induction es with
  | nil => simp [Fits]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    rw [width]
    intro f hf
    rcases List.mem_cons.mp hf with rfl | k
    · simp only; omega
    · have := ih f k
      omega

private theorem holds_lower (s : Scheme) (v : Val s.parameters m) :
    Holds v (lower s) ↔
      (∀ i, v (.d i) ≤ v (.p i)) ∧
      ∀ k : Fin s.bounds.length, Holds v ((view s.bounds[k]).edges k.val) := by
  simp only [Holds,lower,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_flatMap,Term.eval,List.mem_finRange,true_implies]

private theorem fits_row (s : Scheme) (k : Fin s.bounds.length) :
    Fits (width (lower s)) ((view s.bounds[k]).edges k.val) := by
  intro e he
  exact covers (lower s) e (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨k,by simp,he⟩))

/-- スロットを正規化し、補助木は行番号から一意に取り出す。 -/
noncomputable def project (m : Nat) (s : Scheme) (σ : Assignment s.parameters) :
    Val s.parameters m
  | .p i => N m (σ .producer i)
  | .d i => N m (σ .demand i)
  | .aux k => if h : k < s.bounds.length then (view s.bounds[k]).extra m σ else bot

/-- 発行形の全行に共通の木解があることと、Spec のインスタンスの存在は同値。 -/
theorem reduce_exact {s : Scheme} (shape : EmittedShape s) :
    TreeSat (lower s) ↔ ∃ t, s.Instance t := by
  have check := List.all_eq_true.mp shape
  constructor
  -- 同じ代入で本体を評価し、未使用スロットも含む全表の対条件を戻す。
  · rintro ⟨v,ok⟩
    obtain ⟨pairs,rows⟩ := (holds_lower s v).mp ok
    refine ⟨_, (instance_iff s _).mpr ⟨restore v,fun i => embed_G _ _ (pairs i),?_,rfl⟩⟩
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hb
    let k : Fin s.bounds.length := ⟨i,hi⟩
    have vr := (view_valid _ _).mp (Row.recover (check _ hb) (fits_row s k) (rows k))
    cases e : s.bounds[i] <;> rw [e] at vr <;> exact vr
  -- 任意の証人を入力のラベル範囲に制限する。結果型は存在判定には使わない。
  · rintro ⟨t,ht⟩
    obtain ⟨σ,pairs,rows,_⟩ := (instance_iff s t).mp ht
    let v := project (width (lower s)) s σ
    have a : Agrees σ v := by intro p i; cases p <;> rfl
    refine ⟨v,(holds_lower s v).mpr ⟨fun i => pair_forget (pairs i),?_⟩⟩
    intro k
    have hb := List.getElem_mem (l := s.bounds) k.isLt
    have vr : (view s.bounds[k]).Valid σ := by
      have h := rows _ hb
      apply (view_valid σ _).mpr
      cases e : s.bounds[k.val] <;> rw [e] at h <;> exact h
    apply Row.forget a _ (check _ hb) vr
    simp [v,project,k.isLt]

end Yulang.Goal.FiniteTree.Lowering
end


/- Transcribed from the supervisor finite-tree proof: Flatten. -/
section
/-!
# 木式から平坦グラフへ

両端の全部分式を集め、構文的に等しいものには同じ番号を付ける。
固定節点の等式を一段ずつ使えば、グラフの解は必ず変数の解釈から
各部分式を評価した値になる。
-/
namespace Yulang.Goal.FiniteTree.Lowering
open Yulang.Goal.FiniteTree.Saturation Yulang.Goal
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
def treeDecide (es : Rows n) := Yulang.Goal.FiniteTree.Saturation.decide (flatten es)

/-- 木式の判定成功と全不等式の有限木解の存在は同値。 -/
theorem treeDecide_iff (es : Rows n) : treeDecide es = true ↔ TreeSat es := by
  rw [treeDecide,Yulang.Goal.FiniteTree.Saturation.decide_iff,flatten_iff]
  rfl

/-- 発行形以外では false を返す。 -/
def decideScheme (s : Scheme) : Bool :=
  if EmittedShape s then treeDecide (lower s) else false

/-- 発行形であれば、判定成功と Spec のインスタンスの存在が同値。 -/
theorem decideScheme_iff {s : Scheme} (h : EmittedShape s) :
    decideScheme s = true ↔ ∃ t, s.Instance t := by
  rw [decideScheme,ite_eq_left h,treeDecide_iff,reduce_exact h]

end Yulang.Goal.FiniteTree.Lowering
end


/- Transcribed from the supervisor finite-tree proof: Normalize. -/
section
/-!
# 行の任意の深さに現れる和と交差を取り出す

同じ構文の節点は最初の出現の番号を共有する。和は生産極で上から、
交差は要求極で下から押さえる。矢印の入力で極が反転する。
-/
open Yulang.Goal Yulang.Goal.FiniteTree.Lowering
set_option autoImplicit false
namespace Yulang.Goal.FiniteTree
variable {n : Nat}

/-- 部分型行の右辺だけに単純性を要求する。 -/
def eligible (s : Scheme) : Bool :=
  s.bounds.all fun
    | .subtype _ y => simple y
    | .accepts _ _ => true

namespace Lift
deriving instance DecidableEq for Ty, RecordTy

/-- 番号を振る二項演算。 -/
inductive Node (n : Nat) where
  | sup (x y : Ty (Fin n) .producer)
  | inf (x y : Ty (Fin n) .demand)
  deriving DecidableEq

mutual
  /-- 両極をたどり、置換する節点を集める。 -/
  def nodes {p : Polarity} : Ty (Fin n) p → List (Node n)
    | .union a b => .sup a b :: (nodes a ++ nodes b)
    | .inter a b => .inf a b :: (nodes a ++ nodes b)
    | .arrow a b => nodes a ++ nodes b
    | .record fs => fieldNodes fs
    | _ => []
  /-- 隠れる欄も列挙する。 -/
  def fieldNodes {p : Polarity} : RecordTy (Fin n) p → List (Node n)
    | .nil => []
    | .cons _ t ts => nodes t ++ fieldNodes ts
end

/-- 行の両辺に現れる節点。 -/
def rowNodes : Bound (Fin n) → List (Node n)
  | .subtype x y | .accepts x y => nodes x ++ nodes y

/-- 元の番号の後ろに新しい番号を確保する。 -/
abbrev Name (l : List (Node n)) := Fin (n + l.length)

/-- 未収録時は any。全行から作ったリストではこの枝を通らない。 -/
def ref (l : List (Node n)) (x : Node n) {p : Polarity} : Ty (Name l) p :=
  if h : l.idxOf x < l.length then .param (Fin.natAdd n ⟨_,h⟩) else .any

mutual
  /-- 節点をその出現極の変数に置き換える。 -/
  def code (l : List (Node n)) {p : Polarity} : Ty (Fin n) p → Ty (Name l) p
    | .param i => .param (i.castAdd l.length)
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .nominal i => .nominal i
    | .union a b => ref l (.sup a b)
    | .inter a b => ref l (.inf a b)
    | .arrow a b => .arrow (code l a) (code l b)
    | .record fs => .record (fields l fs)
  /-- 欄の順序と重複を保つ。 -/
  def fields (l : List (Node n)) {p : Polarity} : RecordTy (Fin n) p → RecordTy (Name l) p
    | .nil => .nil
    | .cons i t ts => .cons i (code l t) (fields l ts)
end

/-- 新しい変数の生産極を両枝の上界または下界にする。 -/
def links (l : List (Node n)) : Node n → List (Bound (Name l))
  | .sup a b => [.subtype (code l a) (ref l (.sup a b)), .subtype (code l b) (ref l (.sup a b))]
  | .inf a b => [.accepts (ref l (.inf a b)) (code l a), .accepts (ref l (.inf a b)) (code l b)]

/-- 元の比較の種類を保つ。 -/
def row (l : List (Node n)) : Bound (Fin n) → Bound (Name l)
  | .subtype x y => .subtype (code l x) (code l y)
  | .accepts x y => .accepts (code l x) (code l y)

/-- 行を変換して補助行を追加し、本体には元の番号だけを使う。 -/
def expand (s : Scheme) : Scheme :=
  let l := s.bounds.flatMap rowNodes
  ⟨s.parameters + l.length, s.bounds.map (row l) ++ l.flatMap (links l),
    s.body.subst (fun _ i => .param (i.castAdd l.length))⟩

end Lift

/-- 発行形はそのまま使い、外れるときは行全体を変換する。 -/
def normalize (s : Scheme) : Scheme :=
  if EmittedShape s then s else Lift.expand s

/-- 部分型行の右辺が単純なスキームの非空性判定。 -/
def totalDecision (s : Scheme) : Bool := decideScheme (normalize s)

end Yulang.Goal.FiniteTree
end


/- Transcribed from the supervisor finite-tree proof: Sound. -/
section
/-!
# 単純な行の木解と全表の証人

和・交差を取り出した後は、λ 行も含め両辺が単純になる。
各幅で得た木解のうち、構文中の全ラベルを覆う幅のものを選ぶ。
このとき全行を同じ代入で、受理行も全表の包含として復元できる。
-/
open Yulang.Goal Yulang.Goal.FiniteTree.Saturation Yulang.Goal.FiniteTree.Lowering
set_option autoImplicit false
namespace Yulang.Goal.FiniteTree.Lift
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

end Yulang.Goal.FiniteTree.Lift
end


/- Transcribed from the supervisor finite-tree proof: Forward. -/
section
/-!
# 元の証人を新しい番号まで拡張する

幅 $m$ は任意。新しい番号の両極には同じ木の埋め戻しを置く。
この選択で和は上限、交差は下限に一致する。
-/
open Yulang.Goal Yulang.Goal.FiniteTree.Saturation Yulang.Goal.FiniteTree.Lowering
set_option autoImplicit false
namespace Yulang.Goal.FiniteTree.Lift
variable {n m : Nat} {p : Polarity} {l : List (Node n)}

private noncomputable def value (m : Nat) (σ : Assignment n) : Node n → Tree m
  | .sup a b => join (N m (a.subst σ)) (N m (b.subst σ))
  | .inf a b => meet (N m (a.subst σ)) (N m (b.subst σ))

private noncomputable def extend (l : List (Node n)) (m : Nat) (σ : Assignment n) :
    Assignment (n + l.length) :=
  fun p => Fin.addCases (motive := fun _ => Ty Empty p) (σ p)
    (fun i => embed p (value m σ l[i]))

private theorem ref_val (σ : Assignment n) {x : Node n} (h : x ∈ l) :
    N m ((ref l x (p := p)).subst (extend l m σ)) = value m σ x := by
  have lt := List.idxOf_lt_length_iff.mpr h
  simp only [ref,dite_eq_left lt,Ty.subst,extend,Fin.addCases_right,N_embed]
  exact congrArg (value m σ) (List.getElem_idxOf lt)

private def OK (l : List (Node n)) (m : Nat) (σ : Assignment n) (xs : List (Node n)) :=
  ∀ x ∈ xs, ∀ r ∈ links l x, Weak m (extend l m σ) r

private theorem combine {σ : Assignment n} {xs ys : List (Node n)}
    (a : OK l m σ xs) (b : OK l m σ ys) : OK l m σ (xs ++ ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)

private theorem pair_mem {xs ys : List (Node n)} (h : xs ++ ys ⊆ l) :
    xs ⊆ l ∧ ys ⊆ l :=
  ⟨fun _ e => h (List.mem_append_left _ e),fun _ e => h (List.mem_append_right _ e)⟩

private theorem branches {x : Node n} {xs ys : List (Node n)} (h : x :: (xs ++ ys) ⊆ l) :
    x ∈ l ∧ xs ⊆ l ∧ ys ⊆ l :=
  ⟨h List.mem_cons_self,pair_mem (fun _ e => h (List.mem_cons_of_mem _ e))⟩

private theorem encode (σ : Assignment n) (m : Nat) (x : Ty (Fin n) p) (h : nodes x ⊆ l) :
    N m ((code l x).subst (extend l m σ)) = N m (x.subst σ) ∧ OK l m σ (nodes x) := by
  induction x using Ty.rec (motive_2 := fun _ fs => fieldNodes fs ⊆ l →
      (∀ i, (lookup ((fields l fs).subst (extend l m σ)) i).map (N m) =
        (lookup (fs.subst σ) i).map (N m)) ∧ OK l m σ (fieldNodes fs)) with
  | union a b ia ib =>
    -- 上限が各枝以上であることが二つの部分型行に対応する。
    obtain ⟨e,ha,hb⟩ := branches h
    obtain ⟨ea,oa⟩ := ia ha
    obtain ⟨eb,ob⟩ := ib hb
    have eq := ref_val (m := m) (p := .producer) σ e
    rw [value] at eq
    refine ⟨?_,?_⟩
    · rw [code,Ty.subst,N]; exact eq
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · rw [links,List.forall_mem_cons,List.forall_mem_singleton]
        simp only [Weak,ea,eb,eq]
        exact join_le.mp (tree_refl _)
      · exact combine oa ob z rest
  | inter a b ia ib =>
    -- 下限は両枝以下。行では生産極、型の中では要求極を使う。
    obtain ⟨e,ha,hb⟩ := branches h
    obtain ⟨ea,oa⟩ := ia ha
    obtain ⟨eb,ob⟩ := ib hb
    have eq := ref_val (m := m) (p := .producer) σ e
    rw [value] at eq
    refine ⟨?_,?_⟩
    · rw [code,Ty.subst,N]; exact ref_val σ e
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · rw [links,List.forall_mem_cons,List.forall_mem_singleton]
        simp only [Weak,ea,eb,eq]
        exact le_meet.mp (tree_refl _)
      · exact combine oa ob z rest
  | arrow a b ia ib =>
    obtain ⟨ha,hb⟩ := pair_mem h
    obtain ⟨ea,oa⟩ := ia ha
    obtain ⟨eb,ob⟩ := ib hb
    exact ⟨by simp only [code,Ty.subst,N,ea,eb], combine oa ob⟩
  | record fs ih =>
    -- 先頭欄が一致し、その子の正規化も一致する。
    obtain ⟨eq,ok⟩ := ih h
    refine ⟨?_,ok⟩
    rw [code,Ty.subst,Ty.subst,N,N]
    apply recd_ext
    · intro i
      simpa [dom] using congrArg Option.isSome (eq i.val)
    · intro i u w
      have e := eq i.val
      rw [lookup_child u,lookup_child w] at e
      exact Option.some.inj e
  | cons i t ts it its =>
    rename_i h
    obtain ⟨ha,hb⟩ := pair_mem h
    obtain ⟨ea,oa⟩ := it ha
    obtain ⟨eb,ob⟩ := its hb
    refine ⟨?_,combine oa ob⟩
    intro j
    simp only [fields,RecordTy.subst,lookup]
    split
    · exact congrArg some ea
    · exact eb j
  | nil => exact ⟨fun _ => rfl,fun _ e => nomatch e⟩
  | param => exact ⟨by simp [code,Ty.subst,extend],fun _ e => nomatch e⟩
  | _ => exact ⟨rfl,fun _ e => nomatch e⟩

private theorem encode_row {σ : Assignment n} {b : Bound (Fin n)}
    (h : rowNodes b ⊆ l) (le : Weak m σ b) :
    Weak m (extend l m σ) (row l b) ∧ OK l m σ (rowNodes b) := by
  cases b with
  | subtype x y | accepts x y =>
    obtain ⟨u,v⟩ := pair_mem h
    obtain ⟨ex,ox⟩ := encode σ m x u
    obtain ⟨ey,oy⟩ := encode σ m y v
    refine ⟨?_,combine ox oy⟩
    simp only [row,Weak,ex,ey]
    exact le

/-- 元の証人があれば、右辺の制限なしで変換後にも証人がある。 -/
theorem forward {s : Scheme} (h : ∃ t, s.Instance t) : ∃ t, (expand s).Instance t := by
  apply witness
  apply solve (basic_expand s)
  intro m
  obtain ⟨σ,pairs,rows⟩ := forget h m
  let l := s.bounds.flatMap rowNodes
  refine ⟨extend l m σ,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ (fun j => ?_) i
    · intro j
      simpa only [l,extend,Fin.addCases_left] using pairs j
    · simp only [extend,Fin.addCases_right,N_embed]
      exact tree_refl _
  · have sub (b) (hb : b ∈ s.bounds) : rowNodes b ⊆ l :=
      fun _ e => List.mem_flatMap.mpr ⟨b,hb,e⟩
    intro r hr
    rcases List.mem_append.mp hr with a | a
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
      exact (encode_row (sub b hb) (rows b hb)).1
    · obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp a
      obtain ⟨b,k,e⟩ := List.mem_flatMap.mp hx
      exact (encode_row (sub b k) (rows b k)).2 x e r hb

end Yulang.Goal.FiniteTree.Lift
end


/- Transcribed from the supervisor finite-tree proof: Backward. -/
section
/-!
# 補助変数の消去

復元した全表の解を元の番号に制限する。生産極の元の型は変換後以下、
要求極では逆になる。部分型行の右辺だけはこの向きが使えない。
-/
open Yulang.Goal Yulang.Goal.FiniteTree.Lowering
set_option autoImplicit false
namespace Yulang.Goal.FiniteTree.Lift
variable {n : Nat} {p : Polarity} {l : List (Node n)}

private def restrictTo (l : List (Node n)) (τ : Assignment (n + l.length)) : Assignment n :=
  fun p i => τ p (i.castAdd l.length)

private theorem unchanged (τ : Assignment (n + l.length)) (x : Ty (Fin n) p)
    (h : simple x = true) : (code l x).subst τ = x.subst (restrictTo l τ) := by
  induction x using Ty.rec (motive_2 := fun _ fs => simpleFields fs = true →
      (fields l fs).subst τ = fs.subst (restrictTo l τ)) with
  | union | inter => cases h
  | arrow a b ia ib =>
    have q := Bool.and_eq_true_iff.mp h
    simp only [code,Ty.subst,ia q.1,ib q.2]
  | record _ ih => exact congrArg Ty.record (ih h)
  | cons i _ _ ia ib =>
    rename_i ok
    have q := Bool.and_eq_true_iff.mp ok
    simp only [fields,RecordTy.subst,ia q.1,ib q.2]
  | _ => rfl

private def Rel {p : Polarity} (x y : Ty Empty p) : Prop :=
  match p with
  | .producer => Gstar x y
  | .demand => Gstar y x

private theorem extend_record {x y : Ty Empty p} {xs ys : RecordTy Empty p}
    (i : Nat) (a : Gstar x y) (b : Gstar (.record xs) (.record ys)) :
    Gstar (.record (.cons i x xs)) (.record (.cons i y ys)) := by
  intro c
  apply G_record
  intro j t e
  simp only [lookup] at e ⊢
  split at e
  · rename_i eq
    cases e
    rw [ite_eq_left eq]
    exact ⟨x,rfl,a c⟩
  · rename_i ne
    rw [ite_eq_right ne]
    -- 用いられる先頭欄は残りの列で決まる。
    have k := b c 0 (.field j .trivial)
      (holds_field.mpr ⟨t,e,trivial_holds _ _⟩)
    obtain ⟨u,f,_⟩ := holds_field.mp k
    refine ⟨u,f,?_⟩
    intro d test ht
    obtain ⟨v,g,hv⟩ := holds_field.mp (b c d (.field j test) (holds_field.mpr ⟨t,e,ht⟩))
    rw [f] at g
    cases g
    exact hv

private theorem below_union {x y z : MonoTy} (a : Gstar x z) (b : Gstar y z) :
    Gstar (.union x y) z := by
  intro c k t h
  have u := a c k t h
  have v := b c k t h
  cases k <;> cases t <;> first | exact True.intro | exact ⟨u,v⟩

private theorem eliminate (τ : Assignment (n + l.length))
    (pairs : ∀ i, Gstar (τ .demand i) (τ .producer i))
    (ok : ∀ x ∈ l, ∀ r ∈ links l x, Strong τ r)
    (x : Ty (Fin n) p) (h : nodes x ⊆ l) :
    Rel (x.subst (restrictTo l τ)) ((code l x).subst τ) := by
  induction x using Ty.rec (motive_2 := fun _ fs => fieldNodes fs ⊆ l →
      Rel (.record (fs.subst (restrictTo l τ))) (.record ((fields l fs).subst τ))) with
  | union a b ia ib =>
    have k := ok (.sup a b) (h List.mem_cons_self)
    rw [links,List.forall_mem_cons,List.forall_mem_singleton] at k
    have u := ia (fun _ e => h (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
    have v := ib (fun _ e => h (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
    exact below_union (G_trans u k.1) (G_trans v k.2)
  | inter a b ia ib =>
    -- 行は生産極を制約する。対条件を通して要求極に同じ上界を移す。
    have mem : Node.inf a b ∈ l := h List.mem_cons_self
    have k := ok _ mem
    rw [links,List.forall_mem_cons,List.forall_mem_singleton] at k
    have u := ia (fun _ e => h (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
    have v := ib (fun _ e => h (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
    have pair : Gstar ((ref l (.inf a b) (p := .demand)).subst τ)
        ((ref l (.inf a b) (p := .producer)).subst τ) := by
      simp only [ref,dite_eq_left (List.idxOf_lt_length_iff.mpr mem),Ty.subst]
      exact pairs _
    apply G_trans pair
    intro c
    exact G_inter.mpr ⟨G_trans k.1 u c,G_trans k.2 v c⟩
  | @arrow q a b ia ib =>
    -- 入力は逆向きに空表で、出力は同じ向きに元の表で比較する。
    have u := ia (fun _ e => h (List.mem_append_left _ e))
    have v := ib (fun _ e => h (List.mem_append_right _ e))
    cases q <;> exact fun c => G_arrow (u CastTable.empty) (v c)
  | record _ ih => exact ih h
  | @cons q i _ _ ia ib =>
    rename_i sub
    have u := ia (fun _ e => sub (List.mem_append_left _ e))
    have v := ib (fun _ e => sub (List.mem_append_right _ e))
    cases q <;> exact extend_record i u v
  | _ => unfold Rel; split <;> exact fun _ _ _ z => z

/-- 部分型行の右辺が単純なら、補助行から元の全行の解を復元できる。 -/
theorem backward {s : Scheme} (e : eligible s = true)
    (h : ∃ t, (expand s).Instance t) : ∃ t, s.Instance t := by
  obtain ⟨τ,pairs,rows⟩ := solve (basic_expand s) (forget h)
  let l := s.bounds.flatMap rowNodes
  have ok : ∀ x ∈ l, ∀ r ∈ links l x, Strong τ r :=
    fun x hx r hr => rows r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hr⟩))
  apply witness
  refine ⟨restrictTo l τ,fun i => pairs _,?_⟩
  intro b hb
  have sub : rowNodes b ⊆ l := fun _ z => List.mem_flatMap.mpr ⟨b,hb,z⟩
  have k := rows (row l b) (List.mem_append_left _ (List.mem_map_of_mem hb))
  have a := List.all_eq_true.mp e b hb
  cases b with
  | subtype x y =>
    have u := eliminate τ pairs ok x (fun _ r => sub (List.mem_append_left _ r))
    change Gstar ((code l x).subst τ) ((code l y).subst τ) at k
    have eq := unchanged (l := l) τ y a
    exact G_trans u (G_trans k (show Gstar ((code l y).subst τ) (y.subst (restrictTo l τ))
      from by rw [← eq]; exact fun _ _ _ z => z))
  | accepts x y =>
    have u := eliminate τ pairs ok x (fun _ r => sub (List.mem_append_left _ r))
    have v := eliminate τ pairs ok y (fun _ r => sub (List.mem_append_right _ r))
    exact G_trans u (G_trans k v)

end Yulang.Goal.FiniteTree.Lift
end


/- Transcribed from the supervisor finite-tree proof: Exact. -/
section
/-!
# 非空性の決定と適用範囲

形の保証と否定判定に仮定は要らない。肯定判定には部分型行の
右辺だけを制限する。判定の対象は元のスキームの非空性である。
-/
open Yulang.Goal Yulang.Goal.FiniteTree.Lowering
set_option autoImplicit false
namespace Yulang.Goal.FiniteTree

/-- 変換後はどのスキームも発行形になる。 -/
theorem normalize_shape (s : Scheme) : EmittedShape (normalize s) := by
  unfold normalize
  split
  · assumption
  · exact List.all_eq_true.mpr fun b hb => Lift.basic_check (Lift.basic_expand s b hb)

/-- 元の証人があれば、変換後も非空である。 -/
theorem normalize_forward (s : Scheme) (h : ∃ t, s.Instance t) :
    ∃ t, (normalize s).Instance t := by
  unfold normalize
  split
  · exact h
  · exact Lift.forward h

/-- 全部分型行の右辺が単純なら、変換はインスタンスの存在を保ち、反映する。 -/
theorem normalize_instances (s : Scheme) (e : eligible s = true) :
    (∃ t, (normalize s).Instance t) ↔ ∃ t, s.Instance t := by
  refine ⟨?_,normalize_forward s⟩
  unfold normalize
  split
  · exact id
  · exact Lift.backward e

/-- 右辺を制限しなくても、拒否は元のスキームの空性を意味する。 -/
theorem totalDecision_reject (s : Scheme) (b : totalDecision s = false) :
    ¬ ∃ t, s.Instance t := by
  intro h
  have yes : totalDecision s = true :=
    (decideScheme_iff (normalize_shape s)).mpr (normalize_forward s h)
  simp [b] at yes

/-- 部分型行の右辺が単純なら、真偽は元のスキームの非空性と一致する。 -/
theorem totalDecision_iff (s : Scheme) (e : eligible s = true) :
    totalDecision s = true ↔ ∃ t, s.Instance t :=
  (decideScheme_iff (normalize_shape s)).trans (normalize_instances s e)

/-! ## 部分型の右辺に現れる和と交差

右辺の和を上界で置き換えると、両枝よりも大きい any を選べる。
右辺の入力の交差を下界で置き換えると、両枝よりも小さい never を選べる。
-/

/-- 空の変数環境で any を二原子の和と比較する。 -/
def badUnion : Scheme := ⟨0,[.subtype .any (.union .int .bool)],.unit⟩

/-- 右辺の和を許すと、変換後だけが非空になる。 -/
theorem right_union : totalDecision badUnion = true ∧ ¬ ∃ t, badUnion.Instance t := by
  constructor
  · apply (decideScheme_iff (normalize_shape badUnion)).mpr
    apply Lift.witness
    let w : Assignment 1 := fun _ _ => .any
    refine ⟨w,fun _ _ => G_any _,?_⟩
    change ∀ r ∈ ([.subtype .any (.param 0),.subtype .int (.param 0),
      .subtype .bool (.param 0)] : List (Bound (Fin 1))), Lift.Strong w r
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨fun _ => G_any _,fun _ => G_any _,fun _ => G_any _⟩
  · rintro ⟨_,σ,_,rows,_⟩
    exact (union_counterexample 0).2 (rows _ List.mem_cons_self)

/-- 右辺の矢印の入力だけに交差がある例。 -/
def badDomain : Scheme :=
  ⟨0,[.subtype (.arrow .int .unit) (.arrow (.inter .bool .any) .unit)],.unit⟩

/-- 部分型の右辺の入力で交差を下界に緩めても偽陽性になる。 -/
theorem right_domain : totalDecision badDomain = true ∧ ¬ ∃ t, badDomain.Instance t := by
  constructor
  · apply (decideScheme_iff (normalize_shape badDomain)).mpr
    apply Lift.witness
    let w : Assignment 1 := fun _ _ => .never
    refine ⟨w,fun _ _ k t _ => never_holds k t,?_⟩
    change ∀ r ∈ ([.subtype (.arrow .int .unit) (.arrow (.param 0) .unit),
      .accepts (.param 0) .bool,.accepts (.param 0) .any] : List (Bound (Fin 1))), Lift.Strong w r
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨fun _ => G_arrow (fun k t _ => never_holds k t) (fun _ _ h => h),
      fun _ k t _ => never_holds k t,fun _ k t _ => never_holds k t⟩
  · rintro ⟨_,σ,_,rows,_⟩
    have sub : Subtype (.arrow .int .unit) (.arrow (.inter .bool .any) .unit) :=
      rows _ List.mem_cons_self
    -- 空表で bool 引数を渡す観測を選ぶ。
    have fit : Accepts CastTable.empty (.arrow (.inter .bool .any) .unit) (.arrow .bool .unit) :=
      G_arrow (G_inter.mpr ⟨by intro k t h; cases k <;> cases t <;> exact h,G_any _⟩)
        (by intro k t h; cases k <;> cases t <;> exact h)
    have arg := sub CastTable.empty _ fit 1 (.call .bool .trivial)
      ⟨fun _ h => h,True.intro⟩
    exact (arg.1 .int (Or.inl rfl)).elim (fun e => nomatch e) (fun h => h)

end Yulang.Goal.FiniteTree
end

#print axioms Yulang.Goal.FiniteTree.totalDecision
#print axioms Yulang.Goal.FiniteTree.totalDecision_iff
#print axioms Yulang.Goal.FiniteTree.totalDecision_reject

namespace Yulang.Goal.FiniteTree
open Yulang.Goal
set_option autoImplicit false
variable {n : Nat}
def eligibleBounds (xs : List (Bound (Fin n))) : Prop :=
  (xs.all fun
    | .subtype _ y => Yulang.Goal.FiniteTree.Lowering.simple y
    | .accepts _ _ => true) = true

theorem eligible_of_bounds {s : Scheme} (h : eligibleBounds s.bounds) : eligible s = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have k := List.all_eq_true.mp h b hb
  cases b <;> exact k


end Yulang.Goal.FiniteTree

namespace Yulang.Goal.FiniteTree
open Lowering
set_option autoImplicit false

/-- Reindexing the slots of a constraint is not a change of its target syntax. -/
theorem simple_rename {n m : Nat} (f : Fin n → Fin m) {p : Polarity} (t : Ty (Fin n) p) :
    simple (t.subst (fun _ i => .param (f i))) = simple t := by
  apply Ty.rec
    (motive_1 := fun _ t => simple (t.subst (fun _ i => .param (f i))) = simple t)
    (motive_2 := fun _ r => simpleFields (r.subst (fun _ i => .param (f i))) = simpleFields r)
    (t:=t)
  all_goals intros <;> simp_all [Ty.subst,RecordTy.subst,simple,simpleFields]

private def rowOK {n : Nat} : Bound (Fin n) → Bool
  | .subtype _ q => simple q
  | .accepts _ _ => true

private theorem eligible_eq_all (s : Scheme) : eligible s = s.bounds.all rowOK := by
  unfold eligible
  congr 1
  funext b
  cases b <;> rfl

private theorem rowOK_spec {n : Nat} (xs : List (Bound (Fin n))) :
    eligibleBounds xs ↔ xs.all rowOK = true := by
  unfold eligibleBounds
  constructor <;> intro all <;> apply List.all_eq_true.mpr <;> intro row used
  all_goals
    have checked := List.all_eq_true.mp all row used
    cases row <;> exact checked

private theorem row_ok_renamed {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n)) :
    rowOK (Apply.mapBound f b) = rowOK b := by
  cases b with
  | subtype l r => exact simple_rename f r
  | accepts l r => rfl

theorem eligible_bounds_map {n m : Nat} (f : Fin n → Fin m) (xs : List (Bound (Fin n))) :
    (xs.map (Apply.mapBound f)).all rowOK = xs.all rowOK := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    change (rowOK (Apply.mapBound f h) && (t.map (Apply.mapBound f)).all rowOK) =
      (rowOK h && t.all rowOK)
    rw [row_ok_renamed,ih]

theorem eligible_bounds_of_scheme (s : Scheme) (h : eligible s = true) :
    eligibleBounds s.bounds := by
  exact (rowOK_spec _).mpr (by simpa only [eligible_eq_all] using h)

theorem eligible_bounds_renamed {n m : Nat} (f : Fin n → Fin m) (bs : List (Bound (Fin n)))
    (h : eligibleBounds bs) : eligibleBounds (bs.map (Apply.mapBound f)) := by
  rw [rowOK_spec,eligible_bounds_map]
  exact (rowOK_spec _).mp h

theorem eligible_bounds_append {n : Nat} (a b : List (Bound (Fin n)))
    (left : eligibleBounds a) (right : eligibleBounds b) : eligibleBounds (a ++ b) := by
  unfold eligibleBounds at *
  simp [List.all_append,left,right]
end Yulang.Goal.FiniteTree
