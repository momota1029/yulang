import Trees
import Goal.Spec

/-!
# 閉型と木の変換

ラベル $l$ は番号を保ち、$m$ 以上の欄を捨てる。原子番号は
int, bool, unit の順に 0, 1, 2 とし、名目族 $n$ には $n+3$ を使う。
-/
namespace StageB
open StageA Yulang.Goal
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

end StageB

/-! ## 公理監査 -/
#print axioms StageB.lookup_lt
#print axioms StageB.lookup_child
#print axioms StageB.lookup_span
#print axioms StageB.embed_bot
#print axioms StageB.embed_top
#print axioms StageB.embed_atom
#print axioms StageB.embed_arr
#print axioms StageB.embed_recd
#print axioms StageB.lookup_pack
#print axioms StageB.lookup_fields
#print axioms StageB.span_pack
#print axioms StageB.span_embed
#print axioms StageB.recd_ext
#print axioms StageB.N_embed
#print axioms StageB.N
#print axioms StageB.embed
