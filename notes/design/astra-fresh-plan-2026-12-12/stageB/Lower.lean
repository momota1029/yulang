import StageB

/-!
# 発行形と木の不等式

スロットは極ごとに別の変数を持つ。補助変数には行の位置を使う。
ラベル範囲は代入前の不等式全体から求める。
-/
namespace StageB
open StageA Yulang.Goal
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
  | .bot => StageB.bot
  | .top => StageB.top
  | .atom i => StageB.atom i
  | .arr a b => StageB.arr (a.eval v) (b.eval v)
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

#print axioms EmittedShape
#print axioms lower
end StageB
