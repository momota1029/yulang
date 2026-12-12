import Flatten

/-!
# 行の任意の深さに現れる和と交差を取り出す

同じ構文の節点は最初の出現の番号を共有する。和は生産極で上から、
交差は要求極で下から押さえる。矢印の入力で極が反転する。
-/
open Yulang.Goal StageB
set_option autoImplicit false
namespace DotProbe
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

#print axioms eligible
#print axioms normalize
#print axioms totalDecision
end DotProbe
