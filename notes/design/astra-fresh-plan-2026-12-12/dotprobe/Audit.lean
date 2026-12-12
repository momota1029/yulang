import Probe

/-!
# 判定用の二つの変換

変換が発行形を作ることは仮定しない。元と同じ型ごとのインスタンスを
持つことを示し、変換後に形が通った場合だけ Stage B の定理を適用する。
-/
open Yulang.Goal
namespace DotProbe

private def fresh (t : MonoTy) : (p : Polarity) → Ty Empty p
  | .producer => t
  | .demand => .never

private theorem unpack (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ w : (p : Polarity) → Fin s.parameters → Ty Empty p,
      Intro.Compatible w ∧ (∀ b ∈ s.bounds, Apply.Holds w b) ∧ s.body.subst w = t := by
  constructor <;> rintro ⟨w,c,h,r⟩ <;> refine ⟨w,c,?_,r⟩ <;> intro b mem <;>
    cases b <;> exact h _ mem

private theorem first_sub {n : Nat} (a b body : Ty (Fin n) .producer)
    (rest : List (Bound (Fin n))) (t : MonoTy) :
    (bridgeFirst ⟨n, .subtype a b :: rest, body⟩).Instance t ↔
    (Scheme.mk n (.subtype a b :: rest) body).Instance t := by
  simp only [bridgeFirst, unpack, List.forall_mem_cons]
  constructor
  · -- 中間点を忘れ、二つの部分型行を推移律でつなぐ。
    rintro ⟨w,coh,⟨left,right,rows⟩,result⟩
    refine ⟨fun p i => w p i.castSucc, fun i => coh i.castSucc, ⟨?_,?_⟩,?_⟩
    · simp only [Apply.Holds, Apply.subst_rename, Ty.subst] at left right
      exact Order.subtype_trans left right
    · intro row mem
      have h := rows _ (List.mem_map_of_mem mem)
      exact (Apply.holds_mapBound Fin.castSucc w row).mp h
    · simpa only [Apply.subst_rename] using result
  · -- 新しい正極には元の左辺を、負極には全観測を満たす never を置く。
    rintro ⟨w,coh,⟨sub,rows⟩,result⟩
    let v : (p : Polarity) → Fin (n+1) → Ty Empty p :=
      fun p i => Fin.lastCases (motive := fun _ => Ty Empty p) (fresh (a.subst w) p) (w p) i
    have old : (fun p (i : Fin n) => v p i.castSucc) = w := by
      funext p i
      simp [v]
    refine ⟨v,?_,⟨?_,?_,?_⟩,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro casts depth probe _
        simp only [v, Fin.lastCases_last, fresh]
        cases depth <;> cases probe <;> trivial
      · simpa only [v, Fin.lastCases_castSucc] using coh j
    · simp only [Apply.Holds, Apply.subst_rename, old]
      simpa only [Ty.subst, v, Fin.lastCases_last, fresh] using Order.subtype_refl (a.subst w)
    · simp only [Apply.Holds, Apply.subst_rename, old]
      simpa only [Ty.subst, v, Fin.lastCases_last, fresh] using sub
    · intro row mem
      obtain ⟨r,used,rfl⟩ := List.mem_map.mp mem
      apply (Apply.holds_mapBound Fin.castSucc v r).mpr
      rw [old]
      exact rows r used
    · rw [Apply.subst_rename, old]
      exact result

/-- 先頭の部分型行に中間変数を挿入しても、各閉型のインスタンス性を保つ。 -/
theorem bridgeFirst_iff (s : Scheme) (t : MonoTy) :
    (bridgeFirst s).Instance t ↔ s.Instance t := by
  rcases s with ⟨n, _ | ⟨row,rest⟩, body⟩
  · exact Iff.rfl
  cases row with
  | accepts => exact Iff.rfl
  | subtype a b => exact first_sub a b body rest t

/-- 判定用の変換は全スキームについて型ごとのインスタンスを保つ。 -/
theorem repair_iff (s : Scheme) (t : MonoTy) : (repair s).2.Instance t ↔ s.Instance t := by
  simp only [repair]
  split
  · exact ProducerBranchBounds.same_instances s t
  · exact (bridgeFirst_iff _ t).trans (ProducerBranchBounds.same_instances s t)

/-- 変換後に発行形を満たす場合、元のスキームの非空性を判定できる。 -/
theorem repaired_decision (s : Scheme) (h : StageB.EmittedShape (repair s).2) :
    StageB.decideScheme (repair s).2 = true ↔ ∃ t, s.Instance t := by
  rw [StageB.decideScheme_iff h]
  exact exists_congr (repair_iff s)

/-- 元の行、次いで変換した行で判定を試みる。形が残れば未判定を返す。 -/
def checkedDecision (s : Scheme) : Option Bool :=
  if StageB.EmittedShape s then some (StageB.decideScheme s)
  else if StageB.EmittedShape (repair s).2 then some (StageB.decideScheme (repair s).2)
  else none

/-- 結果が得られたとき、真偽は元のスキームのインスタンスの存在と一致する。 -/
theorem checkedDecision_exact (s : Scheme) (b : Bool) (ans : checkedDecision s = some b) :
    b = true ↔ ∃ t, s.Instance t := by
  unfold checkedDecision at ans
  split at ans
  · rename_i shape
    cases ans
    exact StageB.decideScheme_iff shape
  · split at ans
    · rename_i shape
      cases ans
      exact repaired_decision s shape
    · contradiction

#print axioms ProducerBranchBounds.same_instances
#print axioms repair_iff
#print axioms checkedDecision
#print axioms checkedDecision_exact
#print axioms bridgeFirst_iff
#print axioms repaired_decision
#print axioms Impl.implemented_returns_are_sound

/-! ## 固定パネル外の例

$λg.\,g\,\{0:λx.\,\{0:x,1:x\}\}$ の交差は引数レコードの中に残る。
-/
private def nested : Expr :=
  .lam (.app (.var 0) (.record [(0,.lam (.record [(0,.var 0),(1,.var 0)]))]))

private def nestedRow {n : Nat} : Bound (Fin n) → Bool
  | .accepts (.record (.cons 0 (.arrow (.inter _ _) _) .nil)) (.param _) => true
  | _ => false

private def checkNested (s : Scheme) : Bool :=
  s.bounds.any nestedRow && !decide (StageB.EmittedShape s) &&
  !decide (StageB.EmittedShape (repair s).2)

#guard ((Lexical.generate ⟨[],[]⟩ nested).any checkNested)
#guard (match Impl.infer ⟨[],[]⟩ nested with
  | .ok s => checkNested s
  | .error _ => false)

end DotProbe
