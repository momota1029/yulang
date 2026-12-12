import Probe
import Exact

/-!
# 判定前候補の発行規則

候補選択に使う二つの入口を調べる。MixedMono の外部から挿入できる
bounded フレームは任意のスキームを含むので、ここでは空のスタックから
到達するフレームだけを扱う。
-/
open Yulang.Goal Yulang.Goal.Lexical Yulang.Goal.MixedMono
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace DotProbe
variable {n : Nat}

private def clean (xs : List (Bound (Fin n))) : Prop :=
  (xs.all fun
    | .subtype _ y => StageB.simple y
    | .accepts _ _ => true) = true

private theorem clean_eligible {s : Scheme} (h : clean s.bounds) : eligible s = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have k := List.all_eq_true.mp h b hb
  cases b <;> exact k

private theorem lexical (locals : List Signature) (bank n d i : Nat) (e : Expr) :
    ∀ p, Lexical.emit locals bank n d i e = some p → clean p.bounds := by
  -- 呼び出しと射影が作る右辺を検査し、含まれる行は帰納法で引き継ぐ。
  induction d, i, e using Lexical.emit.induct locals bank n
    (motive_2 := fun d i xs => ∀ p, emitRow locals bank n d i xs = some p → clean p.bounds)
  case case16 t _ _ _ _ _ _ _ _ => cases t <;> simp_all [Lexical.emit]
  all_goals
    first | rw [Lexical.emit] | (rename_i p got; revert p; rw [emitRow])
    simp_all [Option.map_eq_some_iff,clean,call,projection,RowPacket.asValue,rowNil,rowCons,
      StageB.simple,StageB.simpleFields]
  all_goals grind

/-- 字句的な発行に成功したスキームは部分型行の右辺が単純である。 -/
theorem lexical_eligible {env : Env} {e : Expr} {s : Scheme}
    (h : Lexical.generate env e = some s) : eligible s = true := by
  unfold Lexical.generate generateCore at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i p got
  split at h <;> try contradiction
  cases h
  exact clean_eligible (lexical _ _ _ _ _ _ p got)

private def safe (fs : List (Frame n)) : Prop := ∀ s, .bounded s ∉ fs

private theorem safe_push {fs : List (Frame n)} (h : safe fs) : safe (pushInput fs) := by
  intro s k
  simp only [pushInput,List.mem_cons,List.mem_map] at k
  rcases k with k | ⟨t,m,e⟩
  · contradiction
  cases t <;> cases e
  exact h _ m

private theorem safe_codes {fs : List (Frame n)} (h : safe fs)
    (src : Ty (Fin n) .producer) (cs : List (Option MonoTy)) : safe (codeFrames src cs ++ fs) := by
  intro s k
  rcases List.mem_append.mp k with a | a
  · obtain ⟨_,_,e⟩ := List.mem_map.mp a
    contradiction
  · exact h _ a

private theorem mixed (env : Env) (bank : Nat) (fs : List (Frame n)) (i : Nat) (e : Expr) :
    safe fs → ∀ p, MixedMono.emit env bank fs i e = some p → clean p.bounds := by
  induction fs, i, e using MixedMono.emit.induct env bank
    (motive_2 := fun fs mode src i xs => safe fs →
      ∀ p, emitArms env bank fs mode src i xs = some p → clean p.bounds)
    (motive_3 := fun fs i xs => safe fs →
      ∀ p, emitRows env bank fs i xs = some p → clean p.bounds)
  -- 空から到達しない bounded だけが外部の制約をそのまま持ち込める。
  case case7 fs _ _ s picked _ =>
    intro hf
    exact False.elim (hf s (List.mem_of_getElem? picked))
  case case14 fs _ _ ih =>
    intro hf
    rw [MixedMono.emit]
    simpa [Option.map_eq_some_iff] using ih (safe_push hf)
  -- 値 let は署名か捕捉定数だけを加える。
  case case21 fs i rhs body hv c got ih =>
    intro hf
    rw [MixedMono.emit]
    simp only [hv,ite_true,got]
    apply ih
    rcases valueFrame_shape _ _ _ _ _ got with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [safe,hf _]
  -- 一般の case は検査対象と枝を合わせ、列挙型なら名目型への行を加える。
  case case32 fs i lhs arms a b ih it =>
    intro hf p got
    rw [MixedMono.emit.eq_def] at got
    split at got <;> try contradiction
    · rename_i eq
      exact False.elim (a _ (Expr.caseE.inj eq).2)
    · rename_i eq
      exact False.elim (b _ (Expr.caseE.inj eq).2)
    rename_i eq
    injection eq
    subst_vars
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨mode,_,src,hs,rest,hr,rfl⟩ := got
    have u := ih hf _ hs
    have v := it mode src hf _ hr
    cases mode <;> simp [casePacket,joinLet,enumPacket,clean,StageB.simple, -List.all_eq_true] at u v ⊢ <;> exact ⟨u,v⟩
  -- 枝の和は本体に入り、行は連結される。
  case case37 fs mode src i pat e rest ih it hf p got =>
    rw [emitArms] at got
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨codes,_,x,hx,xs,ht,rfl⟩ := got
    have u := ih codes (safe_codes hf _ _) _ hx
    have v := it hf _ ht
    simp [unionArms,clean] at u v ⊢
    exact ⟨u,v⟩
  all_goals
    first
      | (intro hf; rw [MixedMono.emit])
      | (rename_i p got; revert p; first | rw [emitRows] | rw [emitArms])
    simp_all [Option.map_eq_some_iff,clean,call,projection,RowPacket.asValue,rowNil,rowCons,
      joinLet,StageB.simple,StageB.simpleFields,safe, -List.all_eq_true]
  all_goals grind

/-- 空のフレーム列から混合発行が返す全パケットは、要求の回収前から条件を満たす。 -/
theorem mixed_eligible {env : Env} {e : Expr} {p : Packet (bodyWidth env e)}
    (h : (lexicalEmission env e).result = some p) :
    eligible ⟨bodyWidth env e,p.bounds,p.body⟩ = true := by
  rw [lexicalEmission_original] at h
  exact clean_eligible (mixed _ _ _ _ _ (by simp [safe]) p h)

#print axioms lexical_eligible
#print axioms mixed_eligible
end DotProbe
