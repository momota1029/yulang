import Lower

/-!
# 同じ代入で全行を解く

任意の解から木へ移すときは、解だけに現れる欄を落とせる。
逆向きには入力のラベル範囲で埋め戻し、単純性と範囲を同時に使う。
-/
namespace StageB
open StageA Yulang.Goal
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

#print axioms eval_subst
#print axioms restored
#print axioms Row.forget
#print axioms Row.recover
#print axioms covers
#print axioms reduce_exact
end StageB
