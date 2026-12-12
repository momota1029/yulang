import Normal

/-!
# 全表での観測の包含

`Scheme.Instance` の非公開述語を展開した形で書く。引数の検査では
期待される入力だけを空表で読む。実引数の表は固定する。
-/
namespace StageB
open StageA Yulang.Goal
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
    cases h <;> cases k <;> simp [StageA.Head.tag] at e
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

end StageB

/-! ## 公理監査 -/
#print axioms StageB.G_sub
#print axioms StageB.instance_iff
#print axioms StageB.trivial_holds
#print axioms StageB.never_holds
#print axioms StageB.G_any
#print axioms StageB.step_field
#print axioms StageB.holds_field
#print axioms StageB.G_record
#print axioms StageB.G_arrow
#print axioms StageB.G_atom
#print axioms StageB.embed_G
#print axioms StageB.G_union
#print axioms StageB.G_inter
#print axioms StageB.G_arrow0
#print axioms StageB.G_record_iff
#print axioms StageB.union_counterexample
