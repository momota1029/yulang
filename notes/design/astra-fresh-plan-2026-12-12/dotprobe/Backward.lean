import Sound

/-!
# 補助変数の消去

復元した全表の解を元の番号に制限する。生産極の元の型は変換後以下、
要求極では逆になる。部分型行の右辺だけはこの向きが使えない。
-/
open Yulang.Goal StageB
set_option autoImplicit false
namespace DotProbe.Lift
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

end DotProbe.Lift
