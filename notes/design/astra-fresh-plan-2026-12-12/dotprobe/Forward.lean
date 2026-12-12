import Sound

/-!
# 元の証人を新しい番号まで拡張する

幅 $m$ は任意。新しい番号の両極には同じ木の埋め戻しを置く。
この選択で和は上限、交差は下限に一致する。
-/
open Yulang.Goal StageA StageB
set_option autoImplicit false
namespace DotProbe.Lift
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

end DotProbe.Lift
