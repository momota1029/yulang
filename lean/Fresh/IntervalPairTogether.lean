import Fresh.IntervalPairSolver
import Fresh.IntervalMemoWitness

/-! Every common lower bound needed by the pair closure is witnessed
    by a simultaneous span in the stable reference solver. An endpoint
    may be a hole, so track its whole upper row. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def Together (v : Labels) (cs : Constraints) (a b : I) :=
  a ∈ nodes cs ∧ b ∈ nodes cs ∧ ∃ s, Memo.Ready v (graph cs) s ∧
    ((graph cs).span a).hi ⊆ s.hi ∧ ((graph cs).span b).hi ⊆ s.hi

variable {v : Labels} {cs : Constraints} {a b x y : I} {s : Span}

theorem Together.up (p : Together v cs a b) (l : (a,x) ∈ saturate cs)
    (r : (b,y) ∈ saturate cs) : Together v cs x y := by
  obtain ⟨_,_,s,ok,h,i⟩ := p
  exact ⟨((saturate_iff _ _ _).mp l).valid.2,((saturate_iff _ _ _).mp r).valid.2,s,ok,
    List.Subset.trans (span_order (g := graph cs) (saturated cs) l).2 h,
    List.Subset.trans (span_order (g := graph cs) (saturated cs) r).2 i⟩

theorem Together.rigid (p : Together v cs a b) (l : tag a ≠ .any) (r : tag b ≠ .any) :
    ∃ s, Memo.Ready v (graph cs) s ∧ a ∈ s.hi ∧ b ∈ s.hi := by
  obtain ⟨m,n,s,ok,h,i⟩ := p
  exact ⟨s,ok,h ((span_hi _ _ _).mpr ⟨m,l,(saturated cs).refl a m⟩),
    i ((span_hi _ _ _).mpr ⟨n,r,(saturated cs).refl b n⟩)⟩

theorem Together.lock {k} (p : Together v cs (.field k a) (.field k b))
    (inv : v k = true) : (I.field k a,I.field k b) ∈ saturate cs := by
  obtain ⟨_,ok,m,n⟩ := p.rigid (by simp [tag]) (by simp [tag])
  exact (ok.fixed_edges m p.1 inv (saturated _) _ n).2

private theorem row_step (m : x ∈ s.hi) (g : Graph) :
    (g.span (child false x)).hi ⊆ (g.step s false).hi := by
  intro a h
  obtain ⟨mem,rig,e⟩ := (span_hi _ _ _).mp h
  simp only [Graph.step,List.mem_filter,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,Bool.false_eq_true,↓reduceIte]
  exact ⟨mem,rig,x,m,e⟩

theorem Together.down (done : Memo.Final v cs) (p : Together v cs a b)
    (l : HasChild a false) (r : HasChild b false) :
    Together v cs (child false a) (child false b) := by
  have live {x} (c : HasChild x false) : tag x ≠ .any := by
    cases x <;> simp [HasChild,tag] at c ⊢
  have sub {x} (m : x ∈ nodes cs) (c : HasChild x false) : child false x ∈ nodes cs := by
    apply below_node m
    cases x <;> simp [HasChild,child,parts,self_part] at c ⊢
  obtain ⟨s,ok,m,n⟩ := p.rigid (live l) (live r)
  have ordinary (step : Memo.Ready v (graph cs) ((graph cs).step s false)) :
      Together v cs (child false a) (child false b) :=
    ⟨sub p.1 l,sub p.2.1 r,_,step,row_step m _,row_step n _⟩
  have eq := ok.tags m n
  cases a <;> simp [HasChild] at l
  · rename_i k arg
    cases inv : v k
    · exact ordinary (ok.field_step m inv)
    cases b <;> simp [tag] at eq
    subst_vars
    rename_i k' b
    have mem := sub p.1 rfl
    have edge : (arg,b) ∈ saturate cs := (saturated cs).down (p.lock inv) (by simp [children])
    exact ⟨mem,sub p.2.1 r,_,done.root mem,List.Subset.refl _,
      (span_order (g := graph cs) (saturated cs) edge).2⟩
  · exact ordinary (ok.arr_step m).2

end Fresh.Interval.Rigid.Pair
