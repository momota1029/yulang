import Fresh.IntervalRigidBounds

/-!
A common lower bound of two types forces their rigid heads to agree.
It also gives a common lower bound for their outputs, but not for
their domains. The domain case follows instead from reversed edges.
-/
namespace Fresh.Interval.Rigid.Pair
open Refine

structure Kernel (v : Labels) (g : Graph) (joint : I → I → Prop) : Prop where
  cl : ClosedGraph g.ns g.edges
  parts_in : ∀ {x}, x ∈ g.ns → parts x ⊆ g.ns
  top : ∀ {b}, (I.any,b) ∈ g.edges → tag b = .any
  root : ∀ {x}, x ∈ g.ns → joint x x
  up : ∀ {x y a b}, joint x y → (x,a) ∈ g.edges → (y,b) ∈ g.edges → joint a b
  heads : ∀ {a b}, joint a b → tag a ≠ .any → tag b ≠ .any → tag a = tag b
  out : ∀ {a b}, joint a b → HasChild a false → HasChild b false →
    joint (child false a) (child false b)
  fixed : ∀ {k a b}, v k = true → joint (.field k a) (.field k b) →
    (.field k a,.field k b) ∈ g.edges

structure Valid (g : Graph) (j : I → I → Prop) (s : Span) : Prop where
  low : ∀ {x}, x ∈ s.lo → x ∈ g.ns ∧ tag x ≠ .any
  high : ∀ {x}, x ∈ s.hi → x ∈ g.ns ∧ tag x ≠ .any
  cross : ∀ {x y}, x ∈ s.lo → y ∈ s.hi → (x,y) ∈ g.edges
  meet : ∀ {x y}, x ∈ s.hi → y ∈ s.hi → j x y

variable {v : Labels} {g : Graph} {j : I → I → Prop} {s : Span} {x y a b : I}
  (h : Kernel v g j)
include h

theorem Kernel.valid (m : x ∈ g.ns) : Valid g j (g.span x) := by
  refine ⟨fun p => ?_,fun p => ?_,fun p q => ?_,fun p q => ?_⟩
  · obtain ⟨a,b,_⟩ := (span_lo _ _ _).mp p
    exact ⟨a,b⟩
  · obtain ⟨a,b,_⟩ := (span_hi _ _ _).mp p
    exact ⟨a,b⟩
  · exact h.cl.trans ((span_lo _ _ _).mp p).2.2 ((span_hi _ _ _).mp q).2.2
  · exact h.up (h.root m) ((span_hi _ _ _).mp p).2.2 ((span_hi _ _ _).mp q).2.2

theorem Kernel.align (e : (x,y) ∈ g.edges) (m : x ∈ g.ns)
    (l : tag x ≠ .any) (r : tag y ≠ .any) : tag x = tag y :=
  h.heads (h.up (h.root m) (h.cl.refl _ m) e) l r

theorem Kernel.compatible : Compatible g := fun e m => h.align e m

theorem Kernel.high_shape (ok : Valid g j s) (m : y ∈ s.hi) (p : x ∈ s.hi) :
    tag x = tag y :=
  h.heads (ok.meet p m) (ok.high p).2 (ok.high m).2

theorem Kernel.low_shape (ok : Valid g j s) (m : y ∈ s.hi) (p : x ∈ s.lo) :
    tag x = tag y :=
  h.align (ok.cross p m) (ok.low p).1 (ok.low p).2 (ok.high m).2

omit h in
private theorem shape_child {neg} (eq : tag x = tag y) (pos : HasChild y neg) :
    HasChild x neg := by
  cases x <;> cases y <;> simp_all [tag,HasChild]

theorem Kernel.step (ok : Valid g j s) (m : y ∈ s.hi) {neg} (pos : HasChild y neg) :
    Valid g j (g.step s neg) := by
  have hi {x} (p : x ∈ s.hi) := shape_child (h.high_shape ok m p) pos
  cases neg <;> constructor <;> simp only [Graph.step,List.mem_filter,Bool.and_eq_true,
    List.any_eq_true,decide_eq_true_eq,↓reduceIte,Bool.false_eq_true]
  all_goals try exact fun ⟨p,q,_⟩ => ⟨p,q⟩
  · rintro a b ⟨_,_,l,p,e⟩ ⟨_,_,u,q,f⟩
    have down := Compatible.downward h.compatible h.cl (ok.cross p q) (ok.low p).1 (ok.low p).2 (ok.high q).2 (.inr (hi q))
    exact h.cl.trans (h.cl.trans e down) f
  · rintro a b ⟨_,_,l,p,e⟩ ⟨_,_,u,q,f⟩
    exact h.up (h.out (ok.meet p q) (hi p) (hi q)) e f
  · rintro a b ⟨_,_,u,p,e⟩ ⟨_,_,l,q,f⟩
    have down := Compatible.downward h.compatible h.cl (ok.cross q p) (ok.low q).1 (ok.low q).2 (ok.high p).2 (.inr (hi p))
    exact h.cl.trans (h.cl.trans e down) f
  · rintro a b ⟨_,_,l,p,e⟩ ⟨_,_,r,q,f⟩
    have down {x} (p : x ∈ s.lo) := Compatible.downward h.compatible h.cl (ok.cross p m) (ok.low p).1
      (ok.low p).2 (ok.high m).2 (.inr pos)
    have mem : child true y ∈ g.ns := by
      apply h.parts_in (ok.high m).1
      cases y <;> simp_all [HasChild,child,parts,self_part]
    exact h.up (h.root mem) (h.cl.trans (down p) e) (h.cl.trans (down q) f)

end Fresh.Interval.Rigid.Pair
