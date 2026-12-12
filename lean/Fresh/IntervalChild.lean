import Fresh.IntervalState

/-!
When an endpoint is itself a constructor, descending through the bounds
must recover exactly the constraints of its explicit child.
-/
namespace Fresh.Interval
open Refine Small

def HasChild (x : I) (neg : Bool) : Prop :=
  match x with
  | .arr .. => True
  | .field .. => neg = false
  | _ => False

variable {g : Graph} {a b x : I} {neg : Bool} {ρ : Assignment}

def Compatible (g : Graph) := ∀ {a b : I}, (a,b) ∈ g.edges → a ∈ g.ns →
  tag a ≠ .any → tag b ≠ .any → tag a = tag b

theorem Compatible.downward (ok : Compatible g) (cl : ClosedGraph g.ns g.edges)
    (e : (a,b) ∈ g.edges) (mem : a ∈ g.ns) (ra : tag a ≠ .any) (rb : tag b ≠ .any)
    (pos : HasChild a neg ∨ HasChild b neg) :
    (if neg then (child neg b,child neg a) else (child neg a,child neg b)) ∈ g.edges := by
  have eq := ok e mem ra rb
  apply cl.down e
  cases a <;> cases b <;> simp [tag,HasChild] at ra rb pos eq
  · subst neg
    simp [children,child,eq]
  · cases neg <;> simp [children,child]

theorem Compatible.step_span (ok : Compatible g) (cl : ClosedGraph g.ns g.edges)
    (m : x ∈ g.ns) (pos : HasChild x neg) :
    g.step (g.span x) neg = g.span (child neg x) := by
  have live : tag x ≠ .any := by cases x <;> simp_all [tag,HasChild]
  have lo := (span_lo g x x).mpr ⟨m,live,cl.refl x m⟩
  have hi := (span_hi g x x).mpr ⟨m,live,cl.refl x m⟩
  cases neg <;> unfold Graph.step <;> dsimp only [Bool.false_eq_true,↓reduceIte]
  all_goals
    change Span.mk _ _ = Span.mk _ _
    congr 1
    all_goals
      apply List.filter_congr
      intro y _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
      apply and_congr_right
      intro _
  · constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨mem,r,hz⟩ := (span_lo _ _ _).mp h
      exact cl.trans e (ok.downward cl hz mem r live (.inr pos))
    · exact fun h => ⟨x,lo,h⟩
  · constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨_,r,hz⟩ := (span_hi _ _ _).mp h
      exact cl.trans (ok.downward cl hz m live r (.inl pos)) e
    · exact fun h => ⟨x,hi,h⟩
  · constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨_,r,hz⟩ := (span_hi _ _ _).mp h
      exact cl.trans e (ok.downward cl hz m live r (.inl pos))
    · exact fun h => ⟨x,hi,h⟩
  · constructor
    · rintro ⟨z,h,e⟩
      obtain ⟨mem,r,hz⟩ := (span_lo _ _ _).mp h
      exact cl.trans (ok.downward cl hz mem r live (.inr pos)) e
    · exact fun h => ⟨x,lo,h⟩

theorem step_span (ok : Satisfies g.edges ρ) (cl : ClosedGraph g.ns g.edges)
    (m : x ∈ g.ns) (pos : HasChild x neg) :
    g.step (g.span x) neg = g.span (child neg x) := by
  refine Compatible.step_span ?_ cl m pos
  intro a b e _ ra rb
  exact (rigid_tag ρ ra).1.symm.trans ((align (ok _ _ e) (rigid_tag ρ rb).2).1.trans (rigid_tag ρ rb).1)

end Fresh.Interval
