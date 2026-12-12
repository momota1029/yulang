import Fresh.IntervalPairSolver

/-! Avoid materializing joint pairs when every fork of distinct
    rigid upper bounds already has a rigid lower witness. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def Shared (g : Graph) (a b : I) :=
  ∃ x ∈ g.ns, (x,a) ∈ g.edges ∧ (x,b) ∈ g.edges

structure Direct (v : Labels) (g : Graph) : Prop where
  heads : ∀ {a b}, Shared g a b → tag a ≠ .any → tag b ≠ .any → tag a = tag b
  fork : ∀ {a b}, Shared g a b → tag a ≠ .any → tag b ≠ .any → a ≠ b →
    ∃ z ∈ g.ns, tag z ≠ .any ∧ (z,a) ∈ g.edges ∧ (z,b) ∈ g.edges
  fixed : ∀ {k a b}, v k = true → Shared g (.field k a) (.field k b) → a = b

theorem Direct.kernel {v g} (h : Direct v g)
    (cl : ClosedGraph g.ns g.edges)
    (live : ∀ {x}, x ∈ g.ns → parts x ⊆ g.ns)
    (ends : ∀ a b, (a,b) ∈ g.edges → a ∈ g.ns ∧ b ∈ g.ns)
    (top : ∀ {b}, (I.any,b) ∈ g.edges → tag b = .any) :
    Kernel v g (Shared g) := by
  have comp : Compatible g := fun e m => h.heads ⟨_,m,cl.refl _ m,e⟩
  constructor
  · exact cl
  · exact live
  · exact top
  · exact fun m => ⟨_,m,cl.refl _ m,cl.refl _ m⟩
  · rintro a b x y ⟨z,m,p,q⟩ l r
    exact ⟨z,m,cl.trans p l,cl.trans q r⟩
  · exact h.heads
  · intro a b meet pa pb
    have rigid {x} (c : HasChild x false) : tag x ≠ .any := by cases x <;> simp [tag,HasChild] at c ⊢
    have down {z} (m : z ∈ g.ns) (e : HasChild z false) : child false z ∈ g.ns := by
      apply live m
      cases z <;> simp [child,HasChild,parts,self_part] at e ⊢
    by_cases eq : a = b
    · subst b
      obtain ⟨_,_,p,_⟩ := meet
      have m := down (ends _ _ p).2 pa
      exact ⟨_,m,cl.refl _ m,cl.refl _ m⟩
    obtain ⟨z,m,r,l,u⟩ := h.fork meet (rigid pa) (rigid pb) eq
    have shape := comp l m r (rigid pa)
    have pos : HasChild z false := by cases z <;> cases a <;> simp [HasChild,tag] at pa shape ⊢
    exact ⟨_,down m pos,comp.downward cl l m r (rigid pa) (.inr pa),
      comp.downward cl u m r (rigid pb) (.inr pb)⟩
  · intro k a b inv meet
    have eq := h.fixed inv meet
    subst b
    obtain ⟨_,_,p,_⟩ := meet
    exact cl.refl _ (ends _ _ p).2

theorem Direct.exact {v cs} (h : Direct v (graph cs))
    (top : ∀ {b}, (I.any,b) ∈ saturate cs → tag b = .any) :
    finiteCheck v (graph cs) = accepts v cs := by
  have ends : ∀ a b, (a,b) ∈ saturate cs → a ∈ nodes cs ∧ b ∈ nodes cs :=
    fun a b m => ((saturate_iff cs a b).mp m).valid
  have kernel := h.kernel (saturated cs) (fun p => below_node p) ends top
  apply Bool.eq_iff_iff.mpr
  rw [kernel.finite_exact ends,Pair.exact]
  exact ⟨fun ⟨ρ,s⟩ => ⟨ρ,fun x y e => s x y (kept cs e)⟩,fun ⟨ρ,s⟩ => ⟨ρ,closure s⟩⟩

theorem incompatible {cs a b} (v : Labels) (p : Shared (graph cs) a b)
    (l : tag a ≠ .any) (r : tag b ≠ .any) (no : tag a ≠ tag b) : accepts v cs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨ρ,s⟩ := (Pair.exact _ _).mp ok
  obtain ⟨x,_,e,f⟩ := p
  have pair : Holds v ρ (.joint a b) := ⟨_,closure s _ _ e,closure s _ _ f⟩
  exact no (((of_decide_eq_true pair.passes).resolve_left l).resolve_left r)

end Fresh.Interval.Rigid.Pair
