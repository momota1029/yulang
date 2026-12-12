import Fresh.IntervalRigidSolver

/-!
A finite expansion of a span, before replacing repeated subtrees by
references. This derivation is only a proof object. A solution gives
a finite expansion even before invariant propagation stabilizes.
-/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

abbrev Key (g : Graph) := {s : Span // s ∈ g.space}

def start (g : Graph) (a : I) : Key g := ⟨g.span a,span_possible _ _⟩

def follow (g : Graph) (s : Span) (neg : Bool) : Key g := ⟨g.step s neg,step_possible _ _ _⟩

inductive Head (g : Graph) where
  | leaf (t : Input)
  | field (k : String) (eqs : Constraints) (child : Key g)
  | arr (arg out : Key g)

def view (v : Labels) (g : Graph) (s : Span) : Head g :=
  match s.hi with
  | .atom b :: _ => .leaf (.atom b)
  | .field k a :: us =>
    if v k then .field k (equate (.field k a) us) (start g a)
    else .field k [] (follow g s false)
  | .arr .. :: _ => .arr (follow g s true) (follow g s false)
  | _ => .leaf .any

def wrap (k : String) (es : Constraints) (r : Draft) : Draft :=
  ⟨.field k r.val,es ++ r.extra⟩

def arrowDraft (a b : Draft) : Draft := ⟨.arr a.val b.val,a.extra ++ b.extra⟩

inductive Full (v : Labels) (g : Graph) : Span → Draft → Prop where
  | leaf : view v g s = .leaf t → Full v g s ⟨t,[]⟩
  | field {a : Key g} : view v g s = .field k es a → Full v g a.val r →
      Full v g s (wrap k es r)
  | arr {a b : Key g} : view v g s = .arr a b → Full v g a.val r → Full v g b.val u →
      Full v g s (arrowDraft r u)

variable {v : Labels} {g : Graph} {ρ : Assignment} {s : Span} {x : Input} {r u : Draft}

theorem expand {s : Span} {x : Input} (ok : Sat v g.edges ρ) (fit : Fits v ρ g s x) : ∃ d, Full v g s d := by
  cases eq : s.hi with
  | nil => exact ⟨_,.leaf (by rw [view,eq])⟩
  | cons b bs =>
    have hb : b ∈ s.hi := by simp [eq]
    obtain ⟨same,live⟩ := fit.weak.upper hb
    have step := fit.step ok live
    cases b <;> cases x <;> simp [head,tag] at same live
    · exact ⟨_,.leaf (by rw [view,eq])⟩
    · rename_i k a l t
      subst l
      cases inv : v k with
      | true =>
        have point := fit.fixed inv hb
        rw [I.read,Input.field.injEq] at point
        have f := root ok a
        rw [point.2] at f
        obtain ⟨d,done⟩ := expand ok f
        exact ⟨_,.field (a := start g a) (by rw [view,eq]; simp only [inv,↓reduceIte]; rfl) done⟩
      | false =>
        obtain ⟨d,done⟩ := expand ok step.1
        exact ⟨_,.field (a := follow g s false) (by rw [view,eq]; simp only [inv,↓reduceIte,Bool.false_eq_true]; rfl) done⟩
    · obtain ⟨a,da⟩ := expand ok step.2
      obtain ⟨b,db⟩ := expand ok step.1
      exact ⟨_,.arr (a := follow g s true) (b := follow g s false) (by rw [view,eq]) da db⟩
termination_by sizeOf x
decreasing_by
  all_goals subst_vars; simp [arg,out]; omega

theorem Full.unique (l : Full v g s r) (h : Full v g s u) : r = u := by
  induction l generalizing u with
  | leaf eq => cases h <;> simp_all
  | field eq _ ih =>
    cases h with
    | field eq' sub =>
      rw [eq,Head.field.injEq] at eq'
      obtain ⟨rfl,rfl,rfl⟩ := eq'
      rw [ih sub]
    | _ => simp_all
  | arr eq _ _ ia ib =>
    cases h with
    | arr eq' a b =>
      rw [eq,Head.arr.injEq] at eq'
      obtain ⟨rfl,rfl⟩ := eq'
      rw [ia a,ib b]
    | _ => simp_all

def Avoid (v : Labels) (g : Graph) (seen : List Span) (r : Draft) :=
  ∀ t ∈ seen, ∀ d, Full v g t d → sizeOf r.val < sizeOf d.val

theorem Full.fresh (h : Full v g s r) {seen} (safe : Avoid v g seen r) : s ∉ seen :=
  fun m => Nat.lt_irrefl _ (safe _ m _ h)

theorem Full.descend (h : Full v g s r) {seen} (safe : Avoid v g seen r)
    (lt : sizeOf u.val < sizeOf r.val) : Avoid v g (s::seen) u := by
  intro t m d child
  rcases List.mem_cons.mp m with rfl | old
  · rwa [h.unique child] at lt
  · exact Nat.lt_trans lt (safe _ old _ child)

private def replay (d : Key g → Draft) : Head g → Draft
  | .leaf t => ⟨t,[]⟩
  | .field k es a => wrap k es (d a)
  | .arr a b => arrowDraft (d a) (d b)

private theorem unroll (v : Labels) (g : Graph) (s : Span) (m : s ∈ g.space)
    (seen : List Span) (fresh : s ∉ seen) :
    walk v g seen s m =
      replay (fun a => walk v g (s::seen) a.val a.property) (view v g s) := by
  rw [walk,ite_eq_right fresh,view]
  cases s.hi with
  | nil => rfl
  | cons b bs =>
    cases b <;> try rfl
    rename_i k a
    cases inv : v k <;> simp [inv,replay,wrap,start,follow]

theorem Full.walk_eq (h : Full v g s r) (m : s ∈ g.space) (seen)
    (safe : Avoid v g seen r) : walk v g seen s m = r := by
  induction h generalizing seen with
  | leaf eq =>
    rw [unroll _ _ _ _ _ ((Full.leaf eq).fresh safe),eq,replay]
  | field eq sub ih =>
    have parent := Full.field eq sub
    rw [unroll _ _ _ _ _ (parent.fresh safe),eq,replay,ih _ _ (parent.descend safe
      (by simp [wrap]; omega))]
  | arr eq a b ia ib =>
    have parent := Full.arr eq a b
    rw [unroll _ _ _ _ _ (parent.fresh safe),eq,replay,ia _ _ (parent.descend safe
      (by simp [arrowDraft]; omega)),ib _ _ (parent.descend safe (by simp [arrowDraft]; omega))]

theorem complete {a : I} (ok : Sat v g.edges ρ) :
    Full v g (g.span a) (entry v g a) := by
  obtain ⟨r,h⟩ := expand ok (root ok a)
  rw [entry,h.walk_eq _ _ (by simp [Avoid])]
  exact h

end Fresh.Interval.Rigid.Memo
