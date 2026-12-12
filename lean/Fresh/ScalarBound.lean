import Fresh.ScalarDecision

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono Yulang

/-- A syntactic sufficient condition for a known argument shape.
    Following local names can identify more calls than this test. -/
def explicitInput : Term → Bool
  | .num _ | .bit _ | .add _ _ | .zero _ => true
  | .bind _ _ _ | .var _ => false

def Functional (x : Scc.Output) (i : Nat) :=
  ∀ s ∈ profile x i, ∀ t ∈ profile x i, s.arg = t.arg → s = t

namespace Uses
variable {fs : Functions}

def Simple (x : Scc.Output) : Uses fs → Prop
  | .result _ => True
  | .letVal _ _ b | .apply _ _ _ b | .call _ _ _ b => b.Simple x
  | .invoke _ i a b => explicitInput a = true ∧ Functional x i ∧ b.Simple x

theorem simple_predict {x : Scc.Output} {b : Uses fs} (simple : b.Simple x)
    (is : List Nat) (cover : b.firstPath.map Prod.fst ⊆ is) (t : Facts) :
    b.predict (survey x .empty is) t ≠ .ambiguous := by
  induction b generalizing t with
  | result => intro h; contradiction
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih simple cover _
  | invoke name i a b ih =>
    obtain ⟨input,fn,tail⟩ := simple
    rw [firstPath,List.map_cons,List.cons_subset] at cover
    have entry : offered (survey x .empty is) i = profile x i := by
      rw [offered,survey_read,Index.read_empty,Option.none_or,ite_eq_left cover.1]
      rfl
    simp only [predict,entry]
    split
    · intro h; contradiction
    next s _ =>
      have next := ih tail cover.2 (t.write name (some s.out))
      cases h : b.predict (survey x .empty is) (t.write name (some s.out)) <;>
        rw [h] at next <;> first | contradiction | intro bad; contradiction
    next s u rest eq =>
      have distinct : (profile x i).Nodup :=
        (show signatures.Nodup by decide).filter _
      have nd : ((profile x i).filter (fits (shape t a))).Nodup := distinct.filter (fits (shape t a))
      rw [eq,List.nodup_cons] at nd
      have ea : ∃ c, shape t a = some c := by
        cases a <;> first | contradiction | exact ⟨_,rfl⟩
      obtain ⟨c,shapeEq⟩ := ea
      have chosen (z) (h : z ∈ s::u::rest) : z ∈ profile x i ∧ z.arg = c := by
        rw [← eq] at h
        simpa [fits,shapeEq] using List.mem_filter.mp h
      have hs := chosen s (.head _)
      have hu := chosen u (.tail _ (.head _))
      have same := fn _ hs.1 _ hu.1 (hs.2.trans hu.2.symm)
      exact False.elim (nd.1 (by rw [same]; exact .head _))

end Uses

namespace Block
variable (e : Block)

def measuredDecision (x : Scc.Output) : Meter (Result e.size) :=
  match e.prediction x with
  | .impossible => ⟨none,0,0⟩
  | .fixed r => ⟨e.attempt x r,1,0⟩
  | .ambiguous => e.body.measure x (e.attempt x) []

theorem measuredDecision_eq (x) : (e.measuredDecision x).result = e.decideRoute x := by
  rw [measuredDecision,decideRoute]
  cases e.prediction x <;> simp only [Uses.measure_eq]

theorem single_attempt {x} (h : e.prediction x ≠ .ambiguous) :
    (e.measuredDecision x).leaves ≤ 1 ∧ (e.measuredDecision x).tests = 0 := by
  rw [measuredDecision]
  cases move : e.prediction x <;> simp_all

theorem simple_bound {x} (simple : e.body.Simple x)
    (keys : List Nat) (cover : e.targets ⊆ keys) :
    (queries x e.targets).length ≤ 4 * keys.length ∧
    (e.measuredDecision x).leaves ≤ 1 ∧ (e.measuredDecision x).tests = 0 :=
  ⟨queries_le _ _ _ cover,e.single_attempt (Uses.simple_predict simple _ (List.Subset.refl _) _)⟩

end Block

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
