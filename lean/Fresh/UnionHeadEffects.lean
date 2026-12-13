import Fresh.UnionHeadEval

/-! Recover method selection, closed rows and handler emission at their
    original sites, before head discovery and impossible-arm adapters. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads

def Raw.Effects : Raw → Prop
  | .read _ | .make _ _ _ none => True
  | .scalar e | .make _ _ _ (some e) | .jump _ _ e | .abort _ e => e.Effects
  | .bind a b => a.Effects ∧ b.Effects
  | .branch _ e a b => e.Effects ∧ a.Effects ∧ b.Effects
  | .cases _ _ _ a => a.Effects


theorem Raw.effects {m s a r u ns} (ok : (Raw.lower m s a).Check m.catalog r u ns) :
    a.Effects := by
  induction a generalizing ns with
  | read => trivial
  | scalar => exact Typed.effects ok
  | make _ _ _ arg =>
    cases arg with
    | none => trivial
    | some => exact Typed.effects ok.1
  | jump | abort => exact Typed.effects ok.1
  | bind _ _ left right => exact ⟨left ok.1,right ok.2⟩
  | branch _ _ _ _ left right =>
    exact ⟨Typed.effects ok.1,left (adapt_check ok.2.2.1),right (adapt_check ok.2.2.2.1)⟩
  | cases _ _ _ _ ih => exact ih (adapt_check ok.1)

def Source.Effects (m : Source) := ∀ i ∈ m.names, (m.defs i).body.Effects

theorem Source.effects {m : Source} {s r} (ok : (m.lower s).Solution r) : m.Effects := by
  intro i mem
  obtain ⟨_,typed⟩ := (ok i mem).1
  exact Raw.effects (m := m) (s := s) (typed.1 i ((m.lower s).deps.self mem))

end Fresh.Interval.UnionFlow.Returns.Heads
