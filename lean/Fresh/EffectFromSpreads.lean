import Fresh.EffectFromEvaluate

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Record

def run (env : Store) (rows : Row Store) : Record → Option Store
  | .empty => some Args.empty
  | .field x a => (a.run env).map (single x)
  | .merge l r => do
    let a ← l.run env rows
    let b ← r.run env rows
    return overlay a b
  | .branch c l r => do
    let .bit b ← c.run env | none
    if b then l.run env rows else r.run env rows
  | .var x => rows x
  | .bind x l r => do
    let a ← l.run env rows
    r.run env (overlay (single x a) rows)

theorem safe {k : Nat} {le : Order k} (ok : Proper le) (e : Record) {Γ env Δ rows d}
    (ctx : Valid le Γ env) (scope : Eval.Covers (Related le) Δ rows)
    (h : e.Types le Γ Δ d) :
    ∃ v, e.run env rows = some v ∧ Related le d v := by
  induction e generalizing Δ rows d with
  | empty =>
    cases h
    exact ⟨_,rfl,fixed_rel fun _ => .none⟩
  | field x a =>
    obtain ⟨_,t,rfl⟩ := h
    obtain ⟨v,eq,b⟩ := a.safe ok ctx t
    exact ⟨single x v,by simp [run,eq],fixed_rel (single_rel b)⟩
  | merge _ _ il ir =>
    obtain ⟨_,x,_,y,rfl⟩ := h
    obtain ⟨l,e,a,p,u⟩ := il scope x
    obtain ⟨r,f,b,q,v⟩ := ir scope y
    exact ⟨overlay l r,by simp [run,e,f],_,⟨a,b,p,q,rfl⟩,overlay_rel u v⟩
  | branch c _ _ il ir =>
    obtain ⟨_,ct,g,_,x,_,y,rfl⟩ := h
    obtain ⟨_,eq,hb⟩ := c.safe ok ctx ct
    obtain ⟨b,rfl⟩ := ok.bit g hb
    cases b with
    | false =>
      obtain ⟨v,f,t,q,h⟩ := ir scope y
      exact ⟨v,by simp [run,eq,f],t,.inr q,h⟩
    | true =>
      obtain ⟨v,f,t,q,h⟩ := il scope x
      exact ⟨v,by simp [run,eq,f],t,.inl q,h⟩
  | var => exact scope _ _ h
  | bind x _ _ il ir =>
    obtain ⟨a,l,r⟩ := h
    obtain ⟨v,eq,hv⟩ := il scope l
    simp only [run,eq]
    apply ir _ r
    intro i d val
    by_cases same : x = i
    · simp [overlay,single,same] at val ⊢
      exact val ▸ hv
    · simp [overlay,single,same] at val ⊢
      exact scope _ _ val

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Record
