import Yulang.I145RowSymmetryFiniteC697

/-! Transport graph observations by a row map, comparing two independently
written graphs at all depths. Internal block references use their original
numbers. External references retain the relation on all approximants. -/
namespace Yulang.I145.C697.RowSymmetry

open Common (Row)
open CommonSyntax (Layer Graph)

inductive Moves (f : Row → Row) (R : α → β → Prop) : Layer Row α → Layer Row β → Prop where
  | base (b : Inference.Base) : Moves f R (.base b) (.base b)
  | bottom : Moves f R .bottom .bottom
  | top : Moves f R .top .top
  | union : Moves f R a c → Moves f R b d → Moves f R (.union a b) (.union c d)
  | inter : Moves f R a c → Moves f R b d → Moves f R (.inter a b) (.inter c d)
  | pair : R a c → R b d → Moves f R (.pair a b) (.pair c d)
  | emptyRecord : Moves f R .emptyRecord .emptyRecord
  | exactEmpty : Moves f R .exactEmpty .exactEmpty
  | record (tag : Nat) : R a c → Moves f R b d → Moves f R (.record tag a b) (.record tag c d)
  | recordDefault (tag : Nat) : Moves f R a c → R b d →
      Moves f R (.recordDefault tag a b) (.recordDefault tag c d)
  | variant (tag : Nat) : R a b → Moves f R (.variant tag a) (.variant tag b)
  | arrow (r s : Row) : R a c → R b d →
      Moves f R (.arrow a r b s) (.arrow c (f r) d (f s))
  | mask (keys : List Nat) : Moves f R a b → Moves f R (.mask keys a) (.mask keys b)

def GraphPair (f : Row → Row) (G : Graph Row α) (H : Graph Row β) (a : α) (b : β) : Prop :=
  ∀ depth, CommonSyntax.observe H depth b = finite f (CommonSyntax.observe G depth a)

theorem Moves.eval {f : Row → Row} {R : α → β → Prop}
    {a : Layer Row α} {b : Layer Row β} (rel : Moves f R a b) (depth : Nat)
    (ρ : α → T) (σ : β → T) (point : ∀ a b, R a b → σ b = finite f (ρ a)) :
    b.evalAt depth σ = finite f (a.evalAt depth ρ) := by
  induction rel generalizing depth <;> simp only [Layer.evalAt,finite]
  case recordDefault tag linked child ih =>
    cases depth <;> simp only [finite]
    · exact congrArg (CommonFinite.Ty.record _ .bottom) (ih 0)
    · apply congr (congrArg (CommonFinite.Ty.recordDefault _) (ih _))
      apply point
      assumption
  all_goals first
    | rfl
    | apply point; assumption
    | congr 1 <;> first | apply point; assumption | solve_by_elim

theorem node_link {f : Row → Row} (G : Graph Row α) (H : Graph Row β)
    (a : α) (b : β) {l : Layer Row α} {r : Layer Row β}
    (left : G a = l) (right : H b = r) (view : Moves f (GraphPair f G H) l r) :
    GraphPair f G H a b := by
  intro depth
  cases depth with
  | zero => rfl
  | succ d =>
    simp only [CommonSyntax.observe,left,right]
    exact view.eval d _ _ (fun _ _ h => h d)

inductive RefPair (R : α → β → Prop) : Nat ⊕ α → Nat ⊕ β → Prop where
  | ordinal (i : Nat) : RefPair R (.inl i) (.inl i)
  | external : R a b → RefPair R (.inr a) (.inr b)

inductive Parallel (R : α → β → Prop) : List α → List β → Prop where
  | nil : Parallel R [] []
  | cons : R a b → Parallel R as bs → Parallel R (a::as) (b::bs)

theorem Parallel.default {R : α → β → Prop} {as : List α} {bs : List β}
    (paired : Parallel R as bs) (i : Nat) (a : α) (b : β) (fallback : R a b) :
    R (as[i]?.getD a) (bs[i]?.getD b) := by
  induction paired generalizing i with
  | nil => exact fallback
  | cons head _ ih =>
    cases i with
    | zero => exact head
    | succ i => exact ih i

theorem Moves.mapped {f : Row → Row} {R : α → β → Prop} {R' : α' → β' → Prop}
    {l : Layer Row α} {r : Layer Row β} (rel : Moves f R l r) (u : α → α') (v : β → β')
    (maps : ∀ i j, R i j → R' (u i) (v j)) : Moves f R' (l.map u) (r.map v) := by
  induction rel <;> simp only [Layer.map]
  all_goals first | constructor <;> first | assumption | apply maps; assumption

theorem block_link {f : Row → Row} (G : Graph Row α) (H : Graph Row β)
    (u : Nat → α) (v : Nat → β) (ls : List (Layer Row (Nat ⊕ α))) (rs : List (Layer Row (Nat ⊕ β)))
    (left : ∀ i, G (u i) = (ls[i]?.getD .bottom).map (Sum.elim u id))
    (right : ∀ i, H (v i) = (rs[i]?.getD .bottom).map (Sum.elim v id))
    (p : Parallel (Moves f (RefPair (GraphPair f G H))) ls rs) :
    ∀ i, GraphPair f G H (u i) (v i) := by
  intro i depth
  induction depth generalizing i with
  | zero => rfl
  | succ d ih =>
    have one := p.default i .bottom .bottom (.bottom)
    have found := one.mapped (Sum.elim u id) (Sum.elim v id)
      (R' := fun a b => CommonSyntax.observe H d b = finite f (CommonSyntax.observe G d a))
      (fun _ _ h => by cases h with
        | ordinal j => exact ih j
        | external h => exact h d)
    simp only [CommonSyntax.observe,left,right]
    exact found.eval d _ _ (fun _ _ h => h)

end Yulang.I145.C697.RowSymmetry
