import Fresh.EffectDefaultSyntax

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

variable {k : Nat} {le : Order k}

/-- Signatures contain no type variables in this fragment. -/
def Op.replyTy (k : Nat) : Op → Ref k
  | .number _ => int
  | .flag _ => bool

theorem Op.holds (o : Op) (answer : o.Reply) (ok : Proper le) :
    Holds le (o.replyTy k) (o.value answer) := by
  cases o <;> exact ok.refl _

namespace Rhs

def Types (le : Order k) (Γ : Context k) : Rhs → Ref k → Prop
  | .pure e, t => e.Types le Γ t
  | .ask o p x rest, t => ∃ u, p.Types le Γ u ∧ le u int ∧
      rest.Types le (put Γ x (o.replyTy k)) t

theorem exact (e : Rhs) (le : Order k) (Γ t) :
    e.erase.Types le Γ t ↔ e.Types le Γ t := by
  induction e generalizing Γ t with
  | pure => rfl
  | ask o p x rest ih =>
    constructor
    · rintro ⟨v,⟨_,⟨u,h,sub,rfl⟩,typeV⟩,tail⟩
      refine ⟨u,h,sub,?_⟩
      have eq : v = o.replyTy k := by cases o <;> exact typeV
      subst v
      exact (ih ..).mp tail
    · rintro ⟨u,h,sub,tail⟩
      exact ⟨o.replyTy k,⟨bool,⟨u,h,sub,rfl⟩,by cases o <;> rfl⟩,(ih ..).mpr tail⟩

theorem default_exact (le : Order k) (Γ) (d : Option Rhs) (t) :
    Option.Rel (Term.Types le Γ) (d.map erase) t ↔ Option.Rel (Types le Γ) d t := by
  cases d <;> cases t <;> simp [exact]

theorem safe (e : Rhs) (ok : Proper le) {Γ env t row}
    (ctx : Valid le Γ env) (h : e.Types le Γ t) (bound : e.events ⊆ row) :
    Tree.Safe row (Holds le t) (e.run env) := by
  induction e generalizing Γ env with
  | pure e =>
    obtain ⟨v,runE,mem⟩ := e.safe ok ctx h
    rw [run,runE]
    exact mem
  | ask o p x rest ih =>
    obtain ⟨u,ty,sub,tail⟩ := h
    obtain ⟨v,runP,mem⟩ := p.safe ok ctx ty
    obtain ⟨i,rfl⟩ := ok.num sub mem
    rw [run,runP]
    exact ⟨bound (.head _),fun a => ih (extend ctx (o.holds a ok)) tail
      (fun _ hit => bound (.tail _ hit))⟩

end Rhs

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
