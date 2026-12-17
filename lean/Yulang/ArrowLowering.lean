import Yulang.ArrowGroups

/-!
Run the resolved code of §6 with actual objects in operation packets.
The packet description of a literal fixes its static erasure. For example,
a scalar literal is kept unchanged by `scalars`. A structured literal
requires its component terms, since a packet description alone forgets
their values. This translation removes layout annotations, but does not
change the generated scheme or recompute the nonexpansiveness of a block.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Lowering

open OperationalTyping (Expr Shape)
open InfiniteOperationalCorrespondence (CoreType CoreComp CoreBinding Model)
open InfiniteRowHygiene (emptyRow)
open OperationPackets (Packet Protocol Related Interface BlockTyping Typing)
open RecursiveExecution (Ctx Code Stage pureType partUsing inferUsing)
open Inference (Comp extend)
open FieldInference (Layout)

variable {n : Nat} {Key Atom α : Type} {s : Shape} {Γ : List Shape}

/-- A literal expansion only needs to preserve the packet term. In
particular, no hypothesis about the execution of an operation is needed. -/
structure Literals (M : Machine n Key Atom) (describe : Atom → Packet) where
  render : Atom → Term n Key Atom
  exact : ∀ a, (render a).erase M.tag = (describe a).term

variable {M : Machine n Key Atom} {describe : Atom → Packet}

def scalars (h : ∀ a, describe a = .scalar (M.tag a)) : Literals M describe where
  render := .lit
  exact a := by rw [h]; rfl

def lower (l : Literals M describe) {Γ : List Shape} {s : Shape} : Expr n Key Atom Γ s → Term n Key Atom
  | .var i => .var (OperationalCorrespondence.varIndex i)
  | .lit v => l.render v
  | .lam _ body => .lam (lower l body)
  | .app f x => .app (lower l f) (lower l x)
  | .pair x y => .pair (lower l x) (lower l y)
  | .fst x => .fst (lower l x)
  | .snd x => .snd (lower l x)
  | .letE rhs body => .letE (lower l rhs) (lower l body)
  | .request k x => .request k (lower l x)
  | .boundary b x => .boundary b (lower l x)
  | .handler k _ x y z => .handler k (lower l x) (lower l y) (lower l z)
  | .widen _ x => lower l x

theorem erase_lower (l : Literals M describe) (e : Expr n Key Atom Γ s) :
    (lower l e).erase M.tag = OperationPackets.erase describe e := by
  induction e <;> simp only [lower, Term.erase, OperationPackets.erase, l.exact, *]

def program (l : Literals M describe) {Γ : List Shape} {s : Shape} : Code n Key Atom Γ s → Program n Key Atom
  | .finish e => .finish (lower l e)
  | .group rhs tail => .group (lower l rhs) (program l tail)

private theorem lower_cast (l : Literals M describe) {a b : Layout}
    (e : Expr n Key Atom Γ a.shape) (h : a = b) :
    lower l (cast (congrArg (fun u : Layout => Expr n Key Atom Γ u.shape) h) e) =
      lower l e := by cases h; rfl

variable [DecidableEq Key] {k : Nat} {σ : Interface n Key Atom}
    {bs : List (CoreBinding n Key)} {env : List (Job n Key Atom)} {c : CoreComp n Key}

private theorem expr (l : Literals M σ.describe) (e : Expr n Key Atom Γ s)
    (typed : Typing σ bs (OperationPackets.erase σ.describe e) c)
    (inputs : Supplies M σ k bs env) :
    Safe M σ k c (.eval (lower l e) env) :=
  term _ (by rw [erase_lower]; exact typed) inputs

/-- A staged partial application can be generalized even when it isn't
a syntactic value. Follow one evaluation for all its admissible types. -/
theorem block (l : Literals M σ.describe) (body : Block n Key Atom Γ s)
    (typed : BlockTyping σ body bs c) (inputs : Supplies M σ k bs env) :
    Safe M σ k c (.eval (lower l (code body)) env) := by
  induction body generalizing k c bs env with
  | last e => exact expr l e typed inputs
  | bind stages rhs body ih =>
    cases k with
    | zero => exact zero
    | succ k =>
      have now := inputs.shorten (Nat.le_succ k)
      rw [code, lower]
      apply (step (by rw [next, enter])).mpr
      rw [BlockTyping] at typed
      split at typed
      · obtain ⟨⟨t,one⟩,rest⟩ := typed
        apply share (P := fun a => Typing σ bs (OperationPackets.erase σ.describe rhs) (a,emptyRow))
          one (fun _ proof => expr l rhs proof now)
        intro i hi v all
        apply ih rest
        apply (now.shorten (by omega)).cons
        intro d allowed
        cases allowed with
        | poly ok _ => exact Member.value (all _ ok)
      · obtain ⟨a,b,first,rest,le⟩ := typed
        apply Safe.widen _ le
        refine (expr l rhs first now).bind (fun _ _ _ => rfl) (fun _ => Or.inl) ?_
        intro i hi v ok
        exact (ih rest ((now.shorten (by omega)).add (ok.shorten (by omega)))).widen
          ⟨.refl _, fun _ => Or.inr⟩

variable {p : Protocol Key Atom α} {ρ : α → CoreComp n Key}
    {ctx : Ctx n Key α} {layouts : List Layout} {stage : Stage n Key Atom}
    {depth : Nat} {δ : RecursiveExecution.Decls n Key Atom}

private theorem component (l : Literals M p.describe) {src : FieldInference.Program n Key Atom}
    {out : FieldInference.Artifact n Key Atom layouts α}
    (ok : partUsing stage depth δ p src layouts ctx = some out)
    (typed : Instance out.scheme ρ c)
    (related : Related (p.eval ρ) ρ ctx bs) (inputs : Supplies M (p.eval ρ) k bs env) :
    Safe M (p.eval ρ) k c (.eval (lower l out.code) env) := by
  unfold partUsing at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨part,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact block l part.block ((OperationPackets.compile_exact p _ _ _ _ _ related).mp typed) inputs
  · contradiction

private theorem unroll (l : Literals M p.describe) {rhs : FieldInference.Term n Key Atom}
    {layout : Layout} {out : FieldInference.Artifact n Key Atom (layout :: layouts) (Option α)}
    (ok : partUsing stage (depth+1) δ (p.rename some) (.last rhs) (layout :: layouts)
      (RecursiveExecution.inside ctx) = some out)
    (typed : Instance (RecursiveExecution.tie out.scheme) ρ c)
    (related : Related (p.eval ρ) ρ ctx bs) (inputs : Supplies M (p.eval ρ) k bs env) :
    Safe M (p.eval ρ) k (pureType c.1) (.fix (lower l out.code) env) := by
  have inner : Related ((p.rename some).eval (extend (m := Model n Key) ρ c))
      (extend ρ c) (RecursiveExecution.inside ctx) (.mono (pureType c.1) :: bs) := by
    rw [Protocol.lift]
    exact (related.lift c).mono (.pure (.var none))
  induction k with
  | zero => exact zero
  | succ k ih =>
    apply (step rfl).mpr
    have now := inputs.shorten (Nat.le_succ k)
    have use := component (k := k) (p := p.rename some) l ok
      ((RecursiveExecution.tie_exact _ _ _).mp typed) inner
      (env := .fix (lower l out.code) env :: env)
    rw [Protocol.lift] at use
    exact use (now.mono (ih now))

/-- The safety theorem uses the recursive *artifact's* scheme directly.
All choices of the layout stage and all captured bindings are quantified.
No second type check of the translated program is assumed. -/
theorem safe (l : Literals M p.describe) {src : RecursiveExecution.Program n Key Atom}
    {out : RecursiveExecution.Artifact n Key Atom layouts α}
    (ok : inferUsing stage depth δ p layouts ctx src = some out)
    (typed : Instance out.scheme ρ c)
    (related : Related (p.eval ρ) ρ ctx bs) (inputs : Supplies M (p.eval ρ) k bs env) :
    Safe M (p.eval ρ) k c (.code (program l out.code) env) := by
  induction src generalizing k depth layouts ctx bs env with
  | finish body =>
    rw [inferUsing] at ok
    obtain ⟨part,built,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    cases k with
    | zero => exact zero
    | succ k =>
      exact (step rfl).mpr (component l built typed related (inputs.shorten (Nat.le_succ k)))
  | group layout rhs tail ih =>
    rw [inferUsing] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨group,built,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i same
      obtain ⟨more,rest,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      obtain ⟨⟨x,fixed⟩,client⟩ := (RecursiveExecution.combine_exact _ _ _ _).mp typed
      have one := (RecursiveJudgment.tie_iff related built same x).mp fixed
      obtain ⟨b,offers⟩ := RecursiveJudgment.offers_exists (p.eval ρ) ⟨_,one⟩
      have extended := RecursiveJudgment.related_group related built same offers
      cases k with
      | zero => exact zero
      | succ k =>
        have now := inputs.shorten (Nat.le_succ k)
        apply (step rfl).mpr
        refine share (P := RecursiveJudgment.Family stage depth δ (p.eval ρ) layouts bs layout rhs)
          one ?_ ?_
        · intro t member
          have tied := (RecursiveJudgment.tie_iff related built same (pureType t)).mpr member
          rw [lower_cast l group.code same]
          exact unroll l built tied related now
        · intro i hi v all
          apply ih rest client extended
          apply (now.shorten (by omega)).cons
          intro d bind
          obtain ⟨u,hu,sub⟩ := (offers d).mp bind
          have atType : Safe M (p.eval ρ) i (pureType u) (.value v) := Member.value (all u hu)
          exact atType.widen sub
    · contradiction

end Yulang.UnifiedInference.ArrowPackets.Lowering
