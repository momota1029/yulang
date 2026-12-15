import Yulang.OperationPackets

/-! Keep declaration variables free across local bindings. The result
slot is fresh, and a computed binding has one shared slot. -/
namespace Yulang.UnifiedInference.OperationPackets

open Directed OperationalTyping InfiniteOperationalCorrespondence
open Inference (Comp CompTerm TyTerm RowTerm extend extend_none extend_some fresh₀ fresh₁ lift₂)
open RecursiveEffects (SchemeEnv Scheme Formula generate BindingTyping Signatures SigRel)

variable {n : Nat} {Key Atom α : Type} {Γ : List Shape} {s : Shape}
variable {σ : Interface n Key Atom}

private def template (sigs : Signatures Key Key α) (ctx : SchemeEnv Key (Fin n) α)
    (rhs : RecursiveEffects.Expr Key Key (Fin n)) : Scheme Key (Fin n) α :=
  .and (generate sigs.lift ctx.lift rhs (CompTerm.pure (.var none)))
    (.rowLe .empty (.var none))

/-- All uses of a monomorphic binding refer to the first existential slot.
A value template instead quantifies a local slot at each lookup. -/
def constraints {Γ : List Shape} {α : Type} (describe : Atom → Packet)
    (sigs : Signatures Key Key α) (ctx : SchemeEnv Key (Fin n) α) :
    Block n Key Atom Γ s → CompTerm α → Formula Key (Fin n) α
  | .last term, out => generate sigs ctx (erase describe term) out
  | .bind stages rhs body, out =>
    let e := erase describe rhs
    if nonexpansive stages e then
      .and (.existsSlot (generate sigs.lift ctx.lift e
        (CompTerm.pure (.var none)))) (constraints describe sigs (template sigs ctx e :: ctx) body out)
    else
      let outer := RecursiveEffects.env₂ ctx
      .existsSlot (.existsSlot (.and
        (generate sigs.lift.lift outer e fresh₀)
        (.and (constraints describe sigs.lift.lift (Scheme.mono (CompTerm.pure fresh₀.ty) :: outer) body fresh₁)
          (Formula.compLe ⟨fresh₁.ty, .join fresh₀.row fresh₁.row⟩ (lift₂ out)))))

def compile [DecidableEq Key] (p : Protocol Key Atom α) (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s) :
    Scheme Key (Fin n) α :=
  Projection.propagate (constraints p.describe p.terms.lift ctx.lift block (CompTerm.var none))

abbrev Related (σ : Interface n Key Atom) (ρ : α → Comp (Model n Key))
    (ctx : SchemeEnv Key (Fin n) α) (bs : List (CoreBinding n Key)) :=
  RecursiveEffects.EnvRel (Model n Key) (rowView n Key) σ.ops ρ ctx bs

private theorem term_correct (term : Expr n Key Atom Γ s) {ρ : α → Comp (Model n Key)}
    {ctx bs} (related : Related σ ρ ctx bs)
    {sigs : Signatures Key Key α} (ok : SigRel (Model n Key) ρ sigs σ.ops) (out : CompTerm α) :
    (generate sigs ctx (erase σ.describe term) out).Holds
      (Model n Key) (rowView n Key) ρ ↔ Typing σ bs (erase σ.describe term) (out.eval (Model n Key) ρ) :=
  RecursiveEffects.generate_models_iff_typing _ _ _ _ _ _ _ _ _ related ok

/-- Declarative typing for resolved sequences. A value has at least one
pure typing, even if unused. A computation has one shared value type,
and its effects are charged once, at the binding. -/
def BlockTyping (σ : Interface n Key Atom) {Γ : List Shape} : Block n Key Atom Γ s →
    List (CoreBinding n Key) → CoreComp n Key → Prop
  | .last term, bs, c => Typing σ bs (erase σ.describe term) c
  | .bind stages rhs body, bs, c =>
    if nonexpansive stages (erase σ.describe rhs) then
      (∃ t, Typing σ bs (erase σ.describe rhs) (Comp.pure (Model n Key) t)) ∧
      BlockTyping σ body (.poly (erase σ.describe rhs) bs :: bs) c
    else
      ∃ a b : CoreComp n Key, Typing σ bs (erase σ.describe rhs) a ∧
        BlockTyping σ body (.mono (Comp.pure (Model n Key) a.1) :: bs) b ∧
        Comp.le (Model n Key) (b.1, (Model n Key).join a.2 b.2) c

private theorem constraints_exact (block : Block n Key Atom Γ s)
    {ρ : α → Comp (Model n Key)} {ctx bs} (related : Related σ ρ ctx bs)
    {sigs : Signatures Key Key α} (ok : SigRel (Model n Key) ρ sigs σ.ops) (out : CompTerm α) :
    (constraints σ.describe sigs ctx block out).Holds (Model n Key) (rowView n Key) ρ ↔
      BlockTyping σ block bs (out.eval (Model n Key) ρ) := by
  induction block generalizing α ρ ctx bs with
  | last term => exact term_correct term related ok out
  | bind stages rhs body ih =>
      simp only [constraints, BlockTyping]
      split
      · have valueTyping (c : Comp (Model n Key)) :
            (generate sigs.lift ctx.lift (erase σ.describe rhs)
              (CompTerm.pure (.var none))).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
            Typing σ bs (erase σ.describe rhs) (Comp.pure (Model n Key) c.1) := by
          simpa only [CompTerm.eval_pure, TyTerm.eval, extend_none] using
            term_correct rhs (related.lift c) (ok.lift c) (CompTerm.pure (.var none))
        have poly (c : Comp (Model n Key)) :
            (template sigs ctx (erase σ.describe rhs)).Holds (Model n Key) (rowView n Key) (extend ρ c) ↔
              Binding σ (.poly (erase σ.describe rhs) bs) c := by
          simp only [template, Formula.Holds, valueTyping, RowTerm.eval, extend_none,
            Binding, BindingTyping.poly_iff]
        simp only [Formula.Holds]
        refine and_congr ?_ (ih (related.cons poly) ok out)
        exact ⟨fun ⟨c, h⟩ => ⟨c.1, (valueTyping c).mp h⟩,
          fun ⟨t, h⟩ => ⟨Comp.pure (Model n Key) t, (valueTyping _).mpr h⟩⟩
      · simp only [Formula.Holds]
        refine exists_congr fun a => exists_congr fun b => ?_
        have lifted := (related.lift a).lift b
        have first := term_correct rhs lifted ((ok.lift a).lift b) fresh₀
        have rest := ih (lifted.mono (CompTerm.pure fresh₀.ty)) ((ok.lift a).lift b) fresh₁
        simp only [fresh₀, fresh₁, CompTerm.var,
          TyTerm.eval, extend_none, extend_some, CompTerm.eval, RowTerm.eval] at first rest
        refine and_congr first (and_congr rest ?_)
        simp [Formula.compLe, Formula.Holds, Comp.le, CompTerm.eval, CompTerm.var,
          CompTerm.rename, fresh₀, fresh₁, lift₂, TyTerm.eval, RowTerm.eval, Function.comp_def]


theorem compile_exact [DecidableEq Key] (p : Protocol Key Atom α)
    (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → CoreComp n Key) (result : CoreComp n Key) (bs : List (CoreBinding n Key))
    (related : Related (p.eval ρ) ρ ctx bs) :
    Instance (compile p ctx block) ρ result ↔ BlockTyping (p.eval ρ) block bs result := by
  have ok : SigRel (Model n Key) ρ p.terms (p.eval ρ).ops := fun _ => rfl
  unfold Instance compile
  refine (Projection.propagate_exact _ (extend (m := Model n Key) ρ result)).trans ?_
  exact constraints_exact block (related.lift result) (ok.lift result) (CompTerm.var none)

/-- One operation at the empty lexical environment. The payload is checked
even when the caller discards the result and allows every effect. -/
def send [DecidableEq Key] (p : Protocol Key Atom α) (key : Key) (v : Atom) :
    Scheme Key (Fin n) α :=
  compile (Γ := []) p [] (.last (.request key (.lit v)))

theorem send_bounds [DecidableEq Key] (p : Protocol Key Atom α)
    (ρ : α → CoreComp n Key) (key : Key) (v : Atom) (c : CoreComp n Key)
    (ok : Instance (send p key v) ρ c) :
    Fits ((p.eval ρ).input key) (p.describe v) ∧
    StructuralBase.Subtype InfiniteRowHygiene.Included ((p.eval ρ).output key) c.1 ∧
    c.2 (raw key) := by
  have typed := (compile_exact (Γ := []) p [] (.last (.request key (.lit v))) ρ c []
    (RecursiveEffects.EnvRel.nil _ _ _ _)).mp ok
  change Typing (p.eval ρ) [] (.request key (p.describe v).term) c at typed
  cases typed with
  | request payload sub row =>
    exact ⟨literal _ payload, sub, row _ (Or.inr (.inl rfl))⟩

/-- A structured request can have a response completely different
from its input. The key, response and surrounding assignment are free. -/
theorem record_send [DecidableEq Key] (ρ : α → CoreComp n Key)
    (key : Key) (field : Nat) (tag : Inference.Base) (response : TyTerm α) :
    let p : Protocol Key Packet α :=
      ⟨id, fun _ => .record field (.base tag) .emptyRecord, fun _ => response⟩
    Instance (send p key (.field field (.scalar tag) .empty)) ρ
      ((p.eval ρ).output key, (RecursiveRows.algebra n Key).head key) := by
  intro p
  apply (compile_exact (Γ := []) p [] (.last (.request key (.lit (.field field (.scalar tag) .empty))))
    ρ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr
  apply RecursiveEffects.Typing.request (er := InfiniteRowHygiene.emptyRow)
  · apply RecursiveEffects.Typing.record (m := Model n Key)
      (a := (.base tag, InfiniteRowHygiene.emptyRow))
      (b := (.emptyRecord, InfiniteRowHygiene.emptyRow))
    · exact .lit ⟨.refl _, fun _ => id⟩
    · exact .emptyRecord ⟨.refl _, fun _ => id⟩
    · exact .refl _
    · exact ⟨.refl _, fun _ h => h.elim id id⟩
  · exact .refl _
  · exact fun _ h => h.elim (fun z => z.elim) (fun z => z.elim id (fun w => w.elim))

end Yulang.UnifiedInference.OperationPackets
