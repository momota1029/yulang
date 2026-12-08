import Goal.AliasScope

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasScope

open AliasVariables TypingLayer

private def ForwardGoal (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : Expr),
    erase positions source = some target → Forwards enums src dst positions →
    ∀ {p : Polarity} {t : Ty Empty p},
      LocalTyping enums src source t → LocalTyping enums dst target t

private def FieldsForwardGoal (source : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : List (Nat × Expr)),
    eraseFields positions source = some target → Forwards enums src dst positions →
    ∀ {r : RecordTy Empty .producer},
      FieldsTyping enums src source r → FieldsTyping enums dst target r

private def ArmsForwardGoal (source : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : List (Pattern × Expr)),
    eraseArms positions source = some target → Forwards enums src dst positions →
    ∀ {input output : MonoTy},
      ArmsTyping enums src input source output → ArmsTyping enums dst input target output

/-- Every declarative type of a successfully rewritten source remains a
type after rewriting. The monomorphic let rule is included, not discarded. -/
theorem forward (source : Expr) : ForwardGoal source := by
  apply Expr.rec (motive_1 := ForwardGoal) (motive_2 := FieldsForwardGoal)
    (motive_3 := ArmsForwardGoal)
    (motive_4 := fun p => ForwardGoal p.2)
    (motive_5 := fun p => ForwardGoal p.2) (t := source)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i enums src dst positions target done mapped p ty typed
    cases head : positions[i]? with
    | none => simp [erase, head] at done
    | some point =>
      simp [erase,head] at done
      subst target
      exact mapped i point p ty head typed
  case lit =>
    intro v enums src dst positions target done mapped p ty typed
    simp [erase] at done
    subst target
    apply TypingLayer.map typed dst (.lit v)
    intro p u raw
    cases raw with
    | literal v => exact LiteralLet.literalTyped enums dst v
    | other impossible _ => exact False.elim impossible
  case lam =>
    intro body ih enums src dst positions target done mapped p ty typed
    cases read : erase (underLambda positions) body with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed dst (.lam next)
      intro p u raw
      cases raw with
      | lambda previous =>
        exact LocalTyping.lam (ih enums _ _ _ _ read (pushForwards mapped _) previous)
      | other impossible _ => exact False.elim impossible
  case app =>
    intro fn arg hfn harg enums src dst positions target done mapped p ty typed
    cases f : erase positions fn <;> cases a : erase positions arg <;> simp [erase,f,a] at done
    rename_i fn' arg'
    subst target
    apply TypingLayer.map typed dst (.app fn' arg')
    intro p u raw
    cases raw with
    | applyE known need => exact LocalTyping.app (hfn enums _ _ _ _ f mapped known) (harg enums _ _ _ _ a mapped need)
    | other impossible _ => exact False.elim impossible
  case letE =>
    intro rhs body rightIH bodyIH enums src dst positions target done mapped p ty typed
    cases isAlias : aliasIndex rhs with
    | some i =>
      have original := aliasIndex_exact rhs i isAlias
      subst rhs
      cases head : positions[i]? with
      | none => simp [erase,aliasIndex,head] at done
      | some point =>
        have next : erase (point::positions) body = some target := by simpa [erase,aliasIndex,head] using done
        apply TypingLayer.map typed dst target
        intro p u raw
        cases raw with
        | valueLet _ _ old =>
          exact bodyIH enums _ _ _ _ next (aliasForwards mapped head) old
        | monoLet orig old =>
          exact bodyIH enums _ _ _ _ next (monoForwards mapped head orig) old
        | other impossible _ => exact False.elim impossible
    | none =>
      cases r : erase positions rhs <;> cases b : erase (underLambda positions) body <;>
        simp [erase,isAlias,r,b] at done
      rename_i rhs' body'
      by_cases restriction : rhs.isValue = rhs'.isValue
      · simp [restriction] at done
        subst target
        apply TypingLayer.map typed dst (.letE rhs' body')
        intro p u raw
        have usesRhs : ∀ {q : Polarity} {t : Ty Empty q}, LocalTyping enums src rhs t →
            LocalTyping enums dst rhs' t := rightIH enums src dst positions rhs' r mapped
        cases raw with
        | valueLet val lhs old =>
          exact LocalTyping.letValue (restriction.symm.trans val) (usesRhs (q := .producer) lhs)
            (bodyIH enums _ _ _ _ b (pushPolyForwards mapped usesRhs) old)
        | monoLet lhs old =>
          exact LocalTyping.letMono (usesRhs (q := .producer) lhs)
            (bodyIH enums _ _ _ _ b (pushForwards mapped _) old)
        | other impossible _ => exact False.elim impossible
      · simp [restriction] at done
  case record =>
    intro fs ih enums src dst positions target done mapped p ty typed
    cases read : eraseFields positions fs with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed dst (.record next)
      intro p u raw
      cases raw with
      | recordE rows => exact LocalTyping.record (ih enums _ _ _ _ read mapped rows)
      | other impossible _ => exact False.elim impossible
  case field =>
    intro base label ih enums src dst positions target done mapped p ty typed
    cases read : erase positions base with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed dst (.field next label)
      intro p u raw
      cases raw with
      | fieldE h => exact LocalTyping.field (ih enums _ _ _ _ read mapped h)
      | other impossible _ => exact False.elim impossible
  case ctor =>
    intro family tag enums src dst pos target done mapped p ty typed
    simp [erase] at done
    subst target
    exact TypingLayer.ctor_context typed dst
  case caseE =>
    intro source arms sIH aIH enums src dst pos target done mapped p t typed
    cases closer : erase pos source <;> cases branches : eraseArms pos arms <;> simp [erase,closer,branches] at done
    subst target
    apply TypingLayer.map typed dst _
    intro q u raw
    cases raw with
    | caseDirect before nonempty cover bodies =>
      have patterns := erased_patterns pos arms _ branches
      exact ClosedCase.localTypingWithCover ⟨[],enums⟩ dst _ _ _ _ (same_patterns_nonempty patterns nonempty)
        (ClosedCase.covered_relabel_bodies patterns cover)
        (sIH enums _ _ _ _ closer mapped before) (aIH enums _ _ _ _ branches mapped bodies)
    | other impossible _ => exact False.elim impossible
  case nil =>
    intro enums src dst positions target done mapped row typed
    simp [eraseFields] at done
    subst target
    cases typed
    exact FieldsTyping.nil
  case cons =>
    intro head tail headIH tailIH enums src dst positions target done mapped row typed
    rcases head with ⟨label,e⟩
    cases h : erase positions e <;> cases t : eraseFields positions tail <;> simp [eraseFields,h,t] at done
    rename_i next rest
    subst target
    cases typed with
    | cons before later =>
      exact FieldsTyping.cons (headIH enums _ _ _ _ h mapped before) (tailIH enums _ _ _ _ t mapped later)
  case nil =>
    intro enums src dst positions target done mapped input out typed
    simp [eraseArms] at done
    subst target
    exact ArmsTyping.nil
  case cons =>
    intro head tail headIH tailIH enums src dst positions target done mapped input out typed
    rcases head with ⟨pat,body⟩
    cases h : erase (underMany (binderCount pat) positions) body <;>
      cases t : eraseArms positions tail <;> simp [eraseArms,h,t] at done
    subst target
    cases typed with
    | cons ready first later =>
      have len := matches_length ready
      exact ArmsTyping.cons ready (headIH enums _ _ _ _ h
        (by rw [← len]; exact pushManyForwards mapped _) first) (tailIH enums _ _ _ _ t mapped later)
  case mk => intro _ _ ih; exact ih
  case mk => intro _ e ih; exact ih

end Yulang.Goal.AliasScope
