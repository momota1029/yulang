import Goal.AliasForward

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasScope

open AliasVariables TypingLayer

private def BackwardGoal (source : Expr) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : Expr),
    erase positions source = some target →
    positions.length = src.length → AllLive enums src →
    Backwards enums src dst positions →
    ∀ {p : Polarity} {t : Ty Empty p}, LocalTyping enums dst target t → LocalTyping enums src source t

private def FieldsBackwardGoal (source : List (Nat × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : List (Nat × Expr)),
    eraseFields positions source = some target →
    positions.length = src.length → AllLive enums src →
    Backwards enums src dst positions →
    ∀ {r : RecordTy Empty .producer}, FieldsTyping enums dst target r → FieldsTyping enums src source r

private def ArmsBackwardGoal (source : List (Pattern × Expr)) : Prop :=
  ∀ (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) (target : List (Pattern × Expr)),
    eraseArms positions source = some target → positions.length = src.length → AllLive enums src →
    Backwards enums src dst positions →
    ∀ {input output : MonoTy},
      ArmsTyping enums dst input target output → ArmsTyping enums src input source output

/-- Reintroducing each scope-checked alias uses the original value-let rule,
and therefore does not identify independently instantiated variable uses. -/
theorem backward (source : Expr) : BackwardGoal source := by
  apply Expr.rec (motive_1 := BackwardGoal) (motive_2 := FieldsBackwardGoal)
    (motive_3 := ArmsBackwardGoal)
    (motive_4 := fun p => BackwardGoal p.2)
    (motive_5 := fun p => BackwardGoal p.2) (t := source)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i enums src dst positions target done len live mapped p ty typed
    cases head : positions[i]? with
    | none => simp [erase,head] at done
    | some point =>
      simp [erase,head] at done
      subst target
      exact mapped i point p ty head typed
  case lit =>
    intro v enums src dst positions target done len live mapped p ty typed
    simp [erase] at done
    subst target
    apply TypingLayer.map typed src (.lit v)
    intro p u raw
    cases raw with
    | literal v => exact LiteralLet.literalTyped enums src v
    | other impossible _ => exact False.elim impossible
  case lam =>
    intro body ih enums src dst positions target done len live mapped p ty typed
    cases read : erase (underLambda positions) body with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed src (.lam body)
      intro p u raw
      cases raw with
      | lambda previous =>
        exact LocalTyping.lam (ih enums _ _ _ _ read (by simp [len]) (liveCons live (parameterLives enums _))
          (pushBackwards mapped _) previous)
      | other impossible _ => exact False.elim impossible
  case app =>
    intro fn arg hfn harg enums src dst positions target done len live mapped p ty typed
    cases f : erase positions fn <;> cases a : erase positions arg <;> simp [erase,f,a] at done
    subst target
    apply TypingLayer.map typed src (.app fn arg)
    intro p u raw
    cases raw with
    | applyE known need =>
      exact LocalTyping.app (hfn enums _ _ _ _ f len live mapped known)
        (harg enums _ _ _ _ a len live mapped need)
    | other impossible _ => exact False.elim impossible
  case letE =>
    intro rhs body rightIH bodyIH enums src dst positions target done len live mapped p ty typed
    cases isAlias : aliasIndex rhs with
    | some i =>
      have original := aliasIndex_exact rhs i isAlias
      subst rhs
      cases head : positions[i]? with
      | none => simp [erase,aliasIndex,head] at done
      | some point =>
        have valid : i<src.length := len ▸ (List.getElem?_eq_some_iff.mp head).1
        obtain ⟨t,RHS⟩ := live i valid
        have next : erase (point::positions) body = some target := by simpa [erase,aliasIndex,head] using done
        exact LocalTyping.letValue rfl RHS (bodyIH enums _ _ _ _ next (by simp [len])
          (liveCons live ⟨t,BindingTyping.poly RHS⟩) (aliasBackwards mapped head) typed)
    | none =>
      cases r : erase positions rhs <;> cases b : erase (underLambda positions) body <;>
        simp [erase,isAlias,r,b] at done
      rename_i rhs' body'
      by_cases restriction : rhs.isValue = rhs'.isValue
      · simp [restriction] at done
        subst target
        apply TypingLayer.map typed src (.letE rhs body)
        intro p u raw
        have usesRhs : ∀ {q : Polarity} {t : Ty Empty q}, LocalTyping enums dst rhs' t →
            LocalTyping enums src rhs t := rightIH enums src dst positions rhs' r len live mapped
        cases raw with
        | valueLet val lhs old =>
          have original := usesRhs (q := .producer) lhs
          exact LocalTyping.letValue (restriction.trans val) original
            (bodyIH enums _ _ _ _ b (by simp [len])
              (liveCons live ⟨_,BindingTyping.poly original⟩) (pushPolyBackwards mapped usesRhs) old)
        | monoLet lhs old =>
          exact LocalTyping.letMono (usesRhs (q := .producer) lhs)
            (bodyIH enums _ _ _ _ b (by simp [len])
              (liveCons live ⟨_,BindingTyping.mono⟩) (pushBackwards mapped _) old)
        | other impossible _ => exact False.elim impossible
      · simp [restriction] at done
  case record =>
    intro fs ih enums src dst positions target done len live mapped p ty typed
    cases read : eraseFields positions fs with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed src (.record fs)
      intro p u raw
      cases raw with
      | recordE rows => exact LocalTyping.record (ih enums _ _ _ _ read len live mapped rows)
      | other impossible _ => exact False.elim impossible
  case field =>
    intro base label ih enums src dst positions target done len live mapped p ty typed
    cases read : erase positions base with
    | none => simp [erase,read] at done
    | some next =>
      simp [erase,read] at done
      subst target
      apply TypingLayer.map typed src (.field base label)
      intro p u raw
      cases raw with
      | fieldE h => exact LocalTyping.field (ih enums _ _ _ _ read len live mapped h)
      | other impossible _ => exact False.elim impossible
  case ctor =>
    intro family tag enums src dst pos target done len live mapped p ty typed
    simp [erase] at done
    subst target
    exact TypingLayer.ctor_context typed src
  case caseE =>
    intro source arms sIH aIH enums src dst pos target done length live mapped p t typed
    cases closer : erase pos source <;> cases branches : eraseArms pos arms <;> simp [erase,closer,branches] at done
    subst target
    apply TypingLayer.map typed src _
    intro q u raw
    cases raw with
    | caseDirect before nonempty cover bodies =>
      have patterns := (erased_patterns pos arms _ branches).symm
      exact ClosedCase.localTypingWithCover ⟨[],enums⟩ src _ _ _ _ (same_patterns_nonempty patterns nonempty)
        (ClosedCase.covered_relabel_bodies patterns cover)
        (sIH enums _ _ _ _ closer length live mapped before)
        (aIH enums _ _ _ _ branches length live mapped bodies)
    | other impossible _ => exact False.elim impossible
  case nil =>
    intro enums src dst positions target done len live mapped row typed
    simp [eraseFields] at done
    subst target
    cases typed
    exact FieldsTyping.nil
  case cons =>
    intro head tail headIH tailIH enums src dst positions target done len live mapped row typed
    rcases head with ⟨label,e⟩
    cases h : erase positions e <;> cases t : eraseFields positions tail <;> simp [eraseFields,h,t] at done
    subst target
    cases typed with
    | cons before later =>
      exact FieldsTyping.cons (headIH enums _ _ _ _ h len live mapped before)
        (tailIH enums _ _ _ _ t len live mapped later)
  case nil =>
    intro enums src dst positions target done length live mapped input out typed
    simp [eraseArms] at done
    exact ArmsTyping.nil
  case cons =>
    intro head tail headIH tailIH enums src dst positions target done length live mapped input out typed
    rcases head with ⟨pat,body⟩
    cases h : erase (underMany (binderCount pat) positions) body <;>
      cases t : eraseArms positions tail <;> simp [eraseArms,h,t] at done
    subst target
    cases typed with
    | cons ready first later =>
      have len := matches_length ready
      exact ArmsTyping.cons ready (headIH enums _ _ _ _ h (by simp [underMany_LEN,length,len])
        (prefixLive enums src _ live)
        (by rw [← len]; exact pushManyBackwards mapped _) first)
        (tailIH enums _ _ _ _ t length live mapped later)
  case mk => intro _ _ ih; exact ih
  case mk => intro _ e ih; exact ih

def normalize (arity : Nat) (e : Expr) : Option Expr := erase (identity arity) e

/-- Exact all-type readback, without a principal-type assumption and in the
same frozen declarative semantics. Lambda-bound reads and captured value
reads are valid at both polarities. -/
theorem typing_iff (enums : List EnumDecl) (ctx : List Binding) (well : AllLive enums ctx)
    (source target : Expr) (done : normalize ctx.length source = some target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx source t ↔ LocalTyping enums ctx target t :=
  ⟨forward source enums ctx ctx _ target done (identityForwards _ _),
   backward source enums ctx ctx _ target done (identityLength _) well (identityBackwards _ _)⟩

end Yulang.Goal.AliasScope
