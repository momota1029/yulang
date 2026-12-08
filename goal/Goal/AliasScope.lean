import Goal.TypingLayer

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasScope

open AliasVariables TypingLayer

abbrev underLambda (positions : List Nat) : List Nat :=
  0 :: positions.map Nat.succ

/- Compile lexical aliases to positions, without copying a source term,
sharing a polymorphic instance, or evaluating a computed right-hand side.
An absent right-hand-side position is checked even for an unused alias. -/
mutual
  def erase (positions : List Nat) : Expr → Option Expr
    | .var i => positions[i]?.map Expr.var
    | .lit v => some (.lit v)
    | .lam body => (erase (underLambda positions) body).map Expr.lam
    | .app fn arg => do
      let f ← erase positions fn
      let a ← erase positions arg
      some (.app f a)
    | .letE (.var i) body => do
      let point ← positions[i]?
      erase (point::positions) body
    | .record fields => (eraseFields positions fields).map Expr.record
    | .field source label => (erase positions source).map (fun e => .field e label)
    | _ => none
  termination_by structural e => e

  def eraseFields (positions : List Nat) : List (Nat × Expr) → Option (List (Nat × Expr))
    | [] => some []
    | (name,e)::rest => do
      let term ← erase positions e
      let later ← eraseFields positions rest
      some ((name,term)::later)
  termination_by structural xs => xs
end

/-- Refinement of the answer at each mapped reference. The two directions
are kept separate: a monomorphic declarative let may lose choices which the
value-let rule permits, and is sound to map only forward. -/
def Forwards (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) : Prop :=
  ∀ (i j : Nat) (p : Polarity) (t : Ty Empty p),
    positions[i]? = some j →
    LocalTyping enums src (.var i) t → LocalTyping enums dst (.var j) t

def Backwards (enums : List EnumDecl) (src dst : List Binding) (positions : List Nat) : Prop :=
  ∀ (i j : Nat) (p : Polarity) (t : Ty Empty p),
    positions[i]? = some j →
    LocalTyping enums dst (.var j) t → LocalTyping enums src (.var i) t

theorem pushForwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Forwards enums src dst positions) (binding : Binding) :
    Forwards enums (binding::src) (binding::dst) (underLambda positions) := by
  intro i j p t found typ
  cases i with
  | zero =>
    have e : 0=j := Option.some.inj found
    subst j
    exact relocate typ rfl
  | succ i =>
    cases base : positions[i]? with
    | none => simp [underLambda,List.getElem?_map,base] at found
    | some prev =>
      have next : prev.succ = j := by simpa [underLambda,List.getElem?_map,base] using found
      subst j
      have plain : LocalTyping enums src (.var i) t := relocate typ rfl
      exact relocate (r i prev p t base plain) rfl

theorem pushBackwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Backwards enums src dst positions) (binding : Binding) :
    Backwards enums (binding::src) (binding::dst) (underLambda positions) := by
  intro i j p t found typ
  cases i with
  | zero =>
    have e : 0=j := Option.some.inj found
    subst j
    exact relocate typ rfl
  | succ i =>
    cases base : positions[i]? with
    | none => simp [underLambda,List.getElem?_map,base] at found
    | some prev =>
      have next : prev.succ = j := by simpa [underLambda,List.getElem?_map,base] using found
      subst j
      have plain : LocalTyping enums dst (.var prev) t := relocate typ rfl
      exact relocate (r i prev p t base plain) rfl

private theorem headForwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Forwards enums src dst positions) (b : Binding) (point : Nat)
    (head : ∀ p (t : Ty Empty p), LocalTyping enums (b::src) (.var 0) t →
      LocalTyping enums dst (.var point) t) :
    Forwards enums (b::src) dst (point::positions) := by
  intro i j p t found typed
  cases i with
  | zero =>
    have e : point=j := Option.some.inj found
    subst j
    exact head p t typed
  | succ i => exact r i j p t found (relocate typed rfl)

theorem aliasForwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Forwards enums src dst positions) {i point : Nat} (selected : positions[i]? = some point) :
    Forwards enums (.poly (.var i) src::src) dst (point::positions) :=
  headForwards r _ point (fun p t typed => r i point p t selected (polyAliasHead typed))

theorem monoForwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Forwards enums src dst positions) {i point : Nat} (selected : positions[i]? = some point)
    {type : MonoTy} (typed : LocalTyping enums src (.var i) type) :
    Forwards enums (.mono type::src) dst (point::positions) :=
  headForwards r _ point (fun _ _ use => monoHead use (r i point .producer type selected typed))

theorem aliasBackwards {enums : List EnumDecl} {src dst : List Binding} {positions : List Nat}
    (r : Backwards enums src dst positions) {i point : Nat} (selected : positions[i]? = some point) :
    Backwards enums (.poly (.var i) src::src) dst (point::positions) := by
  intro j k p t found typed
  cases j with
  | zero =>
    have e : point=k := Option.some.inj found
    subst k
    exact introduceAlias (r i point p t selected typed)
  | succ j => exact relocate (r j k p t found typed) rfl

def identity (count : Nat) : List Nat := List.range count

theorem identityLength (n : Nat) : (identity n).length = n := List.length_range

theorem identity_same {n i j : Nat} (found : (identity n)[i]? = some j) : i = j := by
  obtain ⟨limit,e⟩ := List.getElem?_eq_some_iff.mp found
  simpa [identity] using e

theorem identityForwards (enums : List EnumDecl) (ctx : List Binding) :
    Forwards enums ctx ctx (identity ctx.length) := by
  intro i j p t selected
  rw [← identity_same selected]; exact id

theorem identityBackwards (enums : List EnumDecl) (ctx : List Binding) :
    Backwards enums ctx ctx (identity ctx.length) := by
  intro i j p t selected
  rw [← identity_same selected]; exact id

end Yulang.Goal.AliasScope
