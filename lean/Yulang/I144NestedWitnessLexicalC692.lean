import Yulang.I144AliasBoundaryC692

/-! The reusable component for heterogeneous nested captures. A least
actual argument can select the local mono slot without making the nested
body or its generalised capture have a least computation. -/
namespace Yulang.I144.C692.NestedWitnessLexical
open C691
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.CaptureTransport (typing_refines Env)
open C690.FamilySemantics (le_trans)
open C690.LetComposition (Minimum)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C687
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

theorem lexical_body (S : List SemanticSignature) (saved caller : List (Binding s))
    (body argument : Expr s) (slot : Nat) (lookup : caller[slot]? = some (.poly (.lam body) saved))
    (actual out : Computation) (minimum : Minimum S caller argument actual) :
    Typing S caller (.app (.var slot) argument) out ↔ Typing S (.mono actual :: saved) body out := by
  constructor
  · intro t
    obtain ⟨domain,returns,immediate,fn,arg,wide⟩ := (Typing.app_iff _ _ _ _ _).mp t
    obtain ⟨f,found,typed⟩ := (Typing.var_iff _ _ _ _).mp fn
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    have closed := ((BindingTyping.poly_iff _ _ _ _).mp typed).1
    obtain ⟨a,b,inside,wider⟩ := (Typing.lam_iff _ _ _ _).mp closed
    have shape := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp wider.1
    have narrowed := typing_refines inside (.cons (.mono
      (le_trans _ _ _ ((minimum _).mp arg) ⟨shape.1,shape.2.1⟩)) (Env.same saved))
    exact Subsumption.typing narrowed (le_trans _ _ _ ⟨shape.2.2.1,shape.2.2.2⟩
      ⟨wide.1,fun n h => wide.2 n (.inr h)⟩)
  · intro bodyTyped
    have atArrow : Typing S saved (.lam body) (pure (Comp.arrow Common.model actual out)) :=
      .lam (a := actual) bodyTyped (comp_refl _)
    have function : Typing S caller (.var slot) (pure (Comp.arrow Common.model actual out)) :=
      .var lookup (.poly atArrow (Common.rowEmpty_le _))
    exact .app function ((minimum _).mpr (comp_refl _))
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem lexical_with_argument_witness (S : List SemanticSignature) (saved caller : List (Binding s))
    (body argument : Expr s) (slot : Nat) (lookup : caller[slot]? = some (.poly (.lam body) saved))
    (witness : Type) (accepts : witness → Prop) (read : witness → Computation)
    (argument_exact : ∀ z, Typing S caller argument z ↔
      ∃ w, accepts w ∧ Comp.le Common.model (read w) z) (out : Computation) :
    Typing S caller (.app (.var slot) argument) out ↔
      ∃ w, accepts w ∧ Typing S (.mono (read w) :: saved) body out := by
  constructor
  · intro t
    obtain ⟨dom,ret,er,fn,arg,wide⟩ := (Typing.app_iff _ _ _ _ _).mp t
    obtain ⟨f,found,typed⟩ := (Typing.var_iff _ _ _ _).mp fn
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    obtain ⟨w,ready,fit⟩ := (argument_exact _).mp arg
    have closed := ((BindingTyping.poly_iff _ _ _ _).mp typed).1
    obtain ⟨a,b,inside,wider⟩ := (Typing.lam_iff _ _ _ _).mp closed
    have shape := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp wider.1
    have narrowed := typing_refines inside (.cons (.mono
      (le_trans _ _ _ fit ⟨shape.1,shape.2.1⟩)) (Env.same saved))
    exact ⟨w,ready,Subsumption.typing narrowed (le_trans _ _ _ ⟨shape.2.2.1,shape.2.2.2⟩
      ⟨wide.1,fun n h => wide.2 n (.inr h)⟩)⟩
  · rintro ⟨w,ready,bodyTyped⟩
    have atArrow : Typing S saved (.lam body) (pure (Comp.arrow Common.model (read w) out)) :=
      .lam (a := read w) bodyTyped (comp_refl _)
    have function : Typing S caller (.var slot) (pure (Comp.arrow Common.model (read w) out)) :=
      .var lookup (.poly atArrow (Common.rowEmpty_le _))
    exact .app function ((argument_exact _).mpr ⟨w,ready,comp_refl _⟩)
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

theorem witness_result {table : List (SymbolicCenter.Ref n)} {f body : Resolved 1}
    {q : OpenBody.Packet table (m+1) f} {mask : Fin k → Bool}
    (p : PolyWitness.Packet q (PolyWitness.monoPush mask) body)
    (v : Fin n → Common.Ty) (cap : Fin m → Computation) (localEnv : Fin k → Computation)
    (caller : List (Binding 1)) (argument : Expr 1) (slot : Nat) (actual out : Computation)
    (lookup : caller[slot]? = some (.poly (.lam body.embed) (PolyBody.binds f cap mask localEnv)))
    (minimum : Minimum (SymbolicTyping.semantics table v) caller argument actual) :
    Typing (SymbolicTyping.semantics table v) caller (.app (.var slot) argument) out ↔
      ∃ w : p.code.Params, p.code.Holds q.code v cap (argumentEnv actual localEnv) w ∧
        Comp.le Common.model (p.code.read q.code v cap (argumentEnv actual localEnv) w) out := by
  have original := lexical_body _ _ _ _ _ _ lookup actual out minimum
  have target := p.exact v cap (argumentEnv actual localEnv) out
  rw [PolyWitness.binds_push] at target
  exact original.trans target

theorem lexical_two_witnesses {table : List (SymbolicCenter.Ref n)} {f body : Resolved 1}
    {q : OpenBody.Packet table (m+1) f} {mask : Fin k → Bool}
    (p : PolyWitness.Packet q (PolyWitness.monoPush mask) body)
    (v : Fin n → Common.Ty) (cap : Fin m → Computation) (localEnv : Fin k → Computation)
    (caller : List (Binding 1)) (argument : Expr 1) (slot : Nat) (out : Computation)
    (lookup : caller[slot]? = some (.poly (.lam body.embed) (PolyBody.binds f cap mask localEnv)))
    (localArg : Type) (accepts : localArg → Prop) (read : localArg → Computation)
    (argument_exact : ∀ z, Typing (SymbolicTyping.semantics table v) caller argument z ↔
      ∃ a, accepts a ∧ Comp.le Common.model (read a) z) :
    Typing (SymbolicTyping.semantics table v) caller (.app (.var slot) argument) out ↔
      ∃ a, accepts a ∧ ∃ b : p.code.Params,
        p.code.Holds q.code v cap (argumentEnv (read a) localEnv) b ∧
        Comp.le Common.model (p.code.read q.code v cap (argumentEnv (read a) localEnv) b) out := by
  apply (lexical_with_argument_witness _ _ _ _ _ _ lookup localArg accepts read argument_exact out).trans
  apply exists_congr
  intro a
  apply and_congr Iff.rfl
  have h := p.exact v cap (argumentEnv (read a) localEnv) out
  rw [PolyWitness.binds_push] at h
  exact h

theorem formation_at_bottom (S : List SemanticSignature) (saved : List (Binding s)) (body : Expr s) :
    (∃ a, Typing S saved (.lam body) (pure a)) ↔
      ∃ out, Typing S (.mono leastComputation :: saved) body out := by
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨x,out,actual,_⟩ := (Typing.lam_iff _ _ _ _).mp t
    exact ⟨out,typing_refines actual (.cons (.mono (least_below x)) (Env.same saved))⟩
  · rintro ⟨out,t⟩
    exact ⟨_,.lam (a := leastComputation) t (comp_refl _)⟩

theorem formation_witnesses {table : List (SymbolicCenter.Ref n)} {f body : Resolved 1}
    {q : OpenBody.Packet table (m+1) f} {mask : Fin k → Bool}
    (p : PolyWitness.Packet q (PolyWitness.monoPush mask) body)
    (v : Fin n → Common.Ty) (cap : Fin m → Computation) (localEnv : Fin k → Computation) :
    (∃ a, Typing (SymbolicTyping.semantics table v) (PolyBody.binds f cap mask localEnv) (.lam body.embed) (pure a)) ↔
      ∃ w : p.code.Params, p.code.Holds q.code v cap (argumentEnv leastComputation localEnv) w := by
  apply (formation_at_bottom _ _ _).trans
  have exactAt (out : Computation) := p.exact v cap (argumentEnv leastComputation localEnv) out
  simp only [PolyWitness.binds_push] at exactAt
  constructor
  · rintro ⟨out,typing⟩
    obtain ⟨w,holds,_⟩ := (exactAt out).mp typing
    exact ⟨w,holds⟩
  · rintro ⟨w,holds⟩
    exact ⟨_,(exactAt _).mpr ⟨w,holds,comp_refl _⟩⟩

def identity : OpenBody.Packet PolyControls.tbl 2 (.var 0) :=
  (OpenBody.compile PolyControls.tbl 2 (.var 0)).get (by rfl)

def heteroBody : Resolved 1 := .pair (.app (.var 1) (.var 0)) (.var 0)

def heteroModel : PolyWitness.Packet identity (PolyWitness.monoPush (PolyLet.generalizedMask (k := 1))) heteroBody :=
  (PolyWitness.compile identity (PolyWitness.monoPush (PolyLet.generalizedMask (k := 1))) heteroBody).get (by rfl)

theorem hetero_body_compiled :
    PolyWitness.compile identity (PolyWitness.monoPush (PolyLet.generalizedMask (k := 1))) heteroBody =
      some heteroModel := rfl

def actualHeteroChoice : heteroModel.code.Params := ()

theorem hetero_body_at (v : Fin 1 → Common.Ty) (capture actual : Computation) :
    heteroModel.code.read identity.code v (BoundLambda.env capture)
       (argumentEnv actual (PolyLet.useEnvironment (BoundLambda.env capture))) actualHeteroChoice =
       C690.FamilySemantics.productComp actual actual := rfl

theorem hetero_body_ready (v : Fin 1 → Common.Ty) (capture actual : Computation) :
    heteroModel.code.Holds identity.code v (BoundLambda.env capture)
       (argumentEnv actual (PolyLet.useEnvironment (BoundLambda.env capture))) actualHeteroChoice := by
  repeat' first | trivial | constructor

end Yulang.I144.C692.NestedWitnessLexical
