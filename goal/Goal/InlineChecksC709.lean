import Goal.ChecksC705

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.InlineChecksC709

open ChecksC705

def noLocals : Env := ⟨[],[]⟩

def succeeds (e : Expr) : Bool :=
  match Impl.infer noLocals e with
  | .ok _ => true
  | .error _ => false

def unused : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1))) (.lit .unit))
def unusedBroken : Expr := .lam (.letE (.lam (.var 9)) (.lit .unit))

def twice : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.record [(0,.app (.var 0) (.lit (.int 7))),(1,.app (.var 0) (.lit (.bool true)))]))

def deeper : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.lam (.record [(0,.app (.var 1) (.lit .unit)),(1,.var 0),(2,.var 2)])))

#guard succeeds innerCapturingApplication
#guard succeeds unused
#guard !succeeds unusedBroken
#guard succeeds twice
#guard succeeds deeper

theorem formerly_rejected_has_return :
    ∃ scheme, Impl.infer noLocals innerCapturingApplication = .ok scheme := by
  rw [Impl.infer.eq_1]
  exact ⟨_,rfl⟩

theorem formerly_rejected_covers_every_type :
    ∀ (ty : MonoTy), Typing noLocals innerCapturingApplication ty →
      ∃ scheme u, Impl.infer noLocals innerCapturingApplication = .ok scheme ∧
        scheme.Instance u ∧ Subtype u ty := by
  intro ty typed
  obtain ⟨scheme,inferred⟩ := formerly_rejected_has_return
  obtain ⟨u,model,below⟩ := ApplyPrincipal.returned_is_principal noLocals _ scheme inferred ty typed
  exact ⟨scheme,u,inferred,model,below⟩

def splitBody : Expr := .lam (.record [(0,.app (.lam (.var 0)) (.var 1)),(1,.var 0)])

def heterogeneousUses : Expr := .lam (.letE splitBody
  (.record [(0,.app (.var 0) (.lit (.int 7))),(1,.app (.var 0) (.lit (.bool true)))]))

def nestedComputed : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.letE (.app (.lam (.var 0)) (.lit (.int 5)))
    (.record [(0,.app (.var 1) (.var 0)),(1,.var 0)])))

def nestedValues : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.letE (.lam (.app (.var 1) (.var 0)))
    (.record [(0,.app (.var 0) (.lit (.int 7))),(1,.app (.var 0) (.lit (.bool true)))])))

def capturedRecord : Expr := .lam (.letE (.record [(7,.lam (.app (.lam (.var 0)) (.var 1)))])
  (.app (.field (.var 0) 7) (.lit .unit)))

def nestedBroken : Expr := .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
  (.letE (.lam (.var 15)) (.lit .unit)))

def capturedMono : Expr := .lam (.letE (.app (.lam (.var 0)) (.lit .unit))
  (.letE (.lam (.app (.lam (.var 0)) (.var 1))) (.app (.var 0) (.lit .unit))))

#guard succeeds heterogeneousUses
#guard succeeds nestedComputed
#guard succeeds nestedValues
#guard succeeds capturedRecord
#guard !succeeds nestedBroken
#guard succeeds capturedMono

private theorem literalUnitCheck {ctx : List Binding} (i : Nat)
    (look : ctx[i]? = some (.parameter .unit)) :
    LocalTyping [] ctx (.app (.lam (.var 0)) (.var i)) (Ty.unit : MonoTy) := by
  have produce : BindingTyping [] (.parameter .unit) (Ty.unit : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy))
  have accept : BindingTyping [] (.parameter .unit) (Ty.unit : Demand) :=
    BindingTyping.parameter (fun _ _ _ seen => seen)
  exact LocalTyping.app (input := .unit) (LocalTyping.lam (LocalTyping.var rfl produce))
    (LocalTyping.var look accept)

private abbrev valueRecord (a : MonoTy) : MonoTy :=
  .record (.cons 0 .unit (.cons 1 a .nil))

private theorem specializes (a : MonoTy) :
    LocalTyping [] [.parameter .unit] splitBody (Ty.arrow (p := .producer) (PolarView.demandView a) (valueRecord a)) := by
  apply LocalTyping.lam
  exact LocalTyping.record (.cons (literalUnitCheck 1 rfl)
    (.cons (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees a))) .nil))

/-- The same captured source checks as both outputs in the core, using
separate Int and Bool inputs but exactly the same enclosing Unit capture. -/
theorem heterogeneity_is_original_typing :
    Typing noLocals heterogeneousUses
      (.arrow .unit (.record (.cons 0 (valueRecord .int) (.cons 1 (valueRecord .bool) .nil)))) := by
  apply LocalTyping.lam
  refine LocalTyping.letValue rfl (specializes .int) (LocalTyping.record (.cons ?_ (.cons ?_ .nil)))
  · exact LocalTyping.app (input := .int) (LocalTyping.var rfl (BindingTyping.poly (specializes .int)))
      (LocalTyping.check (LocalTyping.lit (value := .int 7)) ((GroundCheck.accepts_iff _ _).mp rfl))
  · exact LocalTyping.app (input := .bool) (LocalTyping.var rfl (BindingTyping.poly (specializes .bool)))
      (LocalTyping.check (LocalTyping.lit (value := .bool true)) ((GroundCheck.accepts_iff _ _).mp rfl))

theorem heterogeneity_is_covered_by_actual_scheme :
    ∃ scheme u, Impl.infer noLocals heterogeneousUses = .ok scheme ∧ scheme.Instance u ∧
      Subtype u (.arrow .unit (.record (.cons 0 (valueRecord .int) (.cons 1 (valueRecord .bool) .nil)))) := by
  have runs : ∃ scheme, Impl.infer noLocals heterogeneousUses = .ok scheme := by
    rw [Impl.infer.eq_1]
    exact ⟨_,rfl⟩
  obtain ⟨scheme,out⟩ := runs
  obtain ⟨inst,mem,lower⟩ := ApplyPrincipal.returned_is_principal noLocals _ scheme out _ heterogeneity_is_original_typing
  exact ⟨scheme,inst,out,mem,lower⟩

def nestedInRhs : Expr :=
  .lam (.letE (.lam (.letE (.lam (.app (.lam (.var 0)) (.var 2))) (.app (.var 0) (.var 1))))
    (.record [(0,.app (.var 0) (.lit (.int 8))),(1,.app (.var 0) (.lit (.bool true)))]))

def badInsideGuard : Expr :=
  .lam (.letE (.lam (.letE (.lam (.var 15)) (.lit .unit))) (.lit .unit))

#guard succeeds nestedInRhs
#guard !succeeds badInsideGuard

end Yulang.Goal.InlineChecksC709
