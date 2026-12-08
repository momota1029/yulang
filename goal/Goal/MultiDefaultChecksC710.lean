import Goal.MixedFormRuntime
import Goal.ApplyPrincipal
import Goal.RemainingC709

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MultiDefaultChecksC710

def blank : Env := ⟨[],[]⟩

def arms : List (Pattern × Expr) :=
  [(.bind,.var 0),(.wildcard,.lit (.int 8)),(.bind,.var 0)]

def unitOrInt : MonoTy := .union .unit .int

def closed : Expr := .caseE (.lit .unit) arms
def inside : Expr := .lam closed
def captures : Expr := .lam (.caseE (.app (.lam (.var 0)) (.var 0))
  [(.bind,.record [(0,.var 0),(1,.var 1)]),
   (.wildcard,.record [(0,.var 0),(1,.var 0)]),
   (.bind,.record [(0,.var 0),(1,.var 1)])])

theorem typed_three_arms :
    Typing blank closed unitOrInt := by
  apply ClosedCase.localTypingWithCover blank _ (.lit .unit) .unit unitOrInt arms (by simp [arms])
  · exact Or.inl ⟨(.bind,.var 0),List.mem_cons_self,rfl⟩
  · exact LocalTyping.lit
  · have a : Subtype (.unit : MonoTy) unitOrInt :=
      fun c d hp => ((Order.accepts_union_iff _ _ _ _).mp hp).1
    have b : Subtype (.int : MonoTy) unitOrInt :=
      fun c d hp => ((Order.accepts_union_iff _ _ _ _).mp hp).2
    have byBind : LocalTyping blank.enums [.mono .unit] (.var 0) unitOrInt :=
      LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono) a
    exact ArmsTyping.cons (locals := [.unit]) rfl byBind
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.subsume (LocalTyping.lit (value := .int 8)) b)
        (ArmsTyping.cons (locals := [.unit]) rfl byBind ArmsTyping.nil))

theorem three_arms_mixed_frontend :
    ∃ packet, MixedMono.emit (n := MixedMono.bodyWidth blank inside) blank
      (MixedMono.bank blank inside) [] 0 inside = some packet := by
  apply MixedMono.source_has_packet
  change True ∧ ∃ mode, MixedMono.caseHead blank arms = some mode ∧
    MixedMono.PlainArms blank [true] mode arms
  exact ⟨True.intro,none,rfl,
    [none],rfl,(show 0 < 2 from by decide),[],rfl,True.intro,[none],rfl,(show 0 < 2 from by decide),True.intro⟩

theorem lexical_and_public_agree_in_closed_match :
    ∃ scheme, MixedMono.runLexical blank closed = some scheme ∧ Impl.infer blank closed = .ok scheme := by
  rw [Impl.infer.eq_1]
  exact ⟨_,rfl,rfl⟩

theorem principal_on_three_arms :
    ∃ scheme, Impl.infer blank closed = .ok scheme ∧
      ∀ t, Typing blank closed t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨scheme,_,seen⟩ := lexical_and_public_agree_in_closed_match
  exact ⟨scheme,seen,ApplyPrincipal.returned_is_principal _ _ _ seen⟩

def succeeds (term : Expr) : Bool :=
  match Impl.infer blank term with | .ok _ => true | _ => false

def missingScrutinee : Expr := .lam (.caseE (.var 1) arms)
def invalidUnreached : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,.lit .unit),(.bind,.var 2)])
def unknownTag : Expr :=
  .lam (.caseE (.lit .unit) [(.wildcard,.lit .unit),(.ctor 8 0 0,.lit .unit)])
def emptyArms : Expr := .lam (.caseE (.lit .unit) [])

#guard succeeds closed
#guard succeeds inside
#guard succeeds captures
#guard !succeeds missingScrutinee
#guard !succeeds invalidUnreached
#guard !succeeds unknownTag
#guard !succeeds emptyArms

#print axioms typed_three_arms
#print axioms three_arms_mixed_frontend
#print axioms lexical_and_public_agree_in_closed_match
#print axioms principal_on_three_arms
end Yulang.Goal.MultiDefaultChecksC710
