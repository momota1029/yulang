import Goal.GraphSharedRuntimeC712
import Goal.GraphCompositionChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphSharedChecksC712

open Lexical MixedMono GraphSharedRuntimeC712
open GraphCompositionChecksC712 (env raw join)

def rhsPacket : Scheme := (AliasRoutes.lexical env join).getD ⟨0,[],.any⟩
def body : Expr := .field (.var 0) 0
def boundCase : Expr := .caseE join [(.bind,body)]
def computedLet : Expr := .letE join body
abbrev row : RecordTy Empty .producer := .cons 0 .int (.cons 0 .bool .nil)

theorem rhs_lexical_read : AliasRoutes.lexical env join = some rhsPacket := rfl

theorem actual_rhs : Impl.infer env join = .ok rhsPacket :=
  Impl.keepBase env join rhsPacket (by
    have fast : Impl.inferFast env join = .error .untypable := rfl
    simp [Impl.inferBase,fast,rhs_lexical_read])

theorem cannot_read_as_monomorphic_annotation : ComputedLet.read rhsPacket.body = none := rfl

theorem rhs_typed : Typing env join (.record row) := by
  have r : Typing env raw (.record row) :=
    LocalTyping.record (.cons (LocalTyping.lit (value := .int 3))
      (.cons (LocalTyping.lit (value := .bool false)) .nil))
  exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
    (.inl ⟨(.wildcard,raw),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := []) rfl r (ArmsTyping.cons (locals := []) rfl r ArmsTyping.nil))

theorem body_typed : LocalTyping env.enums (SharedMono.scope env (.record row)) body (.int : MonoTy) := by
  have readRecord : LocalTyping env.enums (SharedMono.scope env (.record row)) (.var 0) (.record row) :=
    LocalTyping.var rfl BindingTyping.mono
  exact LocalTyping.field (LocalTyping.subsume readRecord (RecordOrder.singletonProjection row 0 .int rfl))

theorem let_typed : Typing env computedLet .int := LocalTyping.letMono rhs_typed body_typed

theorem bind_typed : Typing env boundCase .int :=
  LocalTyping.caseE rhs_typed (by simp)
    (.inl ⟨(.bind,body),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := [.record row]) rfl body_typed ArmsTyping.nil)

abbrev recordCode : Ty (Fin 2) .producer :=
  .record (.cons 0 .int (.cons 0 .bool .nil))
abbrev projectionPacket : Packet 2 :=
  ⟨.param 0,[.subtype (.union recordCode (.union recordCode .never)) (.record (.cons 0 (.param 0) .nil))],[]⟩
abbrev exactOutput : Scheme := ⟨2,projectionPacket.bounds,projectionPacket.body⟩

theorem original_emits_exact_shared_packet :
    emit (n := count env rhsPacket body) env (bank env body)
      [.mono (anchor env rhsPacket body)] rhsPacket.parameters body = some projectionPacket := rfl

#guard GraphNormalize.supported exactOutput
#guard GraphNormalize.decision exactOutput == some true
#guard match Impl.infer env computedLet with | .ok _ => true | .error _ => false
#guard match Impl.infer env boundCase with | .ok _ => true | .error _ => false

#print axioms original_emits_exact_shared_packet
#print axioms let_typed
#print axioms bind_typed

end Yulang.Goal.GraphSharedChecksC712
